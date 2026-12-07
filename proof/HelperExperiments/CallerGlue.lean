import Riscfree.RV32.Entry
import Riscfree.RV32.LinkedCalls

/-!
# Generic caller-side glue (experiment-only; promotion candidates)

Every lemma in this file is routine-independent and belongs in shared
infrastructure under `proof/Riscfree/RV32/` once reviewed. It is kept under
`proof/HelperExperiments/` during Step 5 Part 1 so `proof/Riscfree/` stays
untouched.
-/

namespace HelperExperiments.CallerGlue

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-- Patch `x1` (`ra`) in a base machine so `WordContext` (whose `MachineMode`
field requires `x1 = stop`) can be constructed after a call clobbers `ra`.
If `WordContext` did not bundle `mode.ra` (which only `WordContext.ret` reads),
this shim would be unnecessary.
Promotion candidate: decouple `WordContext` from `mode.ra` in `WordCalls.lean`,
or add `WordContext.afterCall`. -/
def withRa (machine : Machine) (ra : BitVec 32) : Machine :=
  write_reg_state machine Register.x1 ra

theorem withRaMem (machine : Machine) (ra : BitVec 32) :
    (withRa machine ra).mem = machine.mem := rfl

theorem withRaGetOther (machine : Machine) (ra : BitVec 32) {key : Register}
    (other : key ≠ Register.x1) :
    (withRa machine ra).regs.get? key = machine.regs.get? key := by
  unfold withRa write_reg_state
  simp [Std.ExtDHashMap.get?_insert, other.symm]

theorem withRaGetX1 (machine : Machine) (ra : BitVec 32) :
    (withRa machine ra).regs.get? Register.x1 = some ra := by
  unfold withRa write_reg_state
  simp

/-- `sync` sets `nextPC` to `base + pc`, matching `syncReadPC`.
Promotion candidate: `Snapshot.lean`. -/
theorem syncNextPC {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine) (state : S) :
    (sync base frame state).regs.get? Register.nextPC = some (base + RegisterView.pc state) := by
  unfold sync
  dsimp only
  rw [readUnchanged _ _ (by decide), writeReg_get_same]

/-- Equality of two `Machine` states that share every field other than `regs`.
Promotion candidate: `Snapshot.lean` or `RegisterFrame.lean`. -/
theorem machineEqOfRegs {a b : Machine}
    (hRegs : ∀ key, a.regs.get? key = b.regs.get? key)
    (hChoice : a.choiceState = b.choiceState) (hMem : a.mem = b.mem)
    (hCycle : a.cycleCount = b.cycleCount) (hSail : a.sailOutput = b.sailOutput) : a = b := by
  cases a; cases b
  simp only at hChoice hMem hCycle hSail
  subst hChoice hMem hCycle hSail
  congr 1
  exact Std.ExtDHashMap.ext_get? hRegs

/-- `RegisterFrame` preserves every CSR read by `MachineState`.
Promotion candidate: `Fetch.lean` or `ABI.lean`. -/
theorem machineStateOfRegisterFrame {first last : Machine}
    (state : MachineState first) (frame : RegisterFrame first last) :
    MachineState last := by
  apply state.transfer
  intro key notX notPC notNext
  apply frame key
  intro clobbered
  change key ∈ ([.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
    .x17, .x28, .x29, .x30, .x31] : List Register) at clobbered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at clobbered
  rcases clobbered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact notPC rfl
  · exact notNext rfl
  · exact notX 1 rfl
  · exact notX 5 rfl
  · exact notX 6 rfl
  · exact notX 7 rfl
  · exact notX 10 rfl
  · exact notX 11 rfl
  · exact notX 12 rfl
  · exact notX 13 rfl
  · exact notX 14 rfl
  · exact notX 15 rfl
  · exact notX 16 rfl
  · exact notX 17 rfl
  · exact notX 28 rfl
  · exact notX 29 rfl
  · exact notX 30 rfl
  · exact notX 31 rfl

/-- Construct `MachineMode` for a machine whose `x1` has been patched to
`returnAddress`, given `MachineState` and the return-address alignment facts.
Promotion candidate: `Fetch.lean`. -/
theorem machineModeWithRa {machine : Machine} {returnAddress : BitVec 32}
    (state : MachineState machine)
    (returnLow : returnAddress &&& 0xfffffffe = returnAddress)
    (returnNext : returnAddress[1] = false) :
    MachineMode (withRa machine returnAddress) returnAddress where
  toMachineState := state.transfer fun _ notX _ _ =>
    withRaGetOther machine returnAddress (fun same => notX 1 same.symm)
  returnLow := returnLow
  returnNext := returnNext
  ra := readReg_succ.mpr (withRaGetX1 machine returnAddress)

/-- A `CodeImage` survives any call whose `RegisterFrame` preserves
`pma_regions` and whose `MemoryFrame` writes outside the image's bytes.
Promotion candidate: `ABI.lean`. -/
theorem codeImageAfterCall {instructions : Code} {base : BitVec 32} {policy : AccessPolicy}
    {first last : Machine}
    (image : CodeImage instructions base first)
    (regs : RegisterFrame first last)
    (mem : MemoryFrame policy first last)
    (immutable : ∀ address width, policy.write address width →
      ∀ byte, base.toNat ≤ byte → byte < base.toNat + 4 * instructions.length →
        byte < address ∨ address + width ≤ byte) :
    CodeImage instructions base last := by
  have sameMem : CodeImage instructions base { first with mem := last.mem } :=
    image.withMemory last.mem fun byte low high =>
      mem byte fun address width allowed le lt => by
        have := immutable address width allowed byte low high
        omega
  exact sameMem.transfer (regs Register.pma_regions (by decide)) rfl

/-- Rebuild a caller's `WordContext` after a callee `CallResult` whose policy
refines the caller's policy. `entered` is the caller state at the call site
(matching `first` on memory and all CSRs, e.g. `sync base first sEnter`).
Promotion candidate: `WordCalls.lean`. -/
theorem wordContextAfterCall {image : LinkedImage} {policy childPolicy : AccessPolicy}
    {stop : BitVec 32} {first entered last : Machine}
    (ctx : WordContext image policy stop first)
    (enteredCsrs : ∀ key, (∀ index : Fin 32, reg_of_fin index ≠ key) →
      key ≠ Register.PC → key ≠ Register.nextPC →
      entered.regs.get? key = first.regs.get? key)
    (enteredMem : entered.mem = first.mem)
    (regs : RegisterFrame entered last)
    (mem : MemoryFrame childPolicy entered last)
    (allowed : childPolicy.refines policy)
    (immutableAll : ∀ address width, policy.write address width →
      ∀ byte, image.base.toNat ≤ byte → byte < image.base.toNat + 4 * image.code.length →
        byte < address ∨ address + width ≤ byte) :
    WordContext image policy stop (withRa last stop) where
  mode := machineModeWithRa
    (machineStateOfRegisterFrame (ctx.mode.toMachineState.transfer enteredCsrs) regs)
    ctx.mode.returnLow ctx.mode.returnNext
  multiply := by
    obtain ⟨misa, read, ext⟩ := ctx.multiply
    have stored := readReg_succ.mp read
    have atEnt := (enteredCsrs Register.misa (by decide) (by decide) (by decide)).trans stored
    have kept : (withRa last stop).regs.get? Register.misa = some misa :=
      (withRaGetOther last stop (by decide)).trans ((regs Register.misa (by decide)).trans atEnt)
    exact ⟨misa, readReg_succ.mpr kept, ext⟩
  loaded := by
    have atEnt : image.loaded entered :=
      ctx.loaded.transfer (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)) enteredMem
    have after := codeImageAfterCall atEnt regs mem fun address width write =>
      immutableAll address width (allowed.2 address width write)
    exact after.transfer (withRaGetOther last stop (by decide)) rfl
  decodeWords := ctx.decodeWords
  uncompressed := ctx.uncompressed
  stopOutside := ctx.stopOutside
  readable := fun address read => by
    obtain ⟨regions, region, pma, matched, perm, aligned⟩ := ctx.readable address read
    have atEnt := (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)).trans pma
    have kept := (withRaGetOther last stop (by decide)).trans
      ((regs Register.pma_regions (by decide)).trans atEnt)
    exact ⟨regions, region, kept, matched, perm, aligned⟩
  writable := fun address write => by
    obtain ⟨regions, region, pma, matched, perm, aligned⟩ := ctx.writable address write
    have atEnt := (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)).trans pma
    have kept := (withRaGetOther last stop (by decide)).trans
      ((regs Register.pma_regions (by decide)).trans atEnt)
    exact ⟨regions, region, kept, matched, perm, aligned⟩
  immutable := ctx.immutable

/-- A child stack `[sp - callerBytes - calleeBytes, sp - callerBytes)` is a
valid `childAt` subrange of `[sp - (callerBytes + calleeBytes), sp)`.
Promotion candidate: `ABI.lean`. -/
theorem childAtBelow {sp : BitVec 32} {callerBytes calleeBytes : Nat}
    (fits : callerBytes + calleeBytes ≤ sp.toNat)
    (spAligned : sp.toNat % 16 = 0)
    (callerAligned : callerBytes % 16 = 0) :
    (StackRange.below (sp - BitVec.ofNat 32 callerBytes) calleeBytes).childAt
      (StackRange.below sp (callerBytes + calleeBytes))
      (sp - BitVec.ofNat 32 callerBytes) := by
  have small : callerBytes < 2 ^ 32 := by have := sp.isLt; omega
  have subNat : (sp - BitVec.ofNat 32 callerBytes).toNat = sp.toNat - callerBytes := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · simp only [StackRange.below, subNat]; omega
  · simp only [StackRange.below, subNat]; omega
  · rw [subNat]; omega

/-- Lift a single-image `LinkedTrace` into a multi-image program trace.
Promotion candidate: `LinkedTrace.lean`. -/
theorem weakenImage {image : LinkedImage} {images : List LinkedImage}
    {range : StackRange} {policy : AccessPolicy} {stop : BitVec 32}
    {steps : Nat} {first last : Machine}
    (trace : LinkedTrace [image] range policy stop steps first last)
    (member : image ∈ images)
    (separate : ∀ index, image.address index ≠ stop) :
    LinkedTrace images range policy stop steps first last :=
  trace.weaken (by simpa) ⟨Nat.le_refl _, Nat.le_refl _⟩ policy.refines_refl
    (by simpa using separate)

/-- A 4-byte word survives a `MemoryFrame` whose write policy excludes all four
bytes.
Promotion candidate: `Store.lean` or `LinkedTrace.lean`. -/
theorem wordAtAfterMemoryFrame {policy : AccessPolicy} {first last : Machine}
    {address : Nat} {value : BitVec 32}
    (mem : MemoryFrame policy first last)
    (before : WordAt first.mem address value)
    (outside : ∀ writeAddress width, policy.write writeAddress width →
      ∀ byte : Fin 4, address + byte.val < writeAddress ∨ writeAddress + width ≤ address + byte.val) :
    WordAt last.mem address value := by
  intro byte
  rw [mem (address + byte.val) fun a w h le lt => by
    have := outside a w h byte
    omega]
  exact before byte

/-- `sync` preserves `IntegerRegistersPresent`.
Promotion candidate: `Snapshot.lean` or `ABI.lean`. -/
theorem syncRegistersPresent {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine)
    (state : S) (present : IntegerRegistersPresent frame) :
    IntegerRegistersPresent (sync base frame state) := by
  intro index nonzero
  by_cases member : index ∈ tracked S
  · have read := syncRead (base := base) (frame := frame) state member
    obtain ⟨number, bound⟩ := index
    match number, bound, nonzero, read with
    | 0, _, nonzero, _ => exact absurd rfl nonzero
    | _ + 1, _, _, read => exact ⟨_, readXReg_succ.mp read⟩
  · have neNextPC : reg_of_fin index ≠ Register.nextPC := by
      fin_cases index <;> simp [reg_of_fin]
    have same : (sync base frame state).regs.get? (reg_of_fin index) =
        frame.regs.get? (reg_of_fin index) :=
      syncFrame state (reg_of_fin index) (regOfFinNePC index) neNextPC
        (fun other otherMem same => by
          have otherNz : other ≠ 0 := fun z => RegisterView.nonzero (Snapshot := S) (z ▸ otherMem)
          by_cases eq : other = index
          · exact member (eq ▸ otherMem)
          · exact regOfFinInjective otherNz nonzero eq same)
    rw [same]
    exact present index nonzero

/-- Build a callee's `CallEntry` from the caller's `CallEntry` when the callee's
images are a subset of the caller's images and the caller has allocated
`callerBytes` of stack before jumping to the callee.
Promotion candidate: `ABI.lean` or `LinkedCalls.lean`. -/
theorem subprogramCallEntry {outer callee : Program}
    {base calleeBase resume continuation sp : BitVec 32}
    {callerBytes calleeBytes : Nat} {callerMachine entered : Machine}
    (outerEntry : CallEntry outer base resume sp (callerBytes + calleeBytes) callerMachine)
    (pc : entered.regs.get? Register.PC = some calleeBase)
    (nextPC : entered.regs.get? Register.nextPC = some calleeBase)
    (mode : MachineMode entered continuation)
    (registers : IntegerRegistersPresent entered)
    (spAt : entered.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes))
    (pmaSame : entered.regs.get? Register.pma_regions =
      callerMachine.regs.get? Register.pma_regions)
    (subset : ∀ image ∈ callee.images calleeBase, image ∈ outer.images base)
    (disjoint : callee.Disjoint calleeBase)
    (contOutside : ¬ callee.text calleeBase continuation.toNat)
    (loaded : ∀ image ∈ callee.images calleeBase, image.loaded entered)
    (callerAligned : callerBytes % 16 = 0) :
    CallEntry callee calleeBase continuation (sp - BitVec.ofNat 32 callerBytes) calleeBytes
      entered := by
  have small : callerBytes < 2 ^ 32 := by have := sp.isLt; have := outerEntry.stackFits; omega
  have subNat : (sp - BitVec.ofNat 32 callerBytes).toNat = sp.toNat - callerBytes := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; have := outerEntry.stackFits; omega))]
    simp only [BitVec.toNat_ofNat]
    have := outerEntry.stackFits
    omega
  have nested := childAtBelow outerEntry.stackFits outerEntry.stackAligned callerAligned
  refine
    { pc := pc
      nextPC := nextPC
      mode := mode
      registers := registers
      loaded := loaded
      disjoint := disjoint
      resumeOutside := contOutside
      sp := spAt
      stackAligned := nested.2.2
      stackFits := by have := outerEntry.stackFits; omega
      stackAccessible := ?_
      textOutsideStack := ?_ }
  · intro address width widths aligned inside
    obtain ⟨regions, region, read, matched, readable, writable⟩ :=
      outerEntry.stackAccessible address width widths aligned
        (StackRange.containsParent nested.1 inside)
    have stored := readReg_succ.mp read
    exact ⟨regions, region, readReg_succ.mpr (pmaSame.trans stored), matched, readable, writable⟩
  · intro address text inside
    obtain ⟨image, member, low, high⟩ := text
    exact outerEntry.textOutsideStack address ⟨image, subset image member, low, high⟩
      (StackRange.containsParent nested.1 inside)

end HelperExperiments.CallerGlue
