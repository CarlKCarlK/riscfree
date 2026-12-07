import Routines.BoundedVec.Access
import Riscfree.RV32.Memmove.Call

/-!
A caller snapshot at the memmove shim, and the snapshot at its return.
The child uses the enclosing call's data policy and only the stack below
the caller's current stack pointer.
-/

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

theorem snapshotPma (s : Regs) (base : Word) (frame : Machine) :
    (sync base frame s).regs.get? Register.pma_regions = frame.regs.get? Register.pma_regions :=
  syncFrame s _ (by decide) (by decide) (fun _ _ => reg_of_fin_neq_pma_regions)

theorem snapshotNextPC (s : Regs) (base : Word) (frame : Machine) :
    (sync base frame s).regs.get? Register.nextPC = some (base + s.pc) :=
  (readUnchanged _ (writeKey := .PC) _ (by decide)).trans (writeReg_get_same _)

theorem snapshotMode (mode : MachineState frame) (s : Regs) (base : Word)
    (low : s.value 1 &&& 0xfffffffe = s.value 1) (half : (s.value 1)[1] = false) :
    MachineMode (sync base frame s) (s.value 1) :=
  ⟨mode.atSync _ _, low, half, readReg_succ.mpr
    ((readXReg_succ (reg := 1)).mp (syncRead s (index := 1) (by decide)))⟩

theorem snapshotMultiply
    (multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1)
    (s : Regs) (base : Word) :
    ∃ misa, Sail.readReg Register.misa (sync base frame s) = .ok misa (sync base frame s) ∧
      _get_Misa_M misa = 1#1 := by
  obtain ⟨misa, read, enabled⟩ := multiply
  exact ⟨misa, syncReadFrame s _ (by decide) (by decide) (by decide) read, enabled⟩

theorem childCallEntry {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp childBase : Word} {stackBytes childBytes : Nat} {m frame : Machine}
    {child : Program} (entry : MachineEntry image resume sp stackBytes regions m)
    (ok : FrameOK image m resume frame) (present : IntegerRegistersPresent frame)
    (s : Regs) (atEntry : s.pc = 0)
    (nested : (StackRange.below (s.value 2) childBytes).subrange (StackRange.below sp stackBytes))
    (aligned : (s.value 2).toNat % 16 = 0) (fits : childBytes ≤ (s.value 2).toNat)
    (low : s.value 1 &&& 0xfffffffe = s.value 1) (half : (s.value 1)[1] = false)
    (includes : ∀ t ∈ child.images childBase, t ∈ image.program.images image.entry)
    (disjoint : child.Disjoint childBase) (resumeOutside : ¬ child.text childBase (s.value 1).toNat) :
    CallEntry child childBase (s.value 1) (s.value 2) childBytes (sync childBase frame s) := by
  refine ⟨?_, ?_, snapshotMode ok.mode.toMachineState s childBase low half, present.sync _ _,
    fun t member => (ok.loaded t (includes t member)).atSync _ _, disjoint, resumeOutside,
    (readXReg_succ (reg := 2)).mp (syncRead s (index := 2) (by decide)),
    aligned, fits, ?_, ?_⟩
  · have pc := readReg_succ.mp (syncReadPC (base := childBase) (frame := frame) s)
    simpa [show RegisterView.pc s = 0 from atEntry] using pc
  · simpa [atEntry] using snapshotNextPC s childBase frame
  · intro address width size divisible within
    obtain ⟨map, pma, read, matched, readable, writable⟩ :=
      entry.call.stackAccessible address width size divisible (StackRange.containsParent nested within)
    exact ⟨map, pma, readReg_succ.mpr <|
      ((snapshotPma s childBase frame).trans ok.pma).trans (readReg_succ.mp read),
      matched, readable, writable⟩
  · rintro byte ⟨t, member, within⟩ onStack
    exact entry.call.textOutsideStack byte ⟨t, includes t member, within⟩
      (StackRange.containsParent nested onStack)

private theorem eqOfTransport {α β : Type} (same : α = β) {x y : α}
    (equal : (same ▸ x : β) = (same ▸ y : β)) : x = y := by
  subst β
  exact equal

/-- The callee returned to a particular caller snapshot PC. Saved registers
can be read from the resulting snapshot, and the outer frame keeps its mode
and loaded code. -/
theorem resumeSnapshot {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp childBase callerBase callerPC : Word} {stackBytes : Nat} {m frame final : Machine}
    (entry : MachineEntry image resume sp stackBytes regions m)
    (reserved : ∀ t ∈ image.program.images image.entry, ReservedText image t)
    (ok : FrameOK image m resume frame) (before : Regs)
    (saved : RegisterFrame (sync childBase frame before) final)
    (memory : MemoryFrame (Policy image sp stackBytes regions m) (sync childBase frame before) final)
    (present : IntegerRegistersPresent final)
    (pc : final.regs.get? Register.PC = some (callerBase + callerPC))
    (next : final.regs.get? Register.nextPC = some (callerBase + callerPC)) :
    let after := capture final callerPC
    FrameOK image m resume (resumeFrame final resume) ∧
      sync callerBase (resumeFrame final resume) after = final ∧
      ∀ r ∈ regsTracked, reg_of_fin r ∉ CallClobbered → after.value r = before.value r := by
  refine ⟨ok.afterCall entry reserved before saved memory, ?_, ?_⟩
  · rw [syncResumeFrame _ _ _ _ (by decide)]
    exact syncCapture present pc next
  · intro r member notClobbered
    obtain ⟨value, read⟩ := readPresent present member
    have same := saved (reg_of_fin r) notClobbered
    have beforeRead := syncRead (base := childBase) (frame := frame) before member
    have afterValue := captureValue (pc := callerPC) read
    have nonzero := fun eq : r = 0 => RegisterView.nonzero (Snapshot := Regs) (eq ▸ member)
    obtain ⟨number, bound⟩ := r
    cases number with
    | zero => exact False.elim (nonzero rfl)
    | succ number =>
      have valueEq := Option.some.inj
        (((readXReg_succ (reg := ⟨number + 1, bound⟩)).mp read).symm.trans
          (same.trans ((readXReg_succ (reg := ⟨number + 1, bound⟩)).mp beforeRead)))
      exact afterValue.trans (eqOfTransport (register_type_reg_of_fin_equiv _).symm valueEq)

/-- Run the linked child and resume the caller at the actual return PC. -/
theorem callMemmove {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp shimBase bodyBase callerBase callerPC : Word} {stackBytes : Nat}
    {m frame : Machine} {offset : BitVec 12} {bodyOffset : Int}
    (entry : MachineEntry image resume sp stackBytes regions m)
    (ok : FrameOK image m resume frame)
    (reserved : ∀ t ∈ image.program.images image.entry, ReservedText image t)
    (s : Regs) (link : s.value 1 = callerBase + callerPC)
    (child : CallEntry (Memmove.program offset bodyOffset) shimBase (s.value 1) (s.value 2)
      32 (sync shimBase frame s))
    (shimLink : Memmove.ShimLink shimBase bodyBase offset)
    (placed : shimBase + BitVec.ofInt 32 bodyOffset = bodyBase)
    (shimMember : Memmove.shimText shimBase offset ∈ image.program.images image.entry)
    (bodyMember : Memmove.text bodyBase ∈ image.program.images image.entry)
    (shimDecodes : TableDecodes (Memmove.shimAt offset))
    (shimUncompressed : ∀ w ∈ Memmove.shimAt offset, isRVC (w.1.extractLsb' 0 16) = false)
    (bodyUncompressed : ∀ w ∈ Memmove.body, isRVC (w.1.extractLsb' 0 16) = false)
    (copy : Memmove.AlignedCopy bodyBase (Policy image sp stackBytes regions m) (sync shimBase frame s)
      (s.value 11).toNat (s.value 10).toNat (s.value 12).toNat)
    (readSpill : (Policy image sp stackBytes regions m).read (Memmove.spill (s.value 2)) 4)
    (writeSpill : (Policy image sp stackBytes regions m).write (Memmove.spill (s.value 2)) 4)
    (srcApart : ∀ i < (s.value 12).toNat, (s.value 11).toNat + i < Memmove.spill (s.value 2) ∨
      Memmove.spill (s.value 2) + 4 ≤ (s.value 11).toNat + i)
    (dstApart : ∀ byte, Memmove.spill (s.value 2) ≤ byte → byte < Memmove.spill (s.value 2) + 4 →
      byte < (s.value 10).toNat ∨ (s.value 10).toNat + (s.value 12).toNat ≤ byte) :
    ∃ steps final,
      CallResult ((Memmove.program offset bodyOffset).images shimBase) (StackRange.below (s.value 2) 32)
        (Policy image sp stackBytes regions m) (s.value 1) steps (sync shimBase frame s) final ∧
      Memmove.CopyResult (sync shimBase frame s) final (s.value 2) (s.value 10) (s.value 11) (s.value 12) ∧
      FrameOK image m resume (resumeFrame final resume) ∧
      sync callerBase (resumeFrame final resume) (capture final callerPC) = final ∧
      ∀ r ∈ regsTracked, reg_of_fin r ∉ CallClobbered → (capture final callerPC).value r = s.value r := by
  have shimIn : Memmove.shimText shimBase offset ∈ (Memmove.program offset bodyOffset).images shimBase := by
    rw [Memmove.programImages]; exact List.mem_cons_self
  have bodyIn : Memmove.text bodyBase ∈ (Memmove.program offset bodyOffset).images shimBase := by
    rw [Memmove.programImages, placed]; simp
  have multiply := snapshotMultiply ok.multiply s shimBase
  have pma := (snapshotPma s shimBase frame).trans ok.pma
  have shimCtx := pmaContextAt entry shimMember (LinkedImage.prefixOfSelf _)
    (reserved _ shimMember) child.mode multiply (child.loaded _ shimIn)
    shimDecodes shimUncompressed pma (child.beforeResume shimIn)
  have bodyCtx := pmaContextAt entry bodyMember (LinkedImage.prefixOfSelf _)
    (reserved _ bodyMember) child.mode multiply (child.loaded _ bodyIn)
    Memmove.bodyDecodes bodyUncompressed pma (child.beforeResume bodyIn)
  obtain ⟨steps, final, called, copied, present⟩ := Memmove.linkedCall shimLink placed child shimCtx bodyCtx
    ((readXReg_succ (reg := 10)).mp (syncRead s (index := 10) (by decide)))
    ((readXReg_succ (reg := 11)).mp (syncRead s (index := 11) (by decide)))
    ((readXReg_succ (reg := 12)).mp (syncRead s (index := 12) (by decide)))
    copy readSpill writeSpill srcApart dstApart
  exact ⟨steps, final, called, copied,
    resumeSnapshot entry reserved ok s called.registers called.memory present
      (link ▸ called.returnPC) (link ▸ called.returnNextPC)⟩

end Routines.BoundedVec
