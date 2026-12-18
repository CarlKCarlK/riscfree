import Riscfree.RV32.Concrete

/-!
# Counterexamples to a concrete call contract

Provide an admissible starting machine and a Sail prefix with a bad outcome.
The prefix determines either the only possible return or a state that every
returning trace would have to traverse.
-/

namespace Riscfree.RV32.Concrete

open LeanRV32D LeanRV32D.Functions RV32IM

theorem Prefix.rejectReturn {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image stackBytes args input resume sp start count endpoint}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image stackBytes args input resume sp start)
    (returned : endpoint.regs.get? Register.PC = some resume)
    (badPost : ¬ behavior.post args input start endpoint) :
    ¬ CorrectCall behavior image stackBytes := by
  intro correct
  obtain ⟨_, _, call, post⟩ := correct args input resume sp start entry
  exact badPost (execution.returnUnique returned call.trace call.returnPC ▸ post)

theorem Prefix.rejectStack {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image stackBytes args input resume sp start count endpoint}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image stackBytes args input resume sp start)
    (outside : ¬ (StackRange.below sp stackBytes).spWithin endpoint) :
    ¬ CorrectCall behavior image stackBytes := by
  intro correct
  obtain ⟨_, _, call, _⟩ := correct args input resume sp start entry
  exact execution.stackViolation outside call.trace call.returnPC

/-- A wrong first return from a caller supplying the reviewed budget rules
out every candidate implementation stack requirement. -/
theorem Prefix.rejectVerifiedReturn {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image args input resume sp start count endpoint}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image behavior.stackBudget args input resume sp start)
    (returned : endpoint.regs.get? Register.PC = some resume)
    (badPost : ¬ behavior.post args input start endpoint) :
    IncorrectCall behavior image :=
  fun _ verified =>
    execution.rejectReturn (entry.shrink verified.budget) returned badPost verified.correct

/-- A stack violation at the full reviewed budget also violates each smaller
range a certificate could claim. -/
theorem Prefix.rejectVerifiedStack {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image args input resume sp start count endpoint}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image behavior.stackBudget args input resume sp start)
    (outside : ¬ (StackRange.below sp behavior.stackBudget).spWithin endpoint) :
    IncorrectCall behavior image :=
  fun _ verified => execution.rejectStack (entry.shrink verified.budget)
    (fun inside => outside (StackRange.spWithinParent (StackRange.belowSubrange verified.budget) inside))
    verified.correct

private theorem callPolicyRefines {image : ExecutableImage} {small large : StackRange}
    {regions : List CallerRegion} (nested : small.subrange large) :
    (callPolicy image small regions).refines (callPolicy image large regions) := by
  constructor
  · rintro address width ⟨supported, caller | constant⟩
    · exact ⟨supported, Or.inl fun byte low high =>
        (caller byte low high).imp (StackRange.containsParent nested) id⟩
    · exact ⟨supported, Or.inr constant⟩
  · rintro address width ⟨supported, stack | caller⟩
    · exact ⟨supported, Or.inl (StackRange.containsParent nested stack)⟩
    · exact ⟨supported, Or.inr caller⟩

/-- A returning trace must execute the instruction at a prefix endpoint
before the return address. Its fetch and decode agree with the concrete
witness, so it must justify that same instruction's access. -/
theorem Prefix.rejectVerifiedAccess {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image args input resume sp start count endpoint word operation}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image behavior.stackBudget args input resume sp start)
    (before : endpoint.regs.get? Register.PC ≠ some resume)
    (fetched : fetch () endpoint = .ok (.F_Base word) endpoint)
    (decoded : ext_decode word endpoint = .ok operation endpoint)
    (forbidden : ∀ next, ¬ StepAccess
      (callPolicy image (StackRange.below sp behavior.stackBudget) (behavior.regions args input))
      operation endpoint next) :
    IncorrectCall behavior image := by
  intro _ verified
  obtain ⟨_, _, call, _⟩ := (verified.forBudget entry).2
  obtain ⟨_, rest⟩ := execution.finalAgrees call.trace call.returnPC
  cases rest with
  | done => exact before call.returnPC
  | next image member index pc beforeStop inside mode traceFetch traceDecode retired access rest =>
    have wordAgrees : image.code[index.val].1 = word := by
      have same := traceFetch.symm.trans fetched
      injection same with fetchedAgrees
      injection fetchedAgrees
    rw [wordAgrees] at traceDecode
    have operationAgrees : image.code[index.val].2 = operation := by
      have same := traceDecode.symm.trans decoded
      injection same
    rw [operationAgrees] at access
    exact forbidden _ (access.weaken (callPolicyRefines (StackRange.belowSubrange verified.budget)))

/-- A load from a forbidden effective address refutes every certificate. -/
theorem Prefix.rejectVerifiedLoad {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image args input resume sp start count endpoint word imm source destination unsigned width pointer}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image behavior.stackBudget args input resume sp start)
    (before : endpoint.regs.get? Register.PC ≠ some resume)
    (fetched : fetch () endpoint = .ok (.F_Base word) endpoint)
    (decoded : ext_decode word endpoint = .ok (.LOAD (imm, source, destination, unsigned, width)) endpoint)
    (pointerRead : read_xreg (regidx_to_fin source) endpoint = .ok pointer endpoint)
    (forbidden : ¬ (callPolicy image (StackRange.below sp behavior.stackBudget) (behavior.regions args input)).read
      (pointer + imm.signExtend 32).toNat width) :
    IncorrectCall behavior image := by
  apply execution.rejectVerifiedAccess entry before fetched decoded
  intro next access
  cases access with
  | pure known => contradiction
  | load traceRead allowed _ =>
    have same := traceRead.symm.trans pointerRead
    injection same with pointerAgrees
    exact forbidden (pointerAgrees ▸ allowed)

/-- A store to a forbidden effective address refutes every certificate,
including when the stored bytes already hold the same values. -/
theorem Prefix.rejectVerifiedStore {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image args input resume sp start count endpoint word imm source destination width pointer}
    (execution : Prefix resume count start endpoint)
    (entry : Admissible behavior image behavior.stackBudget args input resume sp start)
    (before : endpoint.regs.get? Register.PC ≠ some resume)
    (fetched : fetch () endpoint = .ok (.F_Base word) endpoint)
    (decoded : ext_decode word endpoint = .ok (.STORE (imm, source, destination, width)) endpoint)
    (pointerRead : read_xreg (regidx_to_fin destination) endpoint = .ok pointer endpoint)
    (forbidden : ¬ (callPolicy image (StackRange.below sp behavior.stackBudget) (behavior.regions args input)).write
      (pointer + imm.signExtend 32).toNat width) :
    IncorrectCall behavior image := by
  apply execution.rejectVerifiedAccess entry before fetched decoded
  intro next access
  cases access with
  | pure known => contradiction
  | store traceRead allowed _ =>
    have same := traceRead.symm.trans pointerRead
    injection same with pointerAgrees
    exact forbidden (pointerAgrees ▸ allowed)

private theorem trackedMember {index : Fin 32} (nonzero : index ≠ 0) :
    index ∈ tracked Snapshot := by
  fin_cases index
  · exact (nonzero rfl).elim
  all_goals decide

theorem System.pmaAt {frame : Machine} (system : System frame) (state : Snapshot) :
    Sail.readReg Register.pma_regions (sync 0 frame state) =
      .ok [wholeSpaceRegion] (sync 0 frame state) :=
  syncReadFrame state _ (by decide) (by decide) (by decide) system.regions

theorem System.callEntry {frame : Machine} (system : System frame) (state : Snapshot)
    (program : Program) (stackBytes : Nat)
    (loaded : ∀ image ∈ program.images state.pc, image.loaded frame)
    (disjoint : program.Disjoint state.pc)
    (resumeOutside : ¬ program.text state.pc (state.value 1).toNat)
    (stackAligned : (state.value 2).toNat % 16 = 0)
    (stackFits : StackFits stackBytes (state.value 2).toNat)
    (textOutsideStack : ∀ address, program.text state.pc address →
      ¬ (StackRange.below (state.value 2) stackBytes).contains address 1)
    (resumeLow : state.value 1 &&& 0xfffffffe = state.value 1)
    (resumeNext : (state.value 1)[1] = false) :
    CallEntry program state.pc (state.value 1) (state.value 2) stackBytes (sync 0 frame state) where
  pc := pcAt state
  nextPC := by
    let trackedFrame := writeTracked (tracked Snapshot) state.value frame
    let pc := 0#32 + state.pc
    let entered := write_reg_state trackedFrame Register.nextPC pc
    change (write_reg_state entered Register.PC pc).regs.get? Register.nextPC = some state.pc
    exact (readUnchanged entered pc (by decide : Register.PC ≠ Register.nextPC)).trans
      ((writeReg_get_same (register := Register.nextPC) (value := pc) trackedFrame).trans
        (congrArg some (BitVec.zero_add state.pc)))
  mode := ⟨system.mode.atSync 0 state, resumeLow, resumeNext,
    syncRead state (index := 1) (by decide)⟩
  registers := by
    intro index nonzero
    obtain ⟨number, bound⟩ := index
    cases number with
    | zero => exact (nonzero rfl).elim
    | succ number =>
      exact ⟨_, readXReg_succ.mp (syncRead state (trackedMember nonzero))⟩
  loaded := fun image member => (loaded image member).atSync 0 state
  disjoint := disjoint
  resumeOutside := resumeOutside
  sp := (readReg_succ (reg := Register.x2)).mp (syncRead state (index := 2) (by decide))
  stackAligned := stackAligned
  frameFits := stackFits
  stackAccessible := by
    intro address width supported _ inside
    have smallWidth : width ≤ 4 := by simp at supported; omega
    have fits := (state.value 2).isLt
    have below : address.toNat + width ≤ (state.value 2).toNat := inside.2.2
    exact ⟨[wholeSpaceRegion], wholeSpaceRegion, system.pmaAt state,
      wholeSpaceMatches address width smallWidth (by omega), rfl, rfl⟩
  textOutsideStack := textOutsideStack

end Riscfree.RV32.Concrete

namespace Riscfree.RV32.CodeImage

/-- Reindex a contiguous part of a loaded image. This lets a concrete witness
pack adjacent linked symbols into one memory initializer. -/
theorem slice {code : Code} {base : BitVec 32} {frame : Machine}
    (loaded : CodeImage code base frame) (offset : Nat) (part : Code)
    (bounds : offset + part.length ≤ code.length)
    (startFits : base.toNat + offset * 4 < 2 ^ 32)
    (words : ∀ index (inside : index < part.length), code[offset + index]'(by omega) = part[index]) :
    CodeImage part (base + BitVec.ofNat 32 (offset * 4)) frame := by
  have fits := loaded.fits
  have address : (base + BitVec.ofNat 32 (offset * 4)).toNat = base.toNat + offset * 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset * 4 < 2 ^ 32)]
    exact Nat.mod_eq_of_lt (by omega)
  have aligned := loaded.aligned
  obtain ⟨regions, regionRead, executable⟩ := loaded.executable
  refine ⟨by rw [address]; omega, by rw [address]; omega, ⟨regions, regionRead, ?_⟩, ?_⟩
  · intro index inside
    have shift : (BitVec.ofNat 32 (offset * 4) + BitVec.ofNat 32 (index * 4)) =
        BitVec.ofNat 32 ((offset + index) * 4) := by
      rw [Nat.add_mul, BitVec.ofNat_add]
    rw [BitVec.add_assoc base, shift]
    exact executable (offset + index) (by omega)
  · intro index inside
    rw [address, show base.toNat + offset * 4 + index * 4 = base.toNat + (offset + index) * 4 by omega,
      ← words index inside]
    exact loaded.words _ _

theorem left {first second : Code} {base : BitVec 32} {frame : Machine}
    (loaded : CodeImage (first ++ second) base frame) : CodeImage first base frame := by
  have part := loaded.slice 0 first (by simp) (by simpa using base.isLt)
    (fun _ inside => by simpa using (List.getElem_append_left' inside second).symm)
  simpa using part

theorem right {first second : Code} {base : BitVec 32} {frame : Machine}
    (loaded : CodeImage (first ++ second) base frame)
    (startFits : base.toNat + first.length * 4 < 2 ^ 32) :
    CodeImage second (base + BitVec.ofNat 32 (first.length * 4)) frame :=
  loaded.slice first.length second (by simp) startFits
    (fun _ inside => by simpa only [Nat.add_comm] using (List.getElem_append_right' first inside).symm)

end Riscfree.RV32.CodeImage
