import Helpers.Memmove.Certificate
import Riscfree.RV32.LinkedCalls

/-!
# Caller-side composition corollary for the version 1 `memmove` certificate

Layer 3 convenience module under `proof/Helpers/Memmove/` (proof-only; excluded
from every specification's approval closure by the `Helpers` prefix rule).

`callAtSite` wraps `Helpers.Memmove.call` and `CallSite.compose` for a caller
that has allocated `callerBytes` of stack (`callerBytes % 16 = 0`) and reached
the linked `memmove` trampoline via a `CallSite`. It discharges the subprogram
`CallEntry`, disjointness, continuation-outside-callee, PMA transport, and
post-call `Mem.move` / caller-spill reconciliation once, instead of repeating
them at every call site.
-/

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree Riscfree.RV32

/-- Witness that the pinned `memmove` trampoline and body appear in a caller
program's helper images with matching jump offset. -/
structure InProgram (outer : Program) (base : Word) (hi : BitVec 20) (lo : BitVec 12)
    (shimBase bodyBase : Word) (bodyOffset : Int) : Prop where
  reaches : shimBase + shimTarget hi lo = bodyBase
  placed : shimBase + BitVec.ofInt 32 bodyOffset = bodyBase
  shimInHelpers : shimText shimBase hi lo ∈ (outer.images base).tail
  bodyInHelpers : text bodyBase ∈ (outer.images base).tail

private theorem shimNeBody (shimBase bodyBase : Word) (hi : BitVec 20) (lo : BitVec 12) :
    shimText shimBase hi lo ≠ text bodyBase := by
  intro same
  have lenEq : (shimText shimBase hi lo).code.length = (text bodyBase).code.length :=
    congrArg (fun img => img.code.length) same
  have hShim : (shimAt hi lo).length = 2 := rfl
  have hBody : body.length = 246 := by decide +kernel
  change (shimAt hi lo).length = body.length at lenEq
  omega

private theorem imagesSubset {outer : Program} {base shimBase bodyBase : Word}
    {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (placement : InProgram outer base hi lo shimBase bodyBase bodyOffset) :
    ∀ image ∈ (program hi lo bodyOffset).images shimBase, image ∈ outer.images base := by
  intro image member
  have tailSub : ∀ img ∈ (outer.images base).tail, img ∈ outer.images base :=
    fun img h => List.mem_cons_of_mem _ h
  simp only [program, Program.images, List.map, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact tailSub _ placement.shimInHelpers
  · have eq : ({ base := shimBase + BitVec.ofInt 32 bodyOffset, code := body } : LinkedImage) =
        text bodyBase := by
      rw [placement.placed]
    rw [eq]
    exact tailSub _ placement.bodyInHelpers

private theorem pairwiseSymmMem {α : Type} {R : α → α → Prop}
    (symm : ∀ a b, R a b → R b a) {l : List α} (pw : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : R a b := by
  induction pw with
  | nil => simp at ha
  | cons hx hxs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl ne
    · exact hx b hb
    · exact symm _ _ (hx a ha)
    · exact ih ha hb

private theorem calleeDisjoint {outer : Program} {base shimBase bodyBase : Word}
    {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (placement : InProgram outer base hi lo shimBase bodyBase bodyOffset)
    (outerDisjoint : outer.Disjoint base) :
    (program hi lo bodyOffset).Disjoint shimBase := by
  have tailPw := (List.pairwise_cons.mp outerDisjoint).2
  have apart :
      (shimText shimBase hi lo).base.toNat + 4 * (shimText shimBase hi lo).code.length ≤
        (text bodyBase).base.toNat ∨
      (text bodyBase).base.toNat + 4 * (text bodyBase).code.length ≤
        (shimText shimBase hi lo).base.toNat :=
    pairwiseSymmMem (fun _ _ h => h.symm) tailPw placement.shimInHelpers placement.bodyInHelpers
      (shimNeBody shimBase bodyBase hi lo)
  unfold Program.Disjoint
  simp only [program, Program.images, List.map, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.Pairwise.nil, and_true, forall_eq]
  rw [placement.placed]
  exact ⟨apart, fun _ h => False.elim h⟩

private theorem continuationOutside {outer : Program} {base shimBase bodyBase cont : Word}
    {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (placement : InProgram outer base hi lo shimBase bodyBase bodyOffset)
    (outerDisjoint : outer.Disjoint base)
    (contInMain : base.toNat ≤ cont.toNat ∧ cont.toNat < base.toNat + 4 * outer.main.length) :
    ¬ (program hi lo bodyOffset).text shimBase cont.toNat := by
  intro ⟨image, member, low, high⟩
  have headApart := (List.pairwise_cons.mp outerDisjoint).1
  simp only [program, Program.images, List.map, List.mem_cons, List.not_mem_nil, or_false] at member
  have inTail : image ∈ (outer.images base).tail := by
    rcases member with rfl | rfl
    · exact placement.shimInHelpers
    · have eq : ({ base := shimBase + BitVec.ofInt 32 bodyOffset, code := body } : LinkedImage) =
          text bodyBase := by
        rw [placement.placed]
      rw [eq]
      exact placement.bodyInHelpers
  have apart := headApart image inTail
  dsimp only at apart
  omega

private theorem subStackChildAt {sp : Word} {callerBytes : Nat}
    (fits : callerBytes + 32 ≤ sp.toNat) (spAligned : sp.toNat % 16 = 0)
    (callerAligned : callerBytes % 16 = 0) :
    (frame (sp - BitVec.ofNat 32 callerBytes)).childAt
      (StackRange.below sp (callerBytes + 32)) (sp - BitVec.ofNat 32 callerBytes) := by
  have small : callerBytes < 2 ^ 32 := by have := sp.isLt; omega
  have subNat : (sp - BitVec.ofNat 32 callerBytes).toNat = sp.toNat - callerBytes := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · simp only [frame, StackRange.below, subNat]; omega
  · simp only [frame, StackRange.below, subNat]; omega
  · rw [subNat]; omega

private theorem transportPermission {first second : Machine} {range : ByteRange} {write : Bool}
    (perm : RangePermission first range write)
    (pmaSame : second.regs.get? Register.pma_regions = first.regs.get? Register.pma_regions) :
    RangePermission second range write := by
  intro address width widths aligned inside
  obtain ⟨regions, region, read, matched, allowed⟩ := perm address width widths aligned inside
  exact ⟨regions, region, readReg_succ.mpr (pmaSame.trans (readReg_succ.mp read)), matched, allowed⟩

/-- `CallSite`-shaped corollary of `Helpers.Memmove.call`.

Given a caller at `entry : CallEntry outer base resume sp (callerBytes + 32) machine`
that has executed its prologue (modifying only memory inside `StackRange.below sp callerBytes`
and general-purpose registers / PC) and jumped to `shimBase` via `site`, this theorem:
1. builds `CallEntry` for `Memmove.program` on `entered`,
2. invokes `Helpers.Memmove.call`,
3. supplies the `CallSite.compose` step for any post-call `epilogue` trace, and
4. reconciles the post-call memory with `Mem.move machine.mem` outside the combined
   `(callerBytes + 32)`-byte stack. -/
theorem callAtSite {outer : Program} {base shimBase bodyBase resume cont sp dst src count : Word}
    {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int} {callerBytes : Nat}
    {callerPolicy : AccessPolicy} {machine beforeCall entered : Machine}
    (entry : CallEntry outer base resume sp (callerBytes + 32) machine)
    (placement : InProgram outer base hi lo shimBase bodyBase bodyOffset)
    (site : CallSite (outer.images base) (StackRange.below sp (callerBytes + 32)) callerPolicy
      resume cont (shimText shimBase hi lo) beforeCall entered)
    (callerAligned : callerBytes % 16 = 0)
    (contInMain : base.toNat ≤ cont.toNat ∧ cont.toNat < base.toNat + 4 * outer.main.length)
    (contAligned : cont.toNat % 4 = 0)
    (enteredSp : entered.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes))
    (enteredCsrs : ∀ key, (∀ index : Fin 32, reg_of_fin index ≠ key) →
      key ≠ Register.PC → key ≠ Register.nextPC →
      entered.regs.get? key = machine.regs.get? key)
    (enteredRegisters : IntegerRegistersPresent entered)
    (enteredMemOutside : ∀ address, ¬ (StackRange.below sp callerBytes).contains address 1 →
      entered.mem[address]? = machine.mem[address]?)
    (enteredDst : entered.regs.get? Register.x10 = some dst)
    (enteredSrc : entered.regs.get? Register.x11 = some src)
    (enteredCount : entered.regs.get? Register.x12 = some count)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (aligned : Aligned dst src count)
    (destinationFits : DestinationFits dst count)
    (sourceFits : SourceFits src count)
    (sourcePresent : ∀ offset < count.toNat, ∃ byte, machine.mem[src.toNat + offset]? = some byte)
    (sourceReadable : RangePermission machine (source src count) false)
    (destinationWritable : RangePermission machine (destination dst count) true)
    (stackApartSource : ∀ offset < count.toNat,
      ¬ (StackRange.below sp (callerBytes + 32)).contains (src.toNat + offset) 1)
    (stackApartDestination : ∀ offset < count.toNat,
      ¬ (StackRange.below sp (callerBytes + 32)).contains (dst.toNat + offset) 1)
    (codeApart : ∀ byte, outer.text base byte → ¬ (destination dst count).contains byte 1)
    (policyAllows : (policy (sp - BitVec.ofNat 32 callerBytes) dst src count).refines callerPolicy) :
    ∃ (steps : Nat) (returned : Machine),
      CallResult ((program hi lo bodyOffset).images shimBase)
        (frame (sp - BitVec.ofNat 32 callerBytes))
        (policy (sp - BitVec.ofNat 32 callerBytes) dst src count)
        cont steps entered returned ∧
      (∀ {after : Nat} {final : Machine},
        LinkedTrace (outer.images base) (StackRange.below sp (callerBytes + 32)) callerPolicy
          resume after returned final →
        LinkedTrace (outer.images base) (StackRange.below sp (callerBytes + 32)) callerPolicy
          resume (1 + steps + after) beforeCall final) ∧
      returned.regs.get? Register.x10 = some dst ∧
      returned.regs.get? Register.x2 = some (sp - BitVec.ofNat 32 callerBytes) ∧
      (∀ address, ¬ (StackRange.below sp (callerBytes + 32)).contains address 1 →
        returned.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?) ∧
      IntegerRegistersPresent returned := by
  let sp' := sp - BitVec.ofNat 32 callerBytes
  have stackFits := entry.stackFits
  have strictStack : callerBytes + 32 < sp.toNat := by
    rcases entry.frameFits with empty | fits
    · omega
    · exact fits
  have spAligned := entry.stackAligned
  have small : callerBytes < 2 ^ 32 := by have := sp.isLt; omega
  have sp'Nat : sp'.toNat = sp.toNat - callerBytes := by
    change (sp - BitVec.ofNat 32 callerBytes).toNat = sp.toNat - callerBytes
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
    omega
  have nested := subStackChildAt stackFits spAligned callerAligned
  have callerFrameSub : (StackRange.below sp callerBytes).subrange
      (StackRange.below sp (callerBytes + 32)) :=
    StackRange.belowSubrange (Nat.le_add_right callerBytes 32)
  have pmaSame : entered.regs.get? Register.pma_regions = machine.regs.get? Register.pma_regions :=
    enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)
  have subset := imagesSubset placement
  have enteredMode : MachineMode entered cont :=
    { toMachineState := entry.mode.toMachineState.transfer enteredCsrs
      returnLow := by
        have even : cont[0] = false := by
          have := BitVec.getElem_eq_testBit_toNat cont 0
          rw [this, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        exact (BitVec.and_comm _ _).trans (maskEven cont even)
      returnNext := by
        have := BitVec.getElem_eq_testBit_toNat cont 1
        rw [this, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      ra := readReg_succ.mpr site.link }
  have calleeLoaded : ∀ image ∈ (program hi lo bodyOffset).images shimBase, image.loaded entered := by
    intro image member
    have outerMem := subset image member
    have orig := entry.loaded image outerMem
    have sameMem : image.loaded { machine with mem := entered.mem } :=
      orig.withMemory entered.mem fun byte low high =>
        enteredMemOutside byte fun inCaller =>
          entry.textOutsideStack byte ⟨image, outerMem, low, high⟩
            (StackRange.containsParent callerFrameSub inCaller)
    exact sameMem.transfer pmaSame rfl
  have calleeEntry : CallEntry (program hi lo bodyOffset) shimBase cont sp' 32 entered :=
    { pc := site.entryPC
      nextPC := site.entryNextPC
      mode := enteredMode
      registers := enteredRegisters
      loaded := calleeLoaded
      disjoint := calleeDisjoint placement entry.disjoint
      resumeOutside := continuationOutside placement entry.disjoint contInMain
      sp := enteredSp
      stackAligned := nested.2.2
      frameFits := .inr (by omega)
      stackAccessible := by
        intro address width widths widthAligned inside
        obtain ⟨regions, region, read, matched, readable, writable⟩ :=
          entry.stackAccessible address width widths widthAligned
            (StackRange.containsParent nested.1 inside)
        exact ⟨regions, region, readReg_succ.mpr (pmaSame.trans (readReg_succ.mp read)),
          matched, readable, writable⟩
      textOutsideStack := by
        intro address ⟨img, mem, low, high⟩ inside
        exact entry.textOutsideStack address ⟨img, subset img mem, low, high⟩
          (StackRange.containsParent nested.1 inside) }
  have enteredMultiply : ∃ misa, Sail.readReg Register.misa entered = .ok misa entered ∧
      _get_Misa_M misa = 1#1 := by
    obtain ⟨misa, read, ext⟩ := multiply
    have same := enteredCsrs Register.misa (by decide) (by decide) (by decide)
    exact ⟨misa, readReg_succ.mpr (same.trans (readReg_succ.mp read)), ext⟩
  have enteredSrcPresent : ∀ offset < count.toNat, ∃ byte, entered.mem[src.toNat + offset]? = some byte := by
    intro offset inside
    rw [enteredMemOutside (src.toNat + offset) fun inCaller =>
      stackApartSource offset inside (StackRange.containsParent callerFrameSub inCaller)]
    exact sourcePresent offset inside
  have childFrameApartSource : ∀ offset < count.toNat, ¬ (frame sp').contains (src.toNat + offset) 1 :=
    fun offset inside inChild => stackApartSource offset inside (StackRange.containsParent nested.1 inChild)
  have childFrameApartDst : ∀ offset < count.toNat, ¬ (frame sp').contains (dst.toNat + offset) 1 :=
    fun offset inside inChild => stackApartDestination offset inside (StackRange.containsParent nested.1 inChild)
  have childCodeApart : ∀ byte, (program hi lo bodyOffset).text shimBase byte →
      ¬ (destination dst count).contains byte 1 :=
    fun byte ⟨img, mem, low, high⟩ => codeApart byte ⟨img, subset img mem, low, high⟩
  obtain ⟨childSteps, returned, childResult, returnedA0, returnedMem, returnedPresent⟩ :=
    call placement.reaches placement.placed calleeEntry enteredMultiply
      enteredDst enteredSrc enteredCount aligned destinationFits sourceFits enteredSrcPresent
      (transportPermission sourceReadable pmaSame)
      (transportPermission destinationWritable pmaSame)
      childFrameApartSource childFrameApartDst childCodeApart
  refine ⟨childSteps, returned, childResult, ?_, returnedA0,
    childResult.registers.stack.trans enteredSp, ?_, returnedPresent⟩
  · intro after final callerAfter
    exact (CallSite.compose site childResult callerAfter subset enteredSp nested policyAllows
      (fun img mem idx => entry.beforeResume (subset img mem) idx)).1
  · intro address outsideStack
    have outsideChild : ¬ (frame sp').contains address 1 :=
      fun inChild => outsideStack (StackRange.containsParent nested.1 inChild)
    rw [returnedMem address outsideChild, Mem.moveByte, Mem.moveByte]
    split
    · next inside =>
      exact enteredMemOutside (src.toNat + (address - dst.toNat)) fun inCaller =>
        stackApartSource (address - dst.toNat) (by omega)
          (StackRange.containsParent callerFrameSub inCaller)
    · next outside =>
      exact enteredMemOutside address fun inCaller =>
        outsideStack (StackRange.containsParent callerFrameSub inCaller)

end Riscfree.Helpers.Memmove
