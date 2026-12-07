import Helpers.Memmove.Frame
import Helpers.Memmove.Registers

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Call.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-- The shim with immediates `hi` and `lo` and the body `bodyOffset` bytes from
the shim's entry. -/
def program (hi : BitVec 20) (lo : BitVec 12) (bodyOffset : Int) : Program := ⟨shimAt hi lo, [⟨bodyOffset, body⟩]⟩

theorem programImages (shimBase : Word) (hi : BitVec 20) (lo : BitVec 12) (bodyOffset : Int) :
    (program hi lo bodyOffset).images shimBase =
      [shimText shimBase hi lo, text (shimBase + BitVec.ofInt 32 bodyOffset)] := rfl

def spill (sp : Word) : Nat := (sp - 32#32 + 28#32).toNat

/-- The destination holds the original source bytes. Except for that
destination and the actual four-byte ABI spill, all memory is preserved. -/
structure CopyResult (entry final : Machine) (sp dst src count : Word) : Prop where
  returned : final.regs.get? Register.x10 = some dst
  copied : ∀ i < count.toNat, final.mem[dst.toNat + i]? = entry.mem[src.toNat + i]?
  untouched : ∀ byte, (byte < dst.toNat ∨ dst.toNat + count.toNat ≤ byte) →
    (byte < spill sp ∨ spill sp + 4 ≤ byte) → final.mem[byte]? = entry.mem[byte]?

private theorem trackedClobbered (reg : Fin 32) (member : reg ∈ tracked Cursor) :
    reg_of_fin reg ∈ CallClobbered := by
  change reg ∈ ([5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem splice {image : LinkedImage} {range : StackRange} {policy : AccessPolicy}
    {stop : Word} {steps : Nat} {first last : Machine}
    (trace : LinkedTrace [image] range policy stop steps first last)
    {shimBase : Word} {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (member : image ∈ (program hi lo bodyOffset).images shimBase)
    (separate : ∀ index, image.address index ≠ stop) :
    LinkedTrace ((program hi lo bodyOffset).images shimBase) range policy stop steps first last :=
  trace.weaken (by simpa) ⟨Nat.le_refl _, Nat.le_refl _⟩ (policy.refines_refl)
    (by simpa using separate)

private theorem snapshotRead {machine : Machine} {reg : Fin 32} {word : Word}
    (read : read_xreg reg machine = .ok word machine) :
    (match read_xreg reg machine with | .ok result _ => result | .error .. => 0) = word := by
  rw [read]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
/-- Actual linked RV32 memmove, with aligned source, destination, and count.
The source may overlap the destination in either direction. The stack
premises isolate the saved register from both buffers. The execution uses the
two-word tail-call shim and the pinned compiler's linked body. -/
theorem linkedCall {shimBase bodyBase : Word} {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (link : ShimLink shimBase bodyBase hi lo) (placed : shimBase + BitVec.ofInt 32 bodyOffset = bodyBase)
    {machine : Machine} {policy : AccessPolicy} {resume sp dst src count : Word}
    (entry : CallEntry (program hi lo bodyOffset) shimBase resume sp 32 machine)
    (shimCtx : WordContext (shimText shimBase hi lo) policy resume machine)
    (bodyCtx : WordContext (text bodyBase) policy resume machine)
    (dstRead : machine.regs.get? Register.x10 = some dst)
    (srcRead : machine.regs.get? Register.x11 = some src)
    (countRead : machine.regs.get? Register.x12 = some count)
    (copy : AlignedCopy bodyBase policy machine src.toNat dst.toNat count.toNat)
    (readSpill : policy.read (spill sp) 4)
    (writeSpill : policy.write (spill sp) 4)
    (srcApart : ∀ i < count.toNat, src.toNat + i < spill sp ∨ spill sp + 4 ≤ src.toNat + i)
    (dstSpillApart : ∀ byte, spill sp ≤ byte → byte < spill sp + 4 →
      byte < dst.toNat ∨ dst.toNat + count.toNat ≤ byte) :
    ∃ (steps : Nat) (final : Machine),
      CallResult ((program hi lo bodyOffset).images shimBase) (StackRange.below sp 32) policy resume steps
        machine final ∧
      CopyResult machine final sp dst src count ∧ IntegerRegistersPresent final := by
  let s : Cursor := ⟨0, fun reg =>
    match read_xreg reg machine with | .ok result _ => result | .error .. => 0⟩
  have initial : sync shimBase machine s = machine := by
    apply syncSelf
    · intro reg member
      have nonzero : reg ≠ 0 := fun same => RegisterView.nonzero (Snapshot := Cursor) (same ▸ member)
      obtain ⟨word, value⟩ := entry.registers reg nonzero
      have loaded : ∃ bits : Word, read_xreg reg machine = .ok bits machine := by
        change reg ∈ ([5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨word, readXReg_succ.mpr value⟩
      obtain ⟨word, load⟩ := loaded
      change read_xreg reg machine = .ok (s.value reg) machine
      have valueAt : s.value reg = word := snapshotRead load
      rwa [valueAt]
    · change machine.regs.get? Register.PC = some (shimBase + 0#32)
      rw [BitVec.add_zero]; exact entry.pc
    · change machine.regs.get? Register.nextPC = some (shimBase + 0#32)
      rw [BitVec.add_zero]; exact entry.nextPC
  obtain ⟨saved, savedRead⟩ := entry.registers 8 (by decide)
  let innerSP := sp - 32#32
  let range := StackRange.below sp 32
  have innerNat : innerSP.toNat = sp.toNat - 32 := by
    apply BitVec.toNat_sub_of_le
    exact entry.stackFits
  have low : range.low ≤ innerSP.toNat := by rw [innerNat]; exact Nat.le_refl _
  have high : innerSP.toNat ≤ range.high := by rw [innerNat]; exact Nat.sub_le _ _
  have entryLow : range.low ≤ sp.toNat := Nat.sub_le _ _
  have entryHigh : sp.toNat ≤ range.high := Nat.le_refl _
  have restoreSP : innerSP + 32#32 = sp := BitVec.sub_add_cancel _ _
  have startDst : s.value 10 = dst := snapshotRead ((readXReg_succ (reg := 10)).mpr dstRead)
  have startSrc : s.value 11 = src := snapshotRead ((readXReg_succ (reg := 11)).mpr srcRead)
  have startCount : s.value 12 = count := snapshotRead ((readXReg_succ (reg := 12)).mpr countRead)
  obtain ⟨start, startPC, aDst, aSrc, aCount, tail⟩ :=
    shimSteps link shimCtx (StackRange.spAtTop entry.sp : range.spWithin machine) s rfl
  have restored : callerFrame machine sp saved = machine :=
    callerFrameSame machine sp saved entry.sp savedRead
  have enter := prologue bodyCtx start startPC sp saved low high entryLow entryHigh writeSpill
  rw [syncCallCursor, restored] at enter
  let spilled := setWord machine (spill sp) saved
  let inner := callerFrame spilled innerSP saved
  have innerCtx : WordContext (text bodyBase) policy resume inner :=
    contextWithFrame (bodyCtx.afterStore saved writeSpill) innerSP saved
  have innerStack : range.spWithin inner :=
    ⟨innerSP, callerFrameSP spilled innerSP saved, low, high⟩
  have moving : AlignedCopy bodyBase policy inner ((jump start 8).value 11).toNat
      ((jump start 8).value 10).toNat ((jump start 8).value 12).toNat := by
    change AlignedCopy bodyBase policy inner (start.value 11).toNat
      (start.value 10).toNat (start.value 12).toNat
    rw [aSrc, aDst, aCount, startSrc, startDst, startCount]
    exact copyWithSpill copy (spill sp) innerSP saved srcApart
  obtain ⟨steps, frame, last, traversed, finalCtx, sameRegs, endPC, endDst, progress⟩ :=
    alignedBody innerCtx innerStack (jump start 8) rfl moving
  change last.value 10 = start.value 10 at endDst
  change Progress inner.mem frame.mem (start.value 11).toNat
    (start.value 10).toNat 0 (start.value 12).toNat at progress
  rw [aSrc, aDst, aCount, startSrc, startDst, startCount] at progress
  have stackPreserved : frame.regs.get? Register.x2 = some innerSP := by
    rw [sameRegs]
    exact callerFrameSP spilled innerSP saved
  have savedPreserved : frame.regs.get? Register.x8 = some saved := by
    rw [sameRegs]
    exact callerFrameSaved spilled innerSP saved
  have savedWord : WordAt frame.mem (spill sp) saved :=
    (wordAtStore machine.mem (spill sp) saved).congr fun byte low high =>
      progress.untouched byte (by simpa using dstSpillApart byte low high)
  have leave := epilogue finalCtx last endPC innerSP saved saved low high
    (restoreSP.symm ▸ entryLow) (restoreSP.symm ▸ entryHigh) readSpill savedWord
  rw [callerFrameSame frame innerSP saved stackPreserved savedPreserved, restoreSP] at leave
  let exit := jump last (resume - bodyBase)
  let final := sync bodyBase (callerFrame frame sp saved) exit
  have shimMember : shimText shimBase hi lo ∈ (program hi lo bodyOffset).images shimBase := by
    rw [programImages]; simp
  have bodyMember : text bodyBase ∈ (program hi lo bodyOffset).images shimBase := by
    rw [programImages, placed]; simp
  have complete := (splice tail shimMember shimCtx.stopOutside).append
    ((splice enter bodyMember bodyCtx.stopOutside).append
      ((splice traversed bodyMember bodyCtx.stopOutside).append
        (splice leave bodyMember bodyCtx.stopOutside)))
  change LinkedTrace ((program hi lo bodyOffset).images shimBase) range policy resume
    (2 + (2 + (steps + 3))) (sync shimBase machine s) final at complete
  rw [initial] at complete
  have exitAddress : bodyBase + RegisterView.pc exit = resume := by
    change bodyBase + (resume - bodyBase) = resume
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have registerFrame : RegisterFrame machine final := by
    intro reg preserved
    have untracked : ∀ index ∈ tracked Cursor, reg_of_fin index ≠ reg :=
      fun index member same => preserved (same ▸ trackedClobbered index member)
    have npc : reg ≠ Register.PC := fun same => preserved (same.symm ▸ (by decide : Register.PC ∈ CallClobbered))
    have nnext : reg ≠ Register.nextPC := fun same =>
      preserved (same.symm ▸ (by decide : Register.nextPC ∈ CallClobbered))
    change (sync bodyBase (callerFrame frame sp saved) exit).regs.get? reg = machine.regs.get? reg
    rw [syncFrame exit reg npc nnext untracked]
    by_cases atSP : reg = Register.x2
    · subst reg
      exact (callerFrameSP frame sp saved).trans entry.sp.symm
    by_cases atSaved : reg = Register.x8
    · subst reg
      exact (callerFrameSaved frame sp saved).trans savedRead.symm
    rw [callerFrameRead frame sp saved reg atSP atSaved, sameRegs]
    exact callerFrameRead spilled innerSP saved reg atSP atSaved
  have present : IntegerRegistersPresent final := by
    have spilledPresent : IntegerRegistersPresent spilled := entry.registers.withMem _
    have innerPresent : IntegerRegistersPresent inner := (spilledPresent.write _ _).write _ _
    have framePresent : IntegerRegistersPresent frame := innerPresent.sameRegs sameRegs
    exact ((framePresent.write _ _).write _ _).sync _ _
  refine ⟨2 + (2 + (steps + 3)), final,
    ⟨by omega, complete, ?_, ?_, registerFrame⟩, ?_, present⟩
  · rw [← exitAddress]
    exact readReg_succ.mp (syncReadPC exit)
  · change (sync bodyBase (callerFrame frame sp saved) exit).regs.get? Register.nextPC = some resume
    rw [← exitAddress]
    unfold sync
    exact (readUnchanged _ (writeKey := .PC) _ (by decide)).trans (writeReg_get_same _)
  · constructor
    · have ret := (readXReg_succ (reg := 10)).mp
        (syncRead (base := bodyBase) (frame := callerFrame frame sp saved) exit (index := 10) (by decide))
      change final.regs.get? Register.x10 = some (last.value 10) at ret
      exact ret.trans (congrArg some (endDst.trans (aDst.trans startDst)))
    · intro i inside
      change frame.mem[dst.toNat + i]? = machine.mem[src.toNat + i]?
      exact (progress.copied i (Nat.zero_le i) inside).trans
        (storeWordOutside _ _ _ _ (srcApart i inside))
    · intro byte dstOutside stackOutside
      change frame.mem[byte]? = machine.mem[byte]?
      exact (progress.untouched byte (by simpa using dstOutside)).trans
        (storeWordOutside _ _ _ _ stackOutside)

end Riscfree.Helpers.Memmove
