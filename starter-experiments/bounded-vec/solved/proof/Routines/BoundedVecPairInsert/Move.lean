import Routines.BoundedVec.CopyGeometry
import Routines.BoundedVecPairInsert.Trap
import Routines.BoundedVec.Move

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

private theorem getValue (s : Regs) (r : Fin 32) (nonzero : r ≠ 0 := by decide) :
    s.get r = s.value r := if_neg nonzero

variable {args : BoundedVec.InsertArgs} {resume sp : Word} {m frame : Machine}


private def moveOffset (w : Fin 32 → Word) (args : BoundedVec.InsertArgs) :
    Fin 32 → Word :=
  setv (setv (setv w 10 (w 12 <<< (3 : Nat))) 20
    (args.data + (w 12 <<< (3 : Nat)))) 12 (w 21 - w 12)

set_option maxRecDepth 65536 in
private theorem moveFirst (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) (header : w 19 = args.header)
    (allowed : (Pol args sp m).read args.header.toNat 4)
    (data : WordAt frame.mem args.header.toNat args.data) :
    LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 4
      (sync entryBase frame (⟨80, w⟩ : Regs))
      (sync entryBase frame (⟨96, moveOffset w args⟩ : Regs)) := by
  have ctx := mainCtx entry ok 44
  let s0 : Regs := ⟨80, w⟩
  let s1 := s0.put 20 args.data
  let s2 := s1.put 10 (s1.get 12 <<< ((3 : BitVec 6) % 32))
  let s3 := s2.put 20 (s2.get 20 + s2.get 10)
  let s4 := s3.put 12 (s3.get 21 - s3.get 12)
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 20 _
  have p2 : SpIn (Rng sp) s2 := p1.put 10 _
  have p3 : SpIn (Rng sp) s3 := p2.put 20 _
  have p4 : SpIn (Rng sp) s4 := p3.put 12 _
  have t1 := Run.lw ctx (s := s0) ⟨20, by decide⟩ rfl rfl
    (by rw [fin19, getValue s0 19, show s0.value 19 = args.header from header]; simp) allowed data p0 p1
  have t2 := Run.slli ctx (s := s1) ⟨21, by decide⟩ rfl rfl (by decide) (by decide) p1 p2
  have t3 := Run.add ctx (s := s2) ⟨22, by decide⟩ rfl rfl (by decide) (by decide) (by decide) p2 p3
  have t4 := Run.sub ctx (s := s3) ⟨23, by decide⟩ rfl rfl (by decide) (by decide) (by decide) p3 p4
  have same : s4 = ⟨96, moveOffset w args⟩ := by
    apply Regs.ext
    · rfl
    · funext r
      by_cases isSlot : r = 20 <;> simp [moveOffset, setv, Regs.get, s4, s3, s2, s1, s0, isSlot]
  exact (congrArg (LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 4
    (sync entryBase frame s0)) (congrArg (sync entryBase frame) same)).mp
    (t1.append (t2.append (t3.append t4)))


set_option maxRecDepth 65536 in
private theorem moveSecond (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) :
    ∃ s : Regs, LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 5
      (sync entryBase frame (⟨96, w⟩ : Regs)) (sync shimBase frame s) ∧
      s.pc = 0 ∧ s.value = setv (setv (setv (setv w 10 (w 20 + 8))
        12 (w 12 <<< (3 : Nat))) 11 (w 20)) 1 (entryBase + 116) := by
  have ctx := mainCtx entry ok 44
  let s4 : Regs := ⟨96, w⟩
  let s5 := s4.put 10 (s4.get 20 + (8 : BitVec 12).signExtend 32)
  let s6 := s5.put 12 (s5.get 12 <<< ((3 : BitVec 6) % 32))
  let s7 := s6.put 11 (s6.get 20 + (0 : BitVec 12).signExtend 32)
  let s8 := s7.put 1 (entryBase + 108)
  have p4 := spInFrame entry (s := s4) spValue
  have p5 : SpIn (Rng sp) s5 := p4.put 10 _
  have p6 : SpIn (Rng sp) s6 := p5.put 12 _
  have p7 : SpIn (Rng sp) s7 := p6.put 11 _
  have p8 : SpIn (Rng sp) s8 := p7.put 1 _
  have t5 := Run.addi ctx (s := s4) ⟨24, by decide⟩ rfl rfl (by decide) (by decide) p4 p5
  have t6 := Run.slli ctx (s := s5) ⟨25, by decide⟩ rfl rfl (by decide) (by decide) p5 p6
  have t7 := Run.addi ctx (s := s6) ⟨26, by decide⟩ rfl rfl (by decide) (by decide) p6 p7
  have t8 := Run.auipc ctx (s := s7) ⟨27, by decide⟩ rfl rfl (by decide) p7 p8
  let target := shimBase - entryBase
  have ra8 : s8.value 1 = entryBase + 108 := by rw [Regs.put_value, if_pos rfl]
  have t9 := Run.call ctx (s := s8) (target := target) ⟨28, by decide⟩ rfl rfl
    (by rw [ra8]; decide) (by rw [ra8]; decide) p8
  let endState := (s8.put 1 (entryBase + 116)).go target
  let childState : Regs := ⟨0, endState.value⟩
  have rebase : sync (mainTake 44).base frame endState = sync shimBase frame childState :=
    syncRebase frame (fun _ _ => rfl)
      (show entryBase + target = shimBase + 0 by decide)
  change Run.T (mainTake 44) (Rng sp) (Pol args sp m) resume (sync entryBase frame s8)
    (sync (mainTake 44).base frame endState) at t9
  have t9' := (congrArg (Run.T (mainTake 44) (Rng sp) (Pol args sp m) resume
    (sync entryBase frame s8)) rebase).mp t9
  refine ⟨childState, t5.append (t6.append (t7.append (t8.append t9'))), rfl, ?_⟩
  funext r
  by_cases linkReg : r = 1 <;> simp [childState, endState, s8, s7, s6, s5, s4, setv, Regs.get, linkReg]

set_option maxRecDepth 65536 in
/-- Execute the room-available path up to the memmove shim. -/
theorem prepareMove (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp)
    (header : w 19 = args.header) (index : w 12 = args.index) (len : w 21 = args.length)
    (allowed : (Pol args sp m).read args.header.toNat 4)
    (data : WordAt frame.mem args.header.toNat args.data) :
    ∃ s : Regs, LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame (⟨80, w⟩ : Regs)) (sync shimBase frame s) ∧
      s.pc = 0 ∧ s.value 1 = entryBase + 116 ∧ s.value 2 = frameSp sp ∧
      s.value 8 = w 8 ∧ s.value 9 = w 9 ∧ s.value 18 = w 18 ∧
      s.value 19 = args.header ∧ s.value 21 = args.length ∧
      s.value 11 = args.data + (args.index <<< 3) ∧
      s.value 20 = s.value 11 ∧ s.value 10 = s.value 11 + 8 ∧
      s.value 12 = (args.length - args.index) <<< 3 ∧
      (∀ r ∈ ([22, 23] : List (Fin 32)), s.value r = w r) := by
  have first := moveFirst entry ok w spValue header allowed data
  have shiftedSP : (moveOffset w args) 2 = frameSp sp := spValue
  obtain ⟨s, second, pc, values⟩ := moveSecond entry ok (moveOffset w args) shiftedSP
  refine ⟨s, first.append second, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rw [values] <;> rfl
    | simp [values, moveOffset, setv, spValue, header, index, len]

set_option maxRecDepth 65536 in
theorem memmoveImages : (Memmove.program shimOffset (-0x56c)).images shimBase =
    [Memmove.shimText shimBase shimOffset, Memmove.text bodyBase] := rfl

theorem memmoveMembers : ∀ t ∈ (Memmove.program shimOffset (-0x56c)).images shimBase, t ∈ images := by
  rw [memmoveImages]
  intro t member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact shimMember
  · exact bodyMember

set_option maxRecDepth 65536 in
theorem memmoveDisjoint : (Memmove.program shimOffset (-0x56c)).Disjoint shimBase := by
  unfold Program.Disjoint
  rw [memmoveImages]
  refine .cons (fun t member => ?_) (.cons (fun _ impossible => nomatch impossible) .nil)
  rw [List.mem_singleton.mp member]
  right
  change bodyBase.toNat + 4 * Memmove.body.length ≤ shimBase.toNat
  rw [bodyLength]
  decide

set_option maxRecDepth 65536 in
theorem memmoveResumeOutside :
    ¬ (Memmove.program shimOffset (-0x56c)).text shimBase (entryBase + 116).toNat := by
  rintro ⟨t, member, inside⟩
  rw [memmoveImages] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · change shimBase.toNat ≤ (entryBase + 116).toNat ∧
      (entryBase + 116).toNat < shimBase.toNat + 8 at inside
    exact (by decide : ¬ (shimBase.toNat ≤ (entryBase + 116).toNat ∧
      (entryBase + 116).toNat < shimBase.toNat + 8)) inside
  · change bodyBase.toNat ≤ (entryBase + 116).toNat ∧
      (entryBase + 116).toNat < bodyBase.toNat + 4 * Memmove.body.length at inside
    rw [bodyLength] at inside
    exact (by decide : ¬ (bodyBase.toNat ≤ (entryBase + 116).toNat ∧
      (entryBase + 116).toNat < bodyBase.toNat + 4 * 246)) inside

theorem memmoveStack (entry : Entry args resume sp m) :
    (StackRange.below (frameSp sp) 32).subrange (Rng sp) := by
  have nat := frameSpNat entry
  change sp.toNat - 64 ≤ (frameSp sp).toNat - 32 ∧ (frameSp sp).toNat ≤ sp.toNat
  omega

theorem childEntry (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (present : IntegerRegistersPresent frame)
    (s : Regs) (pc : s.pc = 0) (link : s.value 1 = entryBase + 116) (stack : s.value 2 = frameSp sp) :
    CallEntry (Memmove.program shimOffset (-0x56c)) shimBase (s.value 1) (s.value 2) 32
      (sync shimBase frame s) :=
  childCallEntry entry ok present s pc (stack.symm ▸ memmoveStack entry)
    (stack.symm ▸ frameSpAligned entry)
    (by rw [stack, frameSpNat entry]; have := entry.call.stackFits; omega)
    (by rw [link]; decide) (by
      change (s.value 1).getLsbD 1 = false
      rw [link]
      decide)
    memmoveMembers memmoveDisjoint (link.symm ▸ memmoveResumeOutside)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
/-- The insertion's child call uses the actual checked shim and body, then
resumes at the instruction after the link-writing jump. -/
theorem shiftTail {xs : List BorrowedRawVec.Pair}
    (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (present : IntegerRegistersPresent frame)
    (s : Regs) (pc : s.pc = 0) (link : s.value 1 = entryBase + 116) (stack : s.value 2 = frameSp sp)
    (src : s.value 11 = args.data + (args.index <<< (3 : Nat)))
    (dst : s.value 10 = s.value 11 + 8)
    (count : s.value 12 = (args.length - args.index) <<< (3 : Nat))
    (rep : BoundedVec.representation 8 pairs.holds frame.mem args.toStorage xs)
    (len : args.length.toNat = xs.length)
    (valid : ¬ BoundedVec.invalid args) (room : args.length.toNat < args.capacity.toNat)
    (access : ∀ region ∈ Regions args, BoundedVec.accessible m region) :
    ∃ steps final,
      LinkedTrace [Memmove.shimText shimBase shimOffset, Memmove.text bodyBase]
        (Rng sp) (Pol args sp m) resume steps (sync shimBase frame s) final ∧
      Memmove.CopyResult (sync shimBase frame s) final (s.value 2) (s.value 10) (s.value 11) (s.value 12) ∧
      RegisterFrame (sync shimBase frame s) final ∧
      FrameOK linkedImage m resume (resumeFrame final resume) ∧
      sync entryBase (resumeFrame final resume) (capture final 116) = final ∧
      ∀ r ∈ regsTracked, reg_of_fin r ∉ CallClobbered → (capture final 116).value r = s.value r := by
  have validNat : args.index.toNat ≤ args.length.toNat := Nat.le_of_not_gt valid
  have hasRoom : BoundedVec.full args = false := by
    have unequal : args.length ≠ args.capacity := fun eq => by
      have := congrArg BitVec.toNat eq
      omega
    simp [BoundedVec.full, unequal]
  obtain ⟨srcNat, dstNat, countNat⟩ := copyRegisterAddresses (shift := 3)
    (by decide) validNat room rep.2
  change (args.data + (args.index <<< (3 : Nat))).toNat = source 8 args at srcNat
  change (args.data + (args.index <<< (3 : Nat)) + 8).toNat = destination 8 args at dstNat
  change ((args.length - args.index) <<< (3 : Nat)).toNat = copyLength 8 args at countNat
  have readSrc : (s.value 11).toNat = source 8 args := (congrArg BitVec.toNat src).trans srcNat
  have readDst : (s.value 10).toNat = destination 8 args := by rw [dst, src]; exact dstNat
  have readCount : (s.value 12).toNat = copyLength 8 args := (congrArg BitVec.toNat count).trans countNat
  have shape : BoundedVec.representation 8 pairs.holds (sync shimBase frame s).mem args.toStorage xs := by
    rw [syncMem]; exact rep
  have copy : Memmove.AlignedCopy bodyBase (Pol args sp m) (sync shimBase frame s)
      (s.value 11).toNat (s.value 10).toNat (s.value 12).toNat := by
    rw [readSrc, readDst, readCount]
    exact tailCopy pairs entry bodyMember bodyReserved rfl shape len valid hasRoom access
      ((snapshotPma s shimBase frame).trans ok.pma)
  have child := childEntry entry ok present s pc link stack
  have top := frameSpNat entry
  have fits := entry.call.stackFits
  have aligned := entry.call.stackAligned
  have spill : Memmove.spill (s.value 2) = sp.toNat - 36 := by
    rw [stack, spillAddress _ (by omega), top]
    omega
  have spillRead : (Pol args sp m).read (Memmove.spill (s.value 2)) 4 := by
    rw [spill]
    exact stackRead entry (by decide) (by omega) (by omega) (by omega)
  have spillWrite : (Pol args sp m).write (Memmove.spill (s.value 2)) 4 := by
    rw [spill]
    exact stackWrite entry (by decide) (by omega) (by omega) (by omega)
  obtain ⟨ordered, endCap, _⟩ := copyBounds (stride := 8) (by decide) validNat room rep.2
  have sourceApart : ∀ i < (s.value 12).toNat, (s.value 11).toNat + i < Memmove.spill (s.value 2) ∨
      Memmove.spill (s.value 2) + 4 ≤ (s.value 11).toNat + i := by
    rw [readSrc, readCount, spill]
    intro i within
    have low : args.data.toNat ≤ source 8 args + i := by unfold source; omega
    have high : source 8 args + i < args.data.toNat + 8 * args.capacity.toNat := by omega
    have off := backingOffStack entry low high
    omega
  have destApart : ∀ byte, Memmove.spill (s.value 2) ≤ byte → byte < Memmove.spill (s.value 2) + 4 →
      byte < (s.value 10).toNat ∨ (s.value 10).toNat + (s.value 12).toNat ≤ byte := by
    rw [readDst, readCount, spill]
    intro byte low high
    by_contra! inside
    have first : args.data.toNat ≤ byte := by have := inside.1; unfold destination at this; omega
    have off := backingOffStack entry first (by omega : byte < args.data.toNat + 8 * args.capacity.toNat)
    omega
  have shimLink : Memmove.ShimLink shimBase bodyBase shimOffset := ⟨by decide, by decide, by decide⟩
  obtain ⟨steps, final, called, copied, frameOK, synced, same⟩ :=
    callMemmove entry ok reservedAll s link child shimLink (by decide) shimMember bodyMember
      memmoveShimDecodes shimUncompressed bodyUncompressed copy spillRead spillWrite sourceApart destApart
  have widened := called.trace.weaken (other := [Memmove.shimText shimBase shimOffset, Memmove.text bodyBase])
    (fun t member => memmoveImages ▸ member) (stack.symm ▸ memmoveStack entry) (AccessPolicy.refines_refl _)
    (fun t member index => entry.call.beforeResume (memmoveMembers t member) index)
  exact ⟨steps, final, widened, copied, called.registers, frameOK, synced, same⟩

end Routines.BoundedVecPairInsert
