import Routines.BoundedVecU32Insert.Trap
import Routines.BoundedVec.Move

namespace Routines.BoundedVecU32Insert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

section

variable {args : BoundedVec.InsertArgs} {resume sp : Word} {m frame : Machine}

set_option maxRecDepth 65536 in
/-- The capacity comparison and the argument saves on the valid-index path. -/
theorem compareCapacity (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp)
    (header : w 10 = args.header) (length : w 19 = args.length)
    (allowed : (Pol args sp m).read (args.header.toNat + 4) 4)
    (data : WordAt frame.mem (args.header.toNat + 4) args.capacity)
    (fits : args.header.toNat + 12 ≤ 2 ^ 32) :
    ∃ s : Regs,
      LinkedTrace [mainTake 35] (Rng sp) (Pol args sp m) resume 4
        (sync entryBase frame (⟨32, w⟩ : Regs)) (sync entryBase frame s) ∧
      s.pc = (if args.length = args.capacity then 48 else 56) ∧
      s.value = setv (setv (setv w 9 args.header) 8 (w 12)) 10 args.capacity := by
  have ctx := mainCtx entry ok 35
  let s0 : Regs := ⟨32, w⟩
  let s1 := s0.put 9 (s0.get 10 + (0 : BitVec 12).signExtend 32)
  let s2 := s1.put 8 (s1.get 12 + (0 : BitVec 12).signExtend 32)
  let s3 := s2.put 10 args.capacity
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 9 _
  have p2 : SpIn (Rng sp) s2 := p1.put 8 _
  have p3 : SpIn (Rng sp) s3 := p2.put 10 _
  have t1 := Run.addi ctx (s := s0) ⟨8, by decide⟩ rfl rfl (by decide) (by decide) p0 p1
  have t2 := Run.addi ctx (s := s1) ⟨9, by decide⟩ rfl rfl (by decide) (by decide) p1 p2
  have field : s2.value 10 = args.header := header
  have t3 := Run.lw ctx (s := s2) ⟨10, by decide⟩ rfl rfl
    (fieldAddress (r := 10) (by decide) field 4 4 (by decide) (by omega)) allowed data p2 p3
  have t4 := Run.bne ctx (s := s3) ⟨11, by decide⟩ rfl rfl
    (show ((44 : Word) + (12 : BitVec 13).signExtend 32).toNat % 4 = 0 by decide)
    (by decide) (by decide) p3
  refine ⟨_, t1.append (t2.append (t3.append t4)), ?_, ?_⟩
  · have len : s3.get 19 = args.length := length
    have cap : s3.get 10 = args.capacity := rfl
    simp only [Regs.go_pc, fin19, fin10, len, cap]
    split <;> rfl
  · funext r
    simp only [Regs.go_value, s3, s2, s1, s0, Regs.put_value, setv, Regs.get]
    simp [header]

set_option maxRecDepth 65536 in
/-- On exhaustion, set the error discriminant and jump to the return-value move. -/
theorem capacityError (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (s : Regs) (pc : s.pc = 48) (spValue : s.value 2 = frameSp sp) :
    LinkedTrace [mainTake 35] (Rng sp) (Pol args sp m) resume 2
      (sync entryBase frame s) (sync entryBase frame (⟨108, setv s.value 10 1⟩ : Regs)) := by
  have ctx := mainCtx entry ok 35
  have p0 := spInFrame entry spValue
  let s1 := s.put 10 1
  have p1 : SpIn (Rng sp) s1 := p0.put 10 1
  have t1 := Run.addi ctx (s := s) ⟨12, by decide⟩ rfl pc (by decide) (by decide) p0 p1
  have t2 := Run.jal ctx (s := s1) ⟨13, by decide⟩ rfl (by simp [s1, pc])
    (by simp [s1, pc]) p1
  have endState : s1.go (s1.pc + (56 : BitVec 21).signExtend 32) =
      (⟨108, setv s.value 10 1⟩ : Regs) := by
    apply Regs.ext
    · simp [s1, pc]
    · rfl
  rw [endState] at t2
  exact t1.append t2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- Return the second result word, reload the saved registers and restore SP. -/
theorem epilogue (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w v : Fin 32 → Word) (spValue : w 2 = frameSp sp) (link : v 1 = resume)
    (ra : WordAt frame.mem ((frameSp sp).toNat + 28) (v 1))
    (s0Saved : WordAt frame.mem ((frameSp sp).toNat + 24) (v 8))
    (s1Saved : WordAt frame.mem ((frameSp sp).toNat + 20) (v 9))
    (s2Saved : WordAt frame.mem ((frameSp sp).toNat + 16) (v 18))
    (s3Saved : WordAt frame.mem ((frameSp sp).toNat + 12) (v 19)) :
    ∃ last : Regs,
      LinkedTrace [mainTake 35] (Rng sp) (Pol args sp m) resume 8
        (sync entryBase frame (⟨108, w⟩ : Regs)) (sync entryBase frame last) ∧
      entryBase + last.pc = resume ∧ last.value 2 = sp ∧
      last.value 8 = v 8 ∧ last.value 9 = v 9 ∧ last.value 18 = v 18 ∧ last.value 19 = v 19 ∧
      last.value 10 = w 10 ∧ last.value 11 = w 8 ∧
      (∀ r ∈ ([20, 21, 22, 23] : List (Fin 32)), last.value r = w r) := by
  have ctx := mainCtx entry ok 35
  let s0 : Regs := ⟨108, w⟩
  let s1 := s0.put 11 (s0.get 8 + (0 : BitVec 12).signExtend 32)
  let s2 := s1.put 1 (v 1)
  let s3 := s2.put 8 (v 8)
  let s4 := s3.put 9 (v 9)
  let s5 := s4.put 18 (v 18)
  let s6 := s5.put 19 (v 19)
  let s7 := s6.put 2 (s6.get 2 + (32 : BitVec 12).signExtend 32)
  have back : s7.value 2 = sp := by
    change w 2 + (32 : BitVec 12).signExtend 32 = sp
    rw [spValue]
    change sp + (0xffffffe0 : Word) + 32 = sp
    rw [BitVec.add_assoc, show (0xffffffe0 : Word) + 32 = 0#32 by decide, BitVec.add_zero]
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 11 _
  have p2 : SpIn (Rng sp) s2 := p1.put 1 _
  have p3 : SpIn (Rng sp) s3 := p2.put 8 _
  have p4 : SpIn (Rng sp) s4 := p3.put 9 _
  have p5 : SpIn (Rng sp) s5 := p4.put 18 _
  have p6 : SpIn (Rng sp) s6 := p5.put 19 _
  have p7 : SpIn (Rng sp) s7 := spAtTop back
  have t1 := Run.addi ctx (s := s0) ⟨27, by decide⟩ rfl rfl (by decide) (by decide) p0 p1
  have t2 := Run.lw ctx (s := s1) ⟨28, by decide⟩ rfl rfl
    (frameAddress entry s1 spValue 28 28 (by decide) (by decide))
    (frameRead entry (off := 28) (by decide) (by decide)) ra p1 p2
  have t3 := Run.lw ctx (s := s2) ⟨29, by decide⟩ rfl rfl
    (frameAddress entry s2 spValue 24 24 (by decide) (by decide))
    (frameRead entry (off := 24) (by decide) (by decide)) s0Saved p2 p3
  have t4 := Run.lw ctx (s := s3) ⟨30, by decide⟩ rfl rfl
    (frameAddress entry s3 spValue 20 20 (by decide) (by decide))
    (frameRead entry (off := 20) (by decide) (by decide)) s1Saved p3 p4
  have t5 := Run.lw ctx (s := s4) ⟨31, by decide⟩ rfl rfl
    (frameAddress entry s4 spValue 16 16 (by decide) (by decide))
    (frameRead entry (off := 16) (by decide) (by decide)) s2Saved p4 p5
  have t6 := Run.lw ctx (s := s5) ⟨32, by decide⟩ rfl rfl
    (frameAddress entry s5 spValue 12 12 (by decide) (by decide))
    (frameRead entry (off := 12) (by decide) (by decide)) s3Saved p5 p6
  have t7 := Run.addi ctx (s := s6) ⟨33, by decide⟩ rfl rfl (by decide) (by decide) p6 p7
  let target := resume - entryBase
  have dest : entryBase + target = resume := by
    change entryBase + (resume - entryBase) = resume
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have t8 := Run.ret ctx (s := s7) (target := target) ⟨34, by decide⟩ rfl rfl
    (show v 1 = entryBase + target by rw [dest, link])
    (by change (entryBase + target) &&& _ = entryBase + target; rw [dest]; exact ok.mode.returnLow)
    (by change (entryBase + target)[1] = _; rw [dest]; exact ok.mode.returnNext) p7
  refine ⟨s7.go target, t1.append (t2.append (t3.append (t4.append (t5.append (t6.append
    (t7.append t8)))))), dest, back, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change w 8 + (0 : BitVec 12).signExtend 32 = w 8
    simp
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

/-- The two writes after returning from memmove. -/
def insertedFrame (frame : Machine) (slot header : Nat) (value length : Word) : Machine :=
  setWord (setWord frame slot value) (header + 8) (length + 1)

set_option maxRecDepth 65536 in
theorem writeInsertion (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) (header : w 9 = args.header)
    (headerFits : args.header.toNat + 12 ≤ 2 ^ 32)
    (slotWrite : (Pol args sp m).write (w 18).toNat 4)
    (lengthWrite : (Pol args sp m).write (args.header.toNat + 8) 4) :
    LinkedTrace [mainTake 35] (Rng sp) (Pol args sp m) resume 4
      (sync entryBase frame (⟨92, w⟩ : Regs))
      (sync entryBase (insertedFrame frame (w 18).toNat args.header.toNat (w 8) (w 19))
        (⟨108, setv (setv w 10 0) 19 (w 19 + 1)⟩ : Regs)) := by
  let s0 : Regs := ⟨92, w⟩
  let s1 := s0.put 10 0
  let s2 := s1.put 19 (w 19 + 1)
  let s3 := s2.go 104
  have ctx := mainCtx entry ok 35
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 10 _
  have p2 : SpIn (Rng sp) s2 := p1.put 19 _
  have t1 := Run.addi ctx (s := s0) ⟨23, by decide⟩ rfl rfl (by decide) (by decide) p0 p1
  have t2 := Run.addi ctx (s := s1) ⟨24, by decide⟩ rfl rfl (by decide) (by decide) p1 p2
  have t3 := Run.sw ctx (s := s2) ⟨25, by decide⟩ rfl rfl
    (show (w 18 + 0#32).toNat = (w 18).toNat by rw [BitVec.add_zero])
    (value := w 8) rfl slotWrite p2
  have afterSlot := mainCtx entry (ok.store entry reservedAll slotWrite (w 8)) 35
  have t4 := Run.sw afterSlot (s := s3) ⟨26, by decide⟩ rfl rfl
    (fieldAddress (r := 9) (by decide) (show s3.value 9 = args.header from header)
      8 8 (by decide) (by omega))
    (value := w 19 + 1) rfl lengthWrite (p2.go _)
  exact t1.append (t2.append (t3.append t4))

end

end Routines.BoundedVecU32Insert
