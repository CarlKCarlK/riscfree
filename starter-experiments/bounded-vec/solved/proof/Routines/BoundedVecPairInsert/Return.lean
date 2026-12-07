import Routines.BoundedVecPairInsert.Move

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

variable {args : BoundedVec.InsertArgs} {resume sp : Word} {m frame : Machine}

set_option maxRecDepth 65536 in
theorem compareCapacity (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp)
    (header : w 11 = args.header) (length : w 21 = args.length)
    (allowed : (Pol args sp m).read (args.header.toNat + 4) 4)
    (data : WordAt frame.mem (args.header.toNat + 4) args.capacity)
    (fits : args.header.toNat + 12 ≤ 2 ^ 32) :
    ∃ s : Regs,
      LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 6
        (sync entryBase frame (⟨40, w⟩ : Regs)) (sync entryBase frame s) ∧
      s.pc = (if args.length = args.capacity then 64 else 80) ∧
      s.value = setv (setv (setv (setv (setv w 9 (w 14)) 18 (w 13)) 19 args.header)
        8 (w 10)) 10 args.capacity := by
  have ctx := mainCtx entry ok 44
  let s0 : Regs := ⟨40, w⟩
  let s1 := s0.put 9 (s0.get 14 + (0 : BitVec 12).signExtend 32)
  let s2 := s1.put 18 (s1.get 13 + (0 : BitVec 12).signExtend 32)
  let s3 := s2.put 19 (s2.get 11 + (0 : BitVec 12).signExtend 32)
  let s4 := s3.put 8 (s3.get 10 + (0 : BitVec 12).signExtend 32)
  let s5 := s4.put 10 args.capacity
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 9 _
  have p2 : SpIn (Rng sp) s2 := p1.put 18 _
  have p3 : SpIn (Rng sp) s3 := p2.put 19 _
  have p4 : SpIn (Rng sp) s4 := p3.put 8 _
  have p5 : SpIn (Rng sp) s5 := p4.put 10 _
  have t1 := Run.addi ctx (s := s0) ⟨10, by decide⟩ rfl rfl (by decide) (by decide) p0 p1
  have t2 := Run.addi ctx (s := s1) ⟨11, by decide⟩ rfl rfl (by decide) (by decide) p1 p2
  have t3 := Run.addi ctx (s := s2) ⟨12, by decide⟩ rfl rfl (by decide) (by decide) p2 p3
  have t4 := Run.addi ctx (s := s3) ⟨13, by decide⟩ rfl rfl (by decide) (by decide) p3 p4
  have field : s4.value 11 = args.header := header
  have t5 := Run.lw ctx (s := s4) ⟨14, by decide⟩ rfl rfl
    (fieldAddress (r := 11) (by decide) field 4 4 (by decide) (by omega)) allowed data p4 p5
  have t6 := Run.bne ctx (s := s5) ⟨15, by decide⟩ rfl rfl
    (show ((60 : Word) + (20 : BitVec 13).signExtend 32).toNat % 4 = 0 by decide)
    (by decide) (by decide) p5
  refine ⟨_, t1.append (t2.append (t3.append (t4.append (t5.append t6)))), ?_, ?_⟩
  · have len : s5.get 21 = args.length := length
    have cap : s5.get 10 = args.capacity := rfl
    simp only [Regs.go_pc, fin21, fin10, len, cap]
    split <;> rfl
  · funext r
    simp [s5, s4, s3, s2, s1, s0, setv, Regs.get, header]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- Reload the saved registers and restore SP. -/
theorem epilogue (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w v : Fin 32 → Word) (spValue : w 2 = frameSp sp) (link : v 1 = resume)
    (ra : WordAt frame.mem ((frameSp sp).toNat + 28) (v 1))
    (s0Saved : WordAt frame.mem ((frameSp sp).toNat + 24) (v 8))
    (s1Saved : WordAt frame.mem ((frameSp sp).toNat + 20) (v 9))
    (s2Saved : WordAt frame.mem ((frameSp sp).toNat + 16) (v 18))
    (s3Saved : WordAt frame.mem ((frameSp sp).toNat + 12) (v 19))
    (s4Saved : WordAt frame.mem ((frameSp sp).toNat + 8) (v 20))
    (s5Saved : WordAt frame.mem ((frameSp sp).toNat + 4) (v 21)) :
    ∃ last : Regs,
      LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame (⟨140, w⟩ : Regs)) (sync entryBase frame last) ∧
      entryBase + last.pc = resume ∧ last.value 2 = sp ∧
      last.value 8 = v 8 ∧ last.value 9 = v 9 ∧ last.value 18 = v 18 ∧ last.value 19 = v 19 ∧
      last.value 20 = v 20 ∧ last.value 21 = v 21 ∧
      (∀ r ∈ ([22, 23] : List (Fin 32)), last.value r = w r) := by
  have ctx := mainCtx entry ok 44
  let s0 : Regs := ⟨140, w⟩
  let s2 := s0.put 1 (v 1)
  let s3 := s2.put 8 (v 8)
  let s4 := s3.put 9 (v 9)
  let s5 := s4.put 18 (v 18)
  let s6 := s5.put 19 (v 19)
  let s7 := s6.put 20 (v 20)
  let s8 := s7.put 21 (v 21)
  let s9 := s8.put 2 (s8.get 2 + (32 : BitVec 12).signExtend 32)
  have back : s9.value 2 = sp := by
    change w 2 + (32 : BitVec 12).signExtend 32 = sp
    rw [spValue]
    change sp + (0xffffffe0 : Word) + 32 = sp
    rw [BitVec.add_assoc, show (0xffffffe0 : Word) + 32 = 0#32 by decide, BitVec.add_zero]
  have p0 := spInFrame entry (s := s0) spValue
  have p2 : SpIn (Rng sp) s2 := p0.put 1 _
  have p3 : SpIn (Rng sp) s3 := p2.put 8 _
  have p4 : SpIn (Rng sp) s4 := p3.put 9 _
  have p5 : SpIn (Rng sp) s5 := p4.put 18 _
  have p6 : SpIn (Rng sp) s6 := p5.put 19 _
  have p7 : SpIn (Rng sp) s7 := p6.put 20 _
  have p8 : SpIn (Rng sp) s8 := p7.put 21 _
  have p9 : SpIn (Rng sp) s9 := spAtTop back
  have t2 := Run.lw ctx (s := s0) ⟨35, by decide⟩ rfl rfl
    (frameAddress entry s0 spValue 28 28 (by decide) (by decide))
    (frameRead entry (off := 28) (by decide) (by decide)) ra p0 p2
  have t3 := Run.lw ctx (s := s2) ⟨36, by decide⟩ rfl rfl
    (frameAddress entry s2 spValue 24 24 (by decide) (by decide))
    (frameRead entry (off := 24) (by decide) (by decide)) s0Saved p2 p3
  have t4 := Run.lw ctx (s := s3) ⟨37, by decide⟩ rfl rfl
    (frameAddress entry s3 spValue 20 20 (by decide) (by decide))
    (frameRead entry (off := 20) (by decide) (by decide)) s1Saved p3 p4
  have t5 := Run.lw ctx (s := s4) ⟨38, by decide⟩ rfl rfl
    (frameAddress entry s4 spValue 16 16 (by decide) (by decide))
    (frameRead entry (off := 16) (by decide) (by decide)) s2Saved p4 p5
  have t6 := Run.lw ctx (s := s5) ⟨39, by decide⟩ rfl rfl
    (frameAddress entry s5 spValue 12 12 (by decide) (by decide))
    (frameRead entry (off := 12) (by decide) (by decide)) s3Saved p5 p6
  have t7 := Run.lw ctx (s := s6) ⟨40, by decide⟩ rfl rfl
    (frameAddress entry s6 spValue 8 8 (by decide) (by decide))
    (frameRead entry (off := 8) (by decide) (by decide)) s4Saved p6 p7
  have t8 := Run.lw ctx (s := s7) ⟨41, by decide⟩ rfl rfl
    (frameAddress entry s7 spValue 4 4 (by decide) (by decide))
    (frameRead entry (off := 4) (by decide) (by decide)) s5Saved p7 p8
  have t9 := Run.addi ctx (s := s8) ⟨42, by decide⟩ rfl rfl (by decide) (by decide) p8 p9
  let target := resume - entryBase
  have dest : entryBase + target = resume := by
    change entryBase + (resume - entryBase) = resume
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have t10 := Run.ret ctx (s := s9) (target := target) ⟨43, by decide⟩ rfl rfl
    (show v 1 = entryBase + target by rw [dest, link])
    (by change (entryBase + target) &&& _ = entryBase + target; rw [dest]; exact ok.mode.returnLow)
    (by change (entryBase + target)[1] = _; rw [dest]; exact ok.mode.returnNext) p9
  refine ⟨s9.go target, t2.append (t3.append (t4.append (t5.append (t6.append (t7.append
    (t8.append (t9.append t10))))))), dest, back, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

set_option maxRecDepth 65536 in
/-- A full vector returns its rejected Pair through the indirect result slot. -/
theorem capacityError (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp)
    (result : w 8 = args.resultPointer) (fits : args.resultPointer.toNat + 12 ≤ 2 ^ 32)
    (lo : (Pol args sp m).write (args.resultPointer.toNat + 4) 4)
    (hi : (Pol args sp m).write (args.resultPointer.toNat + 8) 4) :
    LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 4
      (sync entryBase frame (⟨64, w⟩ : Regs))
      (sync entryBase (setWord (setWord frame (args.resultPointer.toNat + 4) (w 18))
        (args.resultPointer.toNat + 8) (w 9)) (⟨136, setv w 10 1⟩ : Regs)) := by
  let s0 : Regs := ⟨64, w⟩
  let s1 := s0.go 68
  let s2 := s1.go 72
  let s3 := s2.put 10 1
  have ctx := mainCtx entry ok 44
  have p := spInFrame entry (s := s0) spValue
  have t1 := Run.sw ctx (s := s0) ⟨16, by decide⟩ rfl rfl
    (fieldAddress (r := 8) (by decide) (show s0.value 8 = args.resultPointer from result)
      4 4 (by decide) (by omega)) (value := w 18) rfl lo p
  have ok1 := ok.store entry reservedAll lo (w 18)
  have ctx1 := mainCtx entry ok1 44
  have t2 := Run.sw ctx1 (s := s1) ⟨17, by decide⟩ rfl rfl
    (fieldAddress (r := 8) (by decide) (show s1.value 8 = args.resultPointer from result)
      8 8 (by decide) (by omega)) (value := w 9) rfl hi (p.go _)
  have ok2 := ok1.store entry reservedAll hi (w 9)
  have ctx2 := mainCtx entry ok2 44
  have p2 : SpIn (Rng sp) s2 := p.go _
  have p3 : SpIn (Rng sp) s3 := p2.put 10 1
  have t3 := Run.addi ctx2 (s := s2) ⟨18, by decide⟩ rfl rfl (by decide) (by decide) p2 p3
  have t4 := Run.jal ctx2 (s := s3) ⟨19, by decide⟩ rfl rfl
    (show ((76 : Word) + (60 : BitVec 21).signExtend 32).toNat % 4 = 0 by decide) p3
  exact t1.append (t2.append (t3.append t4))

set_option maxRecDepth 65536 in
/-- Set the indirect result discriminant, on either returning path. -/
theorem writeResult (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) (result : w 8 = args.resultPointer)
    (allowed : (Pol args sp m).write args.resultPointer.toNat 4) :
    LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 1
      (sync entryBase frame (⟨136, w⟩ : Regs))
      (sync entryBase (setWord frame args.resultPointer.toNat (w 10)) (⟨140, w⟩ : Regs)) := by
  let s0 : Regs := ⟨136, w⟩
  have ctx := mainCtx entry ok 44
  exact Run.sw ctx (s := s0) ⟨34, by decide⟩ rfl rfl
    (show (w 8 + 0#32).toNat = args.resultPointer.toNat by rw [BitVec.add_zero, result])
    (value := w 10) rfl allowed (spInFrame entry spValue)

/-- The two element words and the length written after memmove. -/
def insertedFrame (frame : Machine) (slot header : Nat) (lo hi length : Word) : Machine :=
  setWord (setWord (setWord frame slot lo) (slot + 4) hi) (header + 8) (length + 1)

set_option maxRecDepth 65536 in
theorem writeInsertion (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) (header : w 19 = args.header)
    (headerFits : args.header.toNat + 12 ≤ 2 ^ 32) (slotFits : (w 20).toNat + 4 < 2 ^ 32)
    (slotLo : (Pol args sp m).write (w 20).toNat 4)
    (slotHi : (Pol args sp m).write ((w 20).toNat + 4) 4)
    (lengthWrite : (Pol args sp m).write (args.header.toNat + 8) 4) :
    LinkedTrace [mainTake 44] (Rng sp) (Pol args sp m) resume 5
      (sync entryBase frame (⟨116, w⟩ : Regs))
      (sync entryBase (insertedFrame frame (w 20).toNat args.header.toNat (w 18) (w 9) (w 21))
        (⟨136, setv (setv w 10 0) 21 (w 21 + 1)⟩ : Regs)) := by
  let s0 : Regs := ⟨116, w⟩
  let s1 := s0.put 10 0
  let s2 := s1.put 21 (w 21 + 1)
  let s3 := s2.go 128
  let s4 := s3.go 132
  have ctx := mainCtx entry ok 44
  have p0 := spInFrame entry (s := s0) spValue
  have p1 : SpIn (Rng sp) s1 := p0.put 10 _
  have p2 : SpIn (Rng sp) s2 := p1.put 21 _
  have t1 := Run.addi ctx (s := s0) ⟨29, by decide⟩ rfl rfl (by decide) (by decide) p0 p1
  have t2 := Run.addi ctx (s := s1) ⟨30, by decide⟩ rfl rfl (by decide) (by decide) p1 p2
  have t3 := Run.sw ctx (s := s2) ⟨31, by decide⟩ rfl rfl
    (show (w 20 + 0#32).toNat = (w 20).toNat by rw [BitVec.add_zero])
    (value := w 18) rfl slotLo p2
  have ok1 := ok.store entry reservedAll slotLo (w 18)
  have ctx1 := mainCtx entry ok1 44
  have t4 := Run.sw ctx1 (s := s3) ⟨32, by decide⟩ rfl rfl
    (fieldAddress (r := 20) (by decide) (show s3.value 20 = w 20 from rfl)
      4 4 (by decide) slotFits) (value := w 9) rfl slotHi (p2.go _)
  have ok2 := ok1.store entry reservedAll slotHi (w 9)
  have ctx2 := mainCtx entry ok2 44
  have t5 := Run.sw ctx2 (s := s4) ⟨33, by decide⟩ rfl rfl
    (fieldAddress (r := 19) (by decide) (show s4.value 19 = args.header from header)
      8 8 (by decide) (by omega))
    (value := w 21 + 1) rfl lengthWrite (p2.go _)
  exact t1.append (t2.append (t3.append (t4.append t5)))

end Routines.BoundedVecPairInsert
