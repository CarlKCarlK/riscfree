import Routines.BoundedVecPairInsert.Layout
import Routines.BoundedVecPairInsert.Spec

/-!
# The Pair insertion: shared execution facts and the prologue

The prologue allocates the routine's 32-byte frame, saves `ra` and `s0`–`s5`,
loads the length, and compares the index with it.
-/

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

abbrev Regions (args : BoundedVec.InsertArgs) : List CallerRegion := BoundedVec.regions 8 true args
abbrev Pol (args : BoundedVec.InsertArgs) (sp : Word) (m : Machine) : AccessPolicy :=
  Policy linkedImage sp 64 (Regions args) m
abbrev Rng (sp : Word) : StackRange := StackRange.below sp 64
abbrev Entry (args : BoundedVec.InsertArgs) (resume sp : Word) (m : Machine) : Prop :=
  MachineEntry linkedImage resume sp 64 (Regions args) m

/-- The image of the routine's first `count` instructions. -/
abbrev mainTake (count : Nat) : LinkedImage := ⟨mainImage.base, mainImage.code.take count⟩

theorem handlerReserved : ReservedText linkedImage handlerImage :=
  reservedOf _ (by decide) (by decide)

theorem reservedAll : ∀ t ∈ images, ReservedText linkedImage t := by
  rw [imagesEq]
  intro t member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact mainReserved
  · exact shimReserved
  · exact bodyReserved
  · exact panicReserved
  · exact handlerReserved

/-- The stack pointer inside the routine's frame. -/
abbrev frameSp (sp : Word) : Word := sp + (0xfe0 : BitVec 12).signExtend 32

section

variable {args : BoundedVec.InsertArgs} {resume sp : Word} {m frame : Machine}

theorem mainCtx (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (count : Nat) : Riscfree.RV32.WordContext (mainTake count) (Pol args sp m) resume frame :=
  takeContext entry mainMember count mainReserved ok.mode ok.multiply (ok.loaded _ mainMember)
    linkedWordsDecode mainUncompressed ok.pma

theorem frameSpNat (entry : Entry args resume sp m) : (frameSp sp).toNat = sp.toNat - 32 :=
  downNat (by decide) (by decide) (by have := entry.call.stackFits; omega)

theorem spInFrame (entry : Entry args resume sp m) {s : Regs} (same : s.value 2 = frameSp sp) :
    SpIn (Rng sp) s := by
  have := frameSpNat entry
  have := entry.call.stackFits
  rw [SpIn, same]; simp only [Rng, StackRange.below]; omega

theorem spAtTop {s : Regs} (same : s.value 2 = sp) : SpIn (Rng sp) s := by
  rw [SpIn, same]; simp only [Rng, StackRange.below]; omega

/-- A word of the routine's frame. -/
theorem frameWrite (entry : Entry args resume sp m) {off : Nat} (fits : off + 4 ≤ 32)
    (aligned : off % 4 = 0) : (Pol args sp m).write ((frameSp sp).toNat + off) 4 := by
  have := frameSpNat entry
  have := entry.call.stackFits
  have := entry.call.stackAligned
  exact stackWrite entry (by decide) (by omega) (by omega) (by omega)

theorem frameRead (entry : Entry args resume sp m) {off : Nat} (fits : off + 4 ≤ 32)
    (aligned : off % 4 = 0) : (Pol args sp m).read ((frameSp sp).toNat + off) 4 := by
  have := frameSpNat entry
  have := entry.call.stackFits
  have := entry.call.stackAligned
  exact stackRead entry (by decide) (by omega) (by omega) (by omega)

/-- The effective address of a frame slot. -/
theorem frameAddress (entry : Entry args resume sp m) (s : Regs) (same : s.value 2 = frameSp sp)
    (imm : BitVec 12) (off : Nat) (value : imm.signExtend 32 = BitVec.ofNat 32 off) (small : off < 32) :
    (s.get (regidx_to_fin (reg 2)) + imm.signExtend 32).toNat = (frameSp sp).toNat + off := by
  rw [fin2, Regs.get, if_neg (by decide), same]
  have := frameSpNat entry
  exact upNat value (by have := sp.isLt; omega)

/-- A field at `pointer + off`. -/
theorem fieldAddress {s : Regs} {r : Fin 32} {pointer : Word} (nonzero : r ≠ 0)
    (same : s.value r = pointer) (imm : BitVec 12) (off : Nat)
    (value : imm.signExtend 32 = BitVec.ofNat 32 off) (fits : pointer.toNat + off < 2 ^ 32) :
    (s.get r + imm.signExtend 32).toNat = pointer.toNat + off := by
  rw [Regs.get, if_neg nonzero, same]
  exact upNat value fits

/-- The frame after the prologue's seven saves. -/
def savedFrame (m : Machine) (sp : Word) (v : Fin 32 → Word) : Machine :=
  setWord (setWord (setWord (setWord (setWord (setWord (setWord m ((frameSp sp).toNat + 28) (v 1))
    ((frameSp sp).toNat + 24) (v 8)) ((frameSp sp).toNat + 20) (v 9))
    ((frameSp sp).toNat + 16) (v 18)) ((frameSp sp).toNat + 12) (v 19)) ((frameSp sp).toNat + 8) (v 20))
    ((frameSp sp).toNat + 4) (v 21)

set_option maxRecDepth 65536 in
theorem savedFrameOK (entry : Entry args resume sp m) (v : Fin 32 → Word) :
    FrameOK linkedImage m resume (savedFrame m sp v) := by
  have ok1 := (FrameOK.start entry).store entry reservedAll
    (frameWrite entry (off := 28) (by decide) (by decide)) (v 1)
  have ok2 := ok1.store entry reservedAll (frameWrite entry (off := 24) (by decide) (by decide)) (v 8)
  have ok3 := ok2.store entry reservedAll (frameWrite entry (off := 20) (by decide) (by decide)) (v 9)
  have ok4 := ok3.store entry reservedAll (frameWrite entry (off := 16) (by decide) (by decide)) (v 18)
  have ok5 := ok4.store entry reservedAll (frameWrite entry (off := 12) (by decide) (by decide)) (v 19)
  have ok6 := ok5.store entry reservedAll (frameWrite entry (off := 8) (by decide) (by decide)) (v 20)
  exact ok6.store entry reservedAll (frameWrite entry (off := 4) (by decide) (by decide)) (v 21)

/-- Outside the routine's frame, the saved frame holds the entry memory. -/
theorem savedFrameOutside (entry : Entry args resume sp m) (v : Fin 32 → Word) (byte : Nat)
    (outside : byte < sp.toNat - 32 ∨ sp.toNat ≤ byte) :
    (savedFrame m sp v).mem[byte]? = m.mem[byte]? := by
  have := frameSpNat entry
  have := entry.call.stackFits
  change (storeWord (storeWord (storeWord (storeWord (storeWord (storeWord
    (storeWord m.mem ((frameSp sp).toNat + 28) (v 1)) ((frameSp sp).toNat + 24) (v 8))
    ((frameSp sp).toNat + 20) (v 9)) ((frameSp sp).toNat + 16) (v 18))
    ((frameSp sp).toNat + 12) (v 19)) ((frameSp sp).toNat + 8) (v 20))
    ((frameSp sp).toNat + 4) (v 21))[byte]? = _
  iterate 7 rw [storeWordOutside _ _ _ _ (by omega)]

/-- The words the prologue saved. -/
theorem savedWords (v : Fin 32 → Word) :
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 28) (v 1) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 24) (v 8) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 20) (v 9) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 16) (v 18) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 12) (v 19) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 8) (v 20) ∧
    WordAt (savedFrame m sp v).mem ((frameSp sp).toNat + 4) (v 21) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wordAtStore _ _ _⟩
  · exact ((((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)
  · exact (((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)
  · exact ((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)
  · exact (((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther (by omega)
  · exact ((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)
  · exact (wordAtStore _ _ _).storeOther (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem prologue (entry : Entry args resume sp m) (v : Fin 32 → Word) (spValue : v 2 = sp)
    (headerValue : v 11 = args.header) (indexValue : v 12 = args.index)
    (lengthRead : (Pol args sp m).read (args.header.toNat + 8) 4)
    (lengthWord : WordAt (savedFrame m sp v).mem (args.header.toNat + 8) args.length)
    (headerFits : args.header.toNat + 12 ≤ 2 ^ 32) :
    ∃ s : Regs, LinkedTrace [mainTake 10] (Rng sp) (Pol args sp m) resume 10
        (sync entryBase m (⟨0, v⟩ : Regs)) (sync entryBase (savedFrame m sp v) s) ∧
      s.pc = (if args.length.toNat < args.index.toNat then 176 else 40) ∧
      s.value = setv (setv v 2 (frameSp sp)) 21 args.length := by
  have ok0 := FrameOK.start entry
  have ctx0 := mainCtx entry ok0 10
  let s0 : Regs := ⟨0, v⟩
  let s1 : Regs := s0.put 2 (v 2 + (0xfe0 : BitVec 12).signExtend 32)
  have h1 : s1.value 2 = frameSp sp := by show v 2 + _ = sp + _; rw [spValue]
  have t1 := Run.addi ctx0 (s := s0) ⟨0, by decide⟩ rfl rfl (by decide) (by decide)
    (spAtTop spValue) (spInFrame entry h1)
  have w1 := frameWrite entry (off := 28) (by decide) (by decide)
  have t2 := Run.sw ctx0 (s := s1) ⟨1, by decide⟩ rfl rfl
    (frameAddress entry s1 h1 28 28 (by decide) (by decide)) (value := v 1) rfl w1 (spInFrame entry h1)
  have ok1 := ok0.store entry reservedAll w1 (v 1)
  have ctx1 := mainCtx entry ok1 10
  let s2 : Regs := s1.go 8
  have w2 := frameWrite entry (off := 24) (by decide) (by decide)
  have t3 := Run.sw ctx1 (s := s2) ⟨2, by decide⟩ rfl rfl
    (frameAddress entry s2 h1 24 24 (by decide) (by decide)) (value := v 8) rfl w2 (spInFrame entry h1)
  have ok2 := ok1.store entry reservedAll w2 (v 8)
  have ctx2 := mainCtx entry ok2 10
  let s3 : Regs := s2.go 12
  have w3 := frameWrite entry (off := 20) (by decide) (by decide)
  have t4 := Run.sw ctx2 (s := s3) ⟨3, by decide⟩ rfl rfl
    (frameAddress entry s3 h1 20 20 (by decide) (by decide)) (value := v 9) rfl w3 (spInFrame entry h1)
  have ok3 := ok2.store entry reservedAll w3 (v 9)
  have ctx3 := mainCtx entry ok3 10
  let s4 : Regs := s3.go 16
  have w4 := frameWrite entry (off := 16) (by decide) (by decide)
  have t5 := Run.sw ctx3 (s := s4) ⟨4, by decide⟩ rfl rfl
    (frameAddress entry s4 h1 16 16 (by decide) (by decide)) (value := v 18) rfl w4 (spInFrame entry h1)
  have ok4 := ok3.store entry reservedAll w4 (v 18)
  have ctx4 := mainCtx entry ok4 10
  let s5 : Regs := s4.go 20
  have w5 := frameWrite entry (off := 12) (by decide) (by decide)
  have t6 := Run.sw ctx4 (s := s5) ⟨5, by decide⟩ rfl rfl
    (frameAddress entry s5 h1 12 12 (by decide) (by decide)) (value := v 19) rfl w5 (spInFrame entry h1)
  have ok5 := ok4.store entry reservedAll w5 (v 19)
  have ctx5 := mainCtx entry ok5 10
  let s6 : Regs := s5.go 24
  have w6 := frameWrite entry (off := 8) (by decide) (by decide)
  have t7 := Run.sw ctx5 (s := s6) ⟨6, by decide⟩ rfl rfl
    (frameAddress entry s6 h1 8 8 (by decide) (by decide)) (value := v 20) rfl w6 (spInFrame entry h1)
  have ok6 := ok5.store entry reservedAll w6 (v 20)
  have ctx6 := mainCtx entry ok6 10
  let s7 : Regs := s6.go 28
  have w7 := frameWrite entry (off := 4) (by decide) (by decide)
  have t8 := Run.sw ctx6 (s := s7) ⟨7, by decide⟩ rfl rfl
    (frameAddress entry s7 h1 4 4 (by decide) (by decide)) (value := v 21) rfl w7 (spInFrame entry h1)
  have ok7 := ok6.store entry reservedAll w7 (v 21)
  have ctx7 : Riscfree.RV32.WordContext (mainTake 10) (Pol args sp m) resume (savedFrame m sp v) :=
    mainCtx entry ok7 10
  let s8 : Regs := s7.go 32
  have h8 : s8.value 11 = args.header := headerValue
  have h9 : (s8.put 21 args.length).value 2 = frameSp sp := by
    rw [Regs.put_value, if_neg (by decide)]; exact h1
  have t9 := Run.lw ctx7 (s := s8) ⟨8, by decide⟩ rfl rfl
    (fieldAddress (r := 11) (by decide) h8 8 8 (by decide) (by omega)) lengthRead lengthWord
    (spInFrame entry h1) (spInFrame entry h9)
  let s9 : Regs := s8.put 21 args.length
  have t10 := Run.bltu ctx7 (s := s9) ⟨9, by decide⟩ rfl rfl
    (show ((36 : Word) + (140 : BitVec 13).signExtend 32).toNat % 4 = 0 by decide) (by decide)
    (by decide) (spInFrame entry h9)
  refine ⟨_, t1.append (t2.append (t3.append (t4.append (t5.append (t6.append
    (t7.append (t8.append (t9.append t10)))))))), ?_, ?_⟩
  · have length : s9.get (regidx_to_fin (reg 21)) = args.length := rfl
    have index : s9.get (regidx_to_fin (reg 12)) = args.index := indexValue
    simp only [Regs.go_pc, length, index]
    split
    · rfl
    · rfl
  · funext i
    simp only [Regs.go_value, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Regs.put_value, setv, Regs.go_value]
    split
    · rfl
    · split
      · next same => subst same; show v 2 + _ = sp + _; rw [spValue]
      · rfl

end

end Routines.BoundedVecPairInsert
