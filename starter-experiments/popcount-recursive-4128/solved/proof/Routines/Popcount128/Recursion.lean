import Routines.Popcount128.Frame

namespace Routines.Popcount128.Proof

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

variable {stack : StackRange} {input resume : BitVec 32}

/-- Every activation with room for `n + 1` frames and an input below `2 ^ n`
returns its population count. -/
def CallSpec (stack : StackRange) (input resume : BitVec 32) (n : Nat) : Prop :=
  ∀ (frame : Machine) (value : Fin 32 → BitVec 32) (words : Fin 4 → BitVec 32),
    Entry stack input resume frame value words (n + 1) → (bitsOf words).toNat < 2 ^ n →
    Reach stack input resume frame
      (Returns frame value (BitVec.ofNat 32 (bitsOf words).cpop.toNat) (n + 1))
      (sync text.base frame (⟨0, value⟩ : Snapshot))

/-- The frame after the prologue stores the shifted words for the recursive call. -/
abbrev passed (frame : Machine) (value : Fin 32 → BitVec 32) (words : Fin 4 → BitVec 32) : Machine :=
  setWord (setWord (setWord (setWord (saved frame value)
    ((value 2).toNat - 32 + 0) (shiftedWords words 0))
    ((value 2).toNat - 32 + 4) (shiftedWords words 1))
    ((value 2).toNat - 32 + 8) (shiftedWords words 2))
    ((value 2).toNat - 32 + 12) (shiftedWords words 3)

set_option maxHeartbeats 16000000 in
/-- Instructions 11 through 39 for a nonzero input: shift the input right by
one, count the rest recursively and add the low bit. -/
theorem recursiveTail {n : Nat} (ih : CallSpec stack input resume n)
    {frame : Machine} {value : Fin 32 → BitVec 32} {words : Fin 4 → BitVec 32}
    (entry : Entry stack input resume frame value words (n + 2))
    (bound : (bitsOf words).toNat < 2 ^ (n + 1)) (registers : Fin 32 → BitVec 32)
    (tested : Tested value words registers) :
    Reach stack input resume frame
      (Returns frame value (BitVec.ofNat 32 (bitsOf words).cpop.toNat) (n + 2))
      (sync text.base (saved frame value) (⟨44, registers⟩ : Snapshot)) := by
  have fits := entry.fits
  have low1 := entry.low1
  have high1 := entry.high1
  have room := entry.room
  have top := entry.top
  have context2 := entry.savedContext
  -- 11..20: shift the 128-bit input right by one bit
  apply Reach.step
  · symbolic_pure context2 at 11
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 12
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 13
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 14
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 15
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 16
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 17
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 18
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 19
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.step
  · symbolic_pure context2 at 20
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  apply Reach.rename 84 rfl
  intro shifted sameShifted
  have shifted2 : shifted 2 = lowered value := (sameShifted 2).trans tested.sp
  have shifted0 : shifted 11 = shiftedWords words 0 := by
    rw [sameShifted 11, shiftedWords, ← tested.first, ← tested.second]; rfl
  have shifted1 : shifted 12 = shiftedWords words 1 := by
    rw [sameShifted 12, shiftedWords, ← tested.second, ← tested.third]; rfl
  have shifted2' : shifted 13 = shiftedWords words 2 := by
    rw [sameShifted 13, shiftedWords, ← tested.third, ← tested.last]; rfl
  have shifted3 : shifted 10 = shiftedWords words 3 := by
    rw [sameShifted 10, shiftedWords, ← tested.last]; rfl
  have shiftedOther : ∀ index : Fin 32,
      index ∉ ([1, 2, 8, 10, 11, 12, 13, 14, 15] : List (Fin 32)) → shifted index = value index := by
    intro index outside
    fin_cases index <;>
      first
      | exact absurd (by decide) outside
      | exact (sameShifted _).trans (tested.other _ (by decide))
  have shifted8 : shifted 8 = words 0 := (sameShifted 8).trans tested.first
  -- 21..24: store the shifted words at the bottom of the frame
  have context3 := context2.afterStore (shiftedWords words 0) (entry.slotWrite 0 (by decide) (by decide))
  have context4 := context3.afterStore (shiftedWords words 1) (entry.slotWrite 4 (by decide) (by decide))
  have context5 := context4.afterStore (shiftedWords words 2) (entry.slotWrite 8 (by decide) (by decide))
  have context6 : WordContext text (framePolicy stack input) resume (passed frame value words) :=
    context5.afterStore (shiftedWords words 3) (entry.slotWrite 12 (by decide) (by decide))
  apply Reach.step
  · exact storeEdge context2 ⟨21, by decide⟩ rfl rfl shifted2 shifted0 (by decide) (by decide)
      (frameSlot fits _ 0 (by simp) (by decide)) (entry.slotWrite 0 (by decide) (by decide))
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  apply Reach.step
  · exact storeEdge context3 ⟨22, by decide⟩ rfl rfl shifted2 shifted1 (by decide) (by decide)
      (frameSlot fits _ 4 (by simp) (by decide)) (entry.slotWrite 4 (by decide) (by decide))
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  apply Reach.step
  · exact storeEdge context4 ⟨23, by decide⟩ rfl rfl shifted2 shifted2' (by decide) (by decide)
      (frameSlot fits _ 8 (by simp) (by decide)) (entry.slotWrite 8 (by decide) (by decide))
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  apply Reach.step
  · exact storeEdge context5 ⟨24, by decide⟩ rfl rfl shifted2 shifted3 (by decide) (by decide)
      (frameSlot fits _ 12 (by simp) (by decide)) (entry.slotWrite 12 (by decide) (by decide))
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  -- 25: mv a0, sp
  apply Reach.step
  · symbolic_pure context6 at 25
    · exact within shifted2 low1 high1
    · exact within shifted2 low1 high1
  -- 26, 27: auipc ra, 0; jalr ra, -0x68(ra)
  apply Reach.step
  · exact context6.auipc (S := Snapshot) ⟨26, by decide⟩ rfl rfl (by decide) (Symbolic.writesNext _ _)
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  apply Reach.step
  · exact callEdge context6 ⟨27, by decide⟩ rfl rfl (link := 0x80001c64#32) rfl (by decide) (by decide)
      (within shifted2 low1 high1) (within shifted2 low1 high1)
  apply Reach.rename 0 rfl
  intro inner sameInner
  have link1 : inner 1 = 0x80001c6c#32 := (sameInner 1).trans rfl
  have inner2 : inner 2 = lowered value := (sameInner 2).trans shifted2
  have inner2Nat : (inner 2).toNat = (value 2).toNat - 32 := by rw [inner2, entry.loweredToNat]
  have inner10 : inner 10 = lowered value := (sameInner 10).trans shifted2
  have inner10Nat : (inner 10).toNat = (value 2).toNat - 32 := by rw [inner10, entry.loweredToNat]
  have innerEntry : Entry stack input resume (passed frame value words) inner (shiftedWords words) (n + 1) := by
    have aligned := entry.aligned
    have fitsHigh := stack.fits
    refine ⟨context6, entry.bytes, by rw [link1]; decide, by rw [inner2Nat]; omega, by omega,
      by rw [inner2Nat]; omega, by rw [inner2Nat]; omega, by rw [inner10Nat]; omega, ?_,
      Or.inl (by rw [inner2Nat, inner10Nat]), ?_, entry.textApart⟩
    · intro k small
      rw [inner10Nat]
      exact entry.slotRead (4 * k) (by omega) (by omega)
    · intro k
      rw [inner10Nat]
      fin_cases k
      · exact ((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther (by omega))
      · exact (((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega))
      · exact ((wordAtStore _ _ _).storeOther (by omega))
      · exact (wordAtStore _ _ _)
  have innerBound : (bitsOf (shiftedWords words)).toNat < 2 ^ n := by
    rw [bitsShifted, BitVec.toNat_ushiftRight, Nat.shiftRight_one]
    rw [Nat.pow_succ] at bound
    omega
  apply Reach.bind (ih (passed frame value words) inner (shiftedWords words) innerEntry innerBound)
  intro memory final ⟨finalPC, final10, finalSaved, finalMem⟩
  rw [inner2Nat] at finalMem
  have deep := entry.deep
  have codeSame : ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
      memory[byte]? = (passed frame value words).mem[byte]? := by
    intro byte low high
    apply finalMem
    rcases entry.textApart byte low high with h | h <;> omega
  have context7 := context6.afterMemory memory codeSame
  apply Reach.rename 112 (by rw [finalPC, link1]; rfl)
  intro back sameBack
  have back2 : back 2 = lowered value :=
    ((sameBack 2).trans (finalSaved 2 (by decide))).trans inner2
  have back10 : back 10 = BitVec.ofNat 32 (bitsOf (shiftedWords words)).cpop.toNat :=
    (sameBack 10).trans final10
  have back8 : back 8 = words 0 :=
    ((sameBack 8).trans (finalSaved 8 (by decide))).trans ((sameInner 8).trans shifted8)
  have backOther : ∀ index : Fin 32,
      index ∉ ([1, 2, 8, 10, 11, 12, 13, 14, 15] : List (Fin 32)) → back index = value index := by
    intro index outside
    fin_cases index <;>
      first
      | exact absurd (by decide) outside
      | exact ((sameBack _).trans (finalSaved _ (by decide))).trans
          ((sameInner _).trans (shiftedOther _ (by decide)))
  have restored := restoredSp back2
  -- 28: addi a1, sp, 23
  apply Reach.step
  · symbolic_pure context7 at 28
    · exact within back2 low1 high1
    · exact within back2 low1 high1
  -- 29: sb a0, 23(sp)
  have slot23 : stack.contains ((value 2).toNat - 32 + 23) 1 := by
    have := stack.fits
    refine ⟨by decide, ?_, ?_⟩ <;> omega
  have effective23 := frameSlot fits (23 : BitVec 12) 23 (by simp) (by decide)
  have permission := entry.bytes (lowered value + BitVec.signExtend 32 (23 : BitVec 12))
    (by rw [effective23]; exact slot23)
  have outside23 : (value 2).toNat - 32 + 23 < text.base.toNat ∨
      text.base.toNat + 4 * text.code.length ≤ (value 2).toNat - 32 + 23 := by
    have := entry.textApart
    by_contra h
    rcases this ((value 2).toNat - 32 + 23) (by omega) (by omega) with h' | h' <;> omega
  have context8 := context7.afterByteStore ((value 2).toNat - 32 + 23)
    ((BitVec.ofNat 32 (bitsOf (shiftedWords words)).cpop.toNat).setWidth 8) outside23
  apply Reach.step
  · exact byteStoreEdge context7 ⟨29, by decide⟩ rfl rfl back2 back10.symm.symm (by decide) (by decide)
      effective23 ⟨Or.inr rfl, slot23⟩ permission.1
      (within back2 low1 high1) (within back2 low1 high1)
  -- 30: lbu a0, 23(sp)
  apply Reach.step
  · exact byteLoadEdge context8 ⟨30, by decide⟩ rfl rfl back2 (by decide) (by decide)
      effective23 (Or.inr ⟨rfl, slot23⟩) permission.2 (storeByteSame _ _ _)
      (within back2 low1 high1) (within back2 low1 high1)
  -- 31: andi s0, s0, 1;  32: add a0, a0, s0
  apply Reach.step
  · symbolic_pure context8 at 31
    · exact within back2 low1 high1
    · exact within back2 low1 high1
  apply Reach.step
  · symbolic_pure context8 at 32
    · exact within back2 low1 high1
    · exact within back2 low1 high1
  -- 33: j 140
  apply Reach.step
  · exact jumpEdge context8 ⟨33, by decide⟩ rfl rfl (target := 140) (by decide) (by decide)
      (within back2 low1 high1) (within back2 low1 high1)
  -- 35: zext.b a0, a0
  apply Reach.step
  · symbolic_pure context8 at 35
    · exact within back2 low1 high1
    · exact within back2 low1 high1
  -- 36, 37: restore ra and s0
  have keep : ∀ k, 24 ≤ k → k < 32 → ∀ byte, (value 2).toNat - 32 + k ≤ byte →
      byte < (value 2).toNat - 32 + k + 4 →
      memory[byte]? = (passed frame value words).mem[byte]? :=
    fun k low _ byte start _ => finalMem byte (Or.inr (by omega))
  apply Reach.step
  · exact loadEdge context8 ⟨36, by decide⟩ rfl rfl back2 (by decide) (by decide)
      (frameSlot fits _ 28 (by simp) (by decide)) (entry.slotRead 28 (by decide) (by decide))
      (WordAt.storeByteOther (WordAt.congr
        (((((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther
          (by omega)).storeOther (by omega)).storeOther (by omega)))
        (keep 28 (by decide) (by decide))) (by omega))
      (within back2 low1 high1) (within back2 low1 high1)
  apply Reach.step
  · exact loadEdge context8 ⟨37, by decide⟩ rfl rfl back2 (by decide) (by decide)
      (frameSlot fits _ 24 (by simp) (by decide)) (entry.slotRead 24 (by decide) (by decide))
      (WordAt.storeByteOther (WordAt.congr
        ((((((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)).storeOther
          (by omega)).storeOther (by omega)))
        (keep 24 (by decide) (by decide))) (by omega))
      (within back2 low1 high1) (within back2 low1 high1)
  -- 38: addi sp, sp, 32
  apply Reach.step
  · symbolic_pure context8 at 38
    · exact within back2 low1 high1
    · exact within restored entry.low0 entry.top
  -- 39: ret
  apply Reach.last
  · exact returnEdge context8 ⟨39, by decide⟩ rfl rfl (link := value 1) rfl entry.link
      (within restored entry.low0 entry.top) (within restored entry.low0 entry.top)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show ((((BitVec.ofNat 32 (bitsOf (shiftedWords words)).cpop.toNat).setWidth 8).setWidth 32 +
        (back 8 &&& BitVec.signExtend 32 (1 : BitVec 12))) &&& BitVec.signExtend 32 (255 : BitVec 12)) = _
    rw [back8, resultByte _ (BitVec.toNat_cpop_le _), ← countShifted]
  · intro index outside
    fin_cases index <;>
      first
      | exact absurd (by decide) outside
      | rfl
      | exact restored
      | exact backOther _ (by decide)
  · intro byte outside
    rw [storeByteOutside _ _ _ _ (by omega), finalMem byte (by omega)]
    simp only [passed, saved, setWord]
    rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega)]

theorem callSpec (n : Nat) : CallSpec stack input resume n := by
  induction n with
  | zero =>
    intro frame value words entry bound
    exact entryBlock entry (fun isZero => zeroTail entry isZero) fun nonzero => by
      exfalso
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      simp only [Nat.pow_zero] at bound
      simp only [BitVec.toNat_ofNat]
      omega
  | succ n ih =>
    intro frame value words entry bound
    exact entryBlock entry (fun isZero => zeroTail entry isZero)
      fun _ => recursiveTail ih entry bound

end Routines.Popcount128.Proof
