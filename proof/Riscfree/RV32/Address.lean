import Init.Data.BitVec.Lemmas

/-!
# Address arithmetic without wrapping

These lemmas connect bitvector address calculations to natural-number
layouts. A layout bound gives representability. Alignment, access width,
and memory permissions are separate premises of the machine access lemmas.
-/

namespace Riscfree.RV32.Address

/-- An offset strictly inside a half-open range is below its address limit.
The range's one-past-end address may equal the limit. -/
theorem offset_lt {base size offset limit : Nat} (fits : base + size ≤ limit)
    (inside : offset < size) : base + offset < limit :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside base) fits

/-- Adding a natural byte offset agrees with natural addition when the sum
is representable. The sum bound also shows that converting the offset to
a bitvector does not wrap. -/
theorem addOffsetToNat {width : Nat} {base : BitVec width} {offset : Nat}
    (fits : base.toNat + offset < 2 ^ width) :
    (base + BitVec.ofNat width offset).toNat = base.toNat + offset := by
  have offsetFits : offset < 2 ^ width := Nat.lt_of_le_of_lt (Nat.le_add_left offset base.toNat) fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt fits]

/-- Convert a nonnegative RV32 immediate once, before reasoning about a
symbolic address. The caller supplies the immediate interpretation. -/
theorem addImmediateToNat {base : BitVec 32} {immediate : BitVec 12} {offset : Nat}
    (extended : immediate.signExtend 32 = BitVec.ofNat 32 offset)
    (fits : base.toNat + offset < 2 ^ 32) :
    (base + immediate.signExtend 32).toNat = base.toNat + offset := by
  rw [extended]
  exact addOffsetToNat fits

/-- Subtract a natural offset from a machine address without underflow. -/
theorem subOffsetToNat {width : Nat} {base : BitVec width} {offset : Nat}
    (fits : offset ≤ base.toNat) :
    (base - BitVec.ofNat width offset).toNat = base.toNat - offset := by
  have magnitude : (BitVec.ofNat width offset).toNat = offset :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits base.isLt)
  have ordered : BitVec.ofNat width offset ≤ base := BitVec.le_def.mpr (by rw [magnitude]; exact fits)
  rw [BitVec.toNat_sub_of_le ordered, magnitude]

/-- Subtract the magnitude of a negative RV32 immediate without underflow.
The bitvector equation identifies the immediate, and the natural bound
proves the subtraction is representable. -/
theorem subImmediateToNat {base : BitVec 32} {immediate : BitVec 12} {bytes : Nat}
    (extended : immediate.signExtend 32 = -(BitVec.ofNat 32 bytes))
    (fits : bytes ≤ base.toNat) :
    (base + immediate.signExtend 32).toNat = base.toNat - bytes := by
  have bytesFit := Nat.lt_of_le_of_lt fits base.isLt
  have magnitude : (BitVec.ofNat 32 bytes).toNat = bytes := Nat.mod_eq_of_lt bytesFit
  have ordered : BitVec.ofNat 32 bytes ≤ base := BitVec.le_def.mpr (by simpa only [magnitude] using fits)
  rw [extended, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le ordered, magnitude]

/-- The end of slot `index` is at or below the end of an array of `count`
slots. The stride is measured in bytes. -/
theorem slotEnd_le {base stride index count : Nat} (inBounds : index < count) :
    base + stride * index + stride ≤ base + stride * count := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left stride inBounds) base

/-- A byte within a slot has a representable address, even when the array
ends exactly at the address limit. An empty array supplies no valid index. -/
theorem indexedOffsetToNat {width : Nat} {base : BitVec width} {stride index count offset : Nat}
    (fits : base.toNat + stride * count ≤ 2 ^ width)
    (inBounds : index < count) (inside : offset < stride) :
    (base + BitVec.ofNat width (stride * index + offset)).toNat = base.toNat + stride * index + offset := by
  have slotFits := Nat.le_trans (slotEnd_le (stride := stride) inBounds) fits
  have addressFits := offset_lt slotFits inside
  rw [Nat.add_assoc] at addressFits ⊢
  exact addOffsetToNat addressFits

/-- Subtract a frame size from the stack pointer, then add an offset up to
the top of the frame. The top is useful as an endpoint. A memory access
also needs its entire width to lie inside the permitted range. -/
theorem frameOffsetToNat {width : Nat} {sp offset : BitVec width} {frameBytes : Nat}
    (fits : frameBytes ≤ sp.toNat) (inside : offset.toNat ≤ frameBytes) :
    (sp - BitVec.ofNat width frameBytes + offset).toNat = sp.toNat - frameBytes + offset.toNat := by
  have frameNat : (BitVec.ofNat width frameBytes).toNat = frameBytes :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits sp.isLt)
  have lower : BitVec.ofNat width frameBytes ≤ sp := BitVec.le_def.mpr (by rw [frameNat]; exact fits)
  have subtraction : (sp - BitVec.ofNat width frameBytes).toNat = sp.toNat - frameBytes := by
    rw [BitVec.toNat_sub_of_le lower, frameNat]
  rw [BitVec.toNat_add_of_lt, subtraction]
  rw [subtraction]
  apply Nat.lt_of_le_of_lt (Nat.add_le_add_left inside _)
  rw [Nat.sub_add_cancel fits]
  exact sp.isLt

end Riscfree.RV32.Address
