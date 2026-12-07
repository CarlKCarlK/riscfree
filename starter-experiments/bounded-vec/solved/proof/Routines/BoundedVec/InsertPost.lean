import Routines.BoundedVec.CopyGeometry

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec

theorem ByteRange.separated {a b : ByteRange} (apart : a.disjoint b)
    {byte : Nat} (inside : a.contains byte 1) (nonempty : 0 < b.size) :
    byte < b.start ∨ b.start + b.size ≤ byte := by
  have first := inside.2.1
  have last := inside.2.2
  rcases apart with h | h | h | h <;> omega

theorem ByteRange.symmDisjoint {a b : ByteRange} (apart : a.disjoint b) : b.disjoint a := by
  rcases apart with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem resultWriteSubset (args : BoundedVec.InsertArgs) (byte : Nat)
    (inside : (BoundedVec.pairResultWrite args).contains byte 1) :
    (BoundedVec.resultRange args).contains byte 1 := by
  obtain ⟨_, low, high⟩ := inside
  refine ⟨by decide, low, ?_⟩
  change byte + 1 ≤ args.resultPointer.toNat + 12
  change byte + 1 ≤ args.resultPointer.toNat + (if BoundedVec.full args then 12 else 4) at high
  split at high <;> omega

private theorem resultDoesNotTouch {stride : Nat} {indirect : Bool} {args : BoundedVec.InsertArgs}
    (resultShape : indirect = true → BoundedVec.pairResultLayout args stride)
    {byte : Nat} (inside : (headerRange args.toStorage).contains byte 1 ∨
      (backingRange stride args.toStorage).contains byte 1) :
    ∀ range ∈ (if indirect then [BoundedVec.pairResultWrite args] else []), ¬ range.contains byte 1 := by
  intro range member within
  cases indirect
  · simp at member
  · have same : range = BoundedVec.pairResultWrite args := List.mem_singleton.mp member
    subst range
    have owned := resultWriteSubset args byte within
    have nonempty : 0 < (BoundedVec.resultRange args).size := by change 0 < 12; decide
    obtain ⟨_, _, _, header, backing⟩ := resultShape rfl
    rcases inside with first | second
    · have apart := ByteRange.separated (ByteRange.symmDisjoint header) first nonempty
      exact (by have := owned.2.1; have := owned.2.2; omega : False)
    · have apart := ByteRange.separated (ByteRange.symmDisjoint backing) second nonempty
      exact (by have := owned.2.1; have := owned.2.2; omega : False)

theorem fullRepresentation {Element : Type} (ops : Elements Element)
    {args : BoundedVec.InsertArgs} {indirect : Bool} {m final : Machine} {xs : List Element}
    (rep : BoundedVec.representation ops.stride ops.holds m.mem args.toStorage xs)
    (shape : indirect = true → BoundedVec.pairResultLayout args ops.stride)
    (full : BoundedVec.full args = true)
    (preserved : BoundedVec.preservesCaller ops.stride indirect args m final (returnWrites ops.stride indirect args)) :
    BoundedVec.representation ops.stride ops.holds final.mem args.toStorage xs := by
  apply representationCongr ops rep
  intro byte inside
  apply preserved byte
  · rcases inside with h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  · simpa [returnWrites, full] using resultDoesNotTouch shape inside

set_option maxHeartbeats 900000 in
theorem insertedPostRepresentation {Element : Type} (ops : Elements Element)
    {args : BoundedVec.InsertArgs} {indirect : Bool} {m final : Machine} {xs : List Element} {value : Element}
    (rep : BoundedVec.representation ops.stride ops.holds m.mem args.toStorage xs)
    (len : args.length.toNat = xs.length) (valid : args.index.toNat ≤ args.length.toNat)
    (room : args.length.toNat < args.capacity.toNat) (full : BoundedVec.full args = false)
    (shape : indirect = true → BoundedVec.pairResultLayout args ops.stride)
    (preserved : BoundedVec.preservesCaller ops.stride indirect args m final (returnWrites ops.stride indirect args))
    (shifted : ∀ i < copyLength ops.stride args,
      final.mem[destination ops.stride args + i]? = m.mem[source ops.stride args + i]?)
    (newValue : ops.holds final.mem (source ops.stride args) value)
    (newLength : WordAt final.mem (args.header.toNat + 8) (BitVec.ofNat 32 (xs.length + 1))) :
    BoundedVec.representation ops.stride ops.holds final.mem args.toStorage
      (inserted xs args.index.toNat value) := by
  have lay := rep.1.1
  have separated := lay.2.2.2.2.2.2
  have cap : 0 < ops.stride * args.capacity.toNat := Nat.mul_pos ops.positive (by omega)
  have beforeEnd : ops.stride * args.index.toNat ≤ ops.stride * args.capacity.toNat :=
    Nat.mul_le_mul_left _ (by omega)
  have touchedEnd : source ops.stride args + ops.stride * (args.length.toNat + 1 - args.index.toNat)
      ≤ args.data.toNat + ops.stride * args.capacity.toNat := by
    unfold source
    rcases ops.width with h | h <;> simp only [h] <;> omega
  refine insertedRepresentation ops rep (by omega) (by omega)
    (by simpa [copyLength, len, source, destination] using shifted) ?_ newValue ?_ newLength
  · intro byte low high
    have inBacking : (backingRange ops.stride args.toStorage).contains byte 1 :=
      ⟨by decide, low, by change byte + 1 ≤ args.data.toNat + ops.stride * args.capacity.toNat; omega⟩
    apply preserved byte ⟨_, by simp, inBacking⟩
    intro range member within
    have member' : range = lengthRange args.toInsertArgs ∨ range = BoundedVec.touched ops.stride args ∨
        range ∈ (if indirect then [BoundedVec.pairResultWrite args] else []) := by
      simpa [returnWrites, full] using member
    rcases member' with rfl | rfl | result
    · have outHeader := ByteRange.separated (ByteRange.symmDisjoint separated) inBacking (show 0 < 12 by decide)
      obtain ⟨_, first, last⟩ := within
      dsimp [headerRange, lengthRange] at outHeader first last
      omega
    · have first := within.2.1
      change args.data.toNat + ops.stride * args.index.toNat ≤ byte at first
      omega
    · exact resultDoesNotTouch shape (Or.inr inBacking) range result within
  · intro byte low high
    have inHeader : (headerRange args.toStorage).contains byte 1 :=
      ⟨by decide, low, by change byte + 1 ≤ args.header.toNat + 12; omega⟩
    apply preserved byte ⟨_, by simp, inHeader⟩
    intro range member within
    have member' : range = lengthRange args.toInsertArgs ∨ range = BoundedVec.touched ops.stride args ∨
        range ∈ (if indirect then [BoundedVec.pairResultWrite args] else []) := by
      simpa [returnWrites, full] using member
    rcases member' with rfl | rfl | result
    · have first := within.2.1
      change args.header.toNat + 8 ≤ byte at first
      omega
    · have outBacking := ByteRange.separated separated inHeader cap
      obtain ⟨_, first, last⟩ := within
      change source ops.stride args ≤ byte at first
      change byte + 1 ≤ source ops.stride args + ops.stride * (args.length.toNat + 1 - args.index.toNat) at last
      dsimp [backingRange] at outBacking
      unfold source at first
      omega
    · exact resultDoesNotTouch shape (Or.inl inHeader) range result within

end Routines.BoundedVec
