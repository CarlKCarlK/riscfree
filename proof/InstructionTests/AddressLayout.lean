import Riscfree.RV32.Address
import Riscfree.RV32.CallContract

namespace Riscfree.RV32

-- The array ends at the RV32 limit. Its last byte still fits.
example :
    ((0xfffffff0 : BitVec 32) + BitVec.ofNat 32 (8 * 1 + 7)).toNat = 0xffffffff :=
  Address.indexedOffsetToNat (stride := 8) (index := 1) (count := 2) (offset := 7)
    (by decide) (by decide) (by decide)

-- At the lowest possible stack pointer for this frame, both the base and
-- its upper endpoint are representable.
example : ((16#32 - 16#32) + 0#32).toNat = 0 :=
  Address.frameOffsetToNat (frameBytes := 16) (by decide) (by decide)

example : ((16#32 - 16#32) + 16#32).toNat = 16 :=
  Address.frameOffsetToNat (frameBytes := 16) (by decide) (by decide)

-- A zero-sized outer range has an empty subrange at the same endpoint.
example : (⟨0, 100⟩ : ByteRange).disjoint ⟨12, 0⟩ :=
  ByteRange.disjointRightSubrange (outer := ⟨12, 0⟩)
    (Or.inr (Or.inl rfl)) (by decide) (by decide)

end Riscfree.RV32
