import Routines.Popcount128.Spec

open Riscfree.RV32

set_option autoImplicit false
set_option warningAsError true

theorem pilot_deniedStore_suggestion : ¬ (StackRange.below 0x5000 64).contains 0 4 := by
  grind only [StackRange.below, StackRange.contains]

theorem pilot_disjointBelow_suggestion {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (disjoint : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩ := by
  grind only [ByteRange.disjoint]

theorem pilot_disjointBelow_anchors {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (disjoint : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩ := by
  grind only [ByteRange.disjoint, #c5b7, #90fb]
