import Riscfree.RV32.CallContract

/-!
# Shared specification definitions for a generic 32-bit cell fixture

Development-only regression fixture (never exported into the starter).
-/

namespace Riscfree.Spec.Cell

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- Four little-endian bytes at `ptr` in `machine.mem` equal `value`. -/
def CellWord (machine : Machine) (ptr value : BitVec 32) : Prop :=
  ∃ b0 b1 b2 b3 : BitVec 8,
    machine.mem[ptr.toNat]? = some b0 ∧
    machine.mem[ptr.toNat + 1]? = some b1 ∧
    machine.mem[ptr.toNat + 2]? = some b2 ∧
    machine.mem[ptr.toNat + 3]? = some b3 ∧
    value = b3 ++ b2 ++ b1 ++ b0

/-- Pointer validity for a 4-byte aligned, non-null cell whose one-past-end
address fits in 32-bit space. -/
def CellPtrValid (ptr : BitVec 32) : Prop :=
  ptr ≠ 0 ∧ ptr.toNat % 4 = 0 ∧ ptr.toNat + 4 < 2 ^ 32

/-- Caller-owned 4-byte cell allocation with explicit read/write grants. -/
def cellRegions (ptr : BitVec 32) (read write : Bool) : List CallerRegion :=
  [⟨⟨ptr.toNat, 4⟩, read, write, true⟩]

end Riscfree.Spec.Cell
