import Memory.Move
import Riscfree.RV32.Store

/-!
# RV32 word views of the byte-memory models

The models in `Riscfree.Memory.Model` know nothing about words. This
adapter relates them to RV32's little-endian `WordAt`, so a proof about a
32-bit implementation can move between bytes and words. Proof-only: no
statement depends on it, and statements keep using `WordAt` itself.
-/

namespace Riscfree.Mem

open Riscfree.RV32

/-- A word inside the destination of a `move` is the source word at the same
offset. -/
theorem wordAtMoveInside (memory : ByteMemory) {dst src count offset : Nat}
    (inside : offset + 4 ≤ count) (value : BitVec 32) :
    WordAt (move memory dst src count) (dst + offset) value ↔ WordAt memory (src + offset) value := by
  unfold WordAt
  constructor
  · intro moved byte
    have := moved byte
    rwa [Nat.add_assoc, moveInside memory (by omega), ← Nat.add_assoc] at this
  · intro original byte
    rw [Nat.add_assoc, moveInside memory (by omega), ← Nat.add_assoc]
    exact original byte

/-- A word entirely outside the destination of a `move` is unchanged. -/
theorem wordAtMoveOutside (memory : ByteMemory) {dst src count address : Nat}
    (outside : address + 4 ≤ dst ∨ dst + count ≤ address) (value : BitVec 32) :
    WordAt (move memory dst src count) address value ↔ WordAt memory address value := by
  unfold WordAt
  constructor
  · intro moved byte
    have := moved byte
    rwa [moveOutside memory (by omega)] at this
  · intro original byte
    rw [moveOutside memory (by omega)]
    exact original byte

end Riscfree.Mem
