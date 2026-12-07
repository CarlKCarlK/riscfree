import Std.Data.ExtHashMap

/-!
# Mathematical models of byte-memory operations

**Stability.** An approved statement may use these definitions, and then
they are part of its approval digest. Any change here, including a change
that seems harmless, requires re-approval of every statement that uses
them. Proofs about them belong outside this module (`proof/Memory/`), and
machine-code certificates belong in `proof/Helpers/`.

These are models of the C library operations `memmove`, `memcpy`, `memset`,
`memcmp` and `bcmp`, independent of any machine, compiler or alignment.
Memory is a finite partial map from natural-number addresses to bytes, the
same type as `Riscfree.RV32.ByteMemory`, which unfolds to it. Addresses are
natural numbers and never wrap. The domains are total: every model is
defined for every argument.

What a particular implementation requires, such as no address wrap, present
source bytes, alignment, or a disjointness that C demands of `memcpy`, is a
premise of that implementation's certificate, not part of these models.

This module must import nothing from `Riscfree.RV32` or any machine model.
`just model-imports` (`scripts/ModelImports.lean`) checks this.
-/

namespace Riscfree.Mem

/-- Byte memory: a finite partial map from addresses to bytes. -/
abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

/-- Copy `count` bytes from `src` to `dst`, as C `memmove` does. Every
destination byte `dst + i` with `i < count` gets the byte that `src + i`
held in `memory` before the copy, so overlapping ranges are copied as if
through a temporary buffer. If a source byte is absent, the corresponding
destination byte becomes absent. Every other byte is unchanged.

Each step reads from the original `memory` and writes into the
accumulated result, which is what makes overlap well defined. -/
def move (memory : Bytes) (dst src count : Nat) : Bytes :=
  (List.range count).foldl
    (fun result offset =>
      match memory[src + offset]? with
      | some byte => result.insert (dst + offset) byte
      | none => result.erase (dst + offset))
    memory

/-- C `memcpy`. It is `move`; C additionally requires the two ranges to be
disjoint, and a `memcpy` certificate states that as its premise. -/
abbrev copy (memory : Bytes) (dst src count : Nat) : Bytes :=
  move memory dst src count

/-- Set the `count` bytes from `dst` to `byte`, as C `memset` does (with
the fill value already truncated to a byte). Every other byte is
unchanged. -/
def fill (memory : Bytes) (dst count : Nat) (byte : BitVec 8) : Bytes :=
  (List.range count).foldl (fun result offset => result.insert (dst + offset) byte) memory

/-- Compare the `count` bytes from `first` and from `second` in order, as
unsigned bytes, as C `memcmp` does. The result is the order of the first
differing byte pair, or `.eq` if all `count` pairs are equal. It is `none`
if an absent byte is reached before the first difference: C leaves reading
uninitialized memory undefined, and the model does not invent a value. -/
def compare (memory : Bytes) (first second count : Nat) : Option Ordering :=
  go 0 count
where
  /-- Compare `remaining` byte pairs starting at `offset`. -/
  go (offset remaining : Nat) : Option Ordering :=
    match remaining with
    | 0 => some .eq
    | remaining + 1 =>
      match memory[first + offset]?, memory[second + offset]? with
      | some left, some right =>
        if left = right then go (offset + 1) remaining
        else some (Ord.compare left.toNat right.toNat)
      | _, _ => none

/-- C `bcmp`: whether the `count` bytes from `first` and from `second` are
equal, with `none` exactly when `compare` is `none`. -/
def equal (memory : Bytes) (first second count : Nat) : Option Bool :=
  (compare memory first second count).map (· == .eq)

end Riscfree.Mem
