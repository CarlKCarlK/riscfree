import Riscfree.RV32.Subword

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Overlap.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open Riscfree.RV32

/-- The destination segment already written agrees with the entry source.
Every other byte still has its entry value. Addresses here describe data
memory, with the caller's separate stack frame accounted for separately. -/
structure Progress (entry current : ByteMemory) (src dst low high : Nat) : Prop where
  copied : ∀ i, low ≤ i → i < high → current[dst + i]? = entry[src + i]?
  untouched : ∀ byte, byte < dst + low ∨ dst + high ≤ byte →
    current[byte]? = entry[byte]?

theorem Progress.empty (entry : ByteMemory) (src dst atIndex : Nat) :
    Progress entry entry src dst atIndex atIndex :=
  ⟨fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim, fun _ _ => rfl⟩

theorem forwardRead {entry current : ByteMemory} {src dst i width count : Nat}
    (progress : Progress entry current src dst 0 i)
    (direction : dst ≤ src ∨ src + count ≤ dst) (fits : i + width ≤ count)
    {byte : Nat} (inside : byte < width) :
    current[src + i + byte]? = entry[src + i + byte]? := by
  apply progress.untouched
  omega

theorem backwardRead {entry current : ByteMemory} {src dst i width count : Nat}
    (progress : Progress entry current src dst (i + width) count)
    (direction : src ≤ dst) {byte : Nat} (inside : byte < width) :
    current[src + i + byte]? = entry[src + i + byte]? :=
  progress.untouched _ (Or.inl (by omega))

private theorem extend {entry current next : ByteMemory} {src dst low high i width : Nat}
    (progress : Progress entry current src dst low high)
    (adjacent : i + width = low ∨ high = i)
    (written : ∀ j < width, next[dst + i + j]? = entry[src + i + j]?)
    (outside : ∀ byte, byte < dst + i ∨ dst + i + width ≤ byte →
      next[byte]? = current[byte]?) :
    Progress entry next src dst (min i low) (max (i + width) high) := by
  constructor
  · intro j lo hi
    by_cases inside : i ≤ j ∧ j < i + width
    · have offset := written (j - i) (by omega)
      convert offset using 2 <;> omega
    · rw [outside _ (by omega)]
      exact progress.copied j (by omega) (by omega)
  · intro byte out
    exact (outside _ (by omega)).trans (progress.untouched _ (by omega))

theorem forwardWord {entry current : ByteMemory} {src dst i count : Nat}
    (progress : Progress entry current src dst 0 i)
    (direction : dst ≤ src ∨ src + count ≤ dst) (fits : i + 4 ≤ count)
    {word : BitVec 32} (loaded : WordAt current (src + i) word) :
    Progress entry (storeWord current (dst + i) word) src dst 0 (i + 4) := by
  have more := extend progress (i := i) (width := 4) (Or.inr rfl)
    (next := storeWord current (dst + i) word) (fun j bound => by
      rw [wordAtStore current (dst + i) word ⟨j, bound⟩, ← loaded ⟨j, bound⟩]
      exact forwardRead progress direction fits bound)
    (fun byte outside => storeWordOutside _ _ _ byte outside)
  simpa using more

theorem backwardWord {entry current : ByteMemory} {src dst i count : Nat}
    (progress : Progress entry current src dst (i + 4) count)
    (direction : src ≤ dst) (fits : i + 4 ≤ count)
    {word : BitVec 32} (loaded : WordAt current (src + i) word) :
    Progress entry (storeWord current (dst + i) word) src dst i count := by
  have more := extend progress (i := i) (width := 4) (Or.inl rfl)
    (next := storeWord current (dst + i) word) (fun j bound => by
      rw [wordAtStore current (dst + i) word ⟨j, bound⟩, ← loaded ⟨j, bound⟩]
      exact backwardRead progress direction bound)
    (fun byte outside => storeWordOutside _ _ _ byte outside)
  simpa [Nat.min_eq_left (show i ≤ i + 4 by omega), Nat.max_eq_right fits] using more

theorem forwardByte {entry current : ByteMemory} {src dst i count : Nat}
    (progress : Progress entry current src dst 0 i)
    (direction : dst ≤ src ∨ src + count ≤ dst) (fits : i < count)
    {byte : BitVec 8} (loaded : current[src + i]? = some byte) :
    Progress entry (storeByte current (dst + i) byte) src dst 0 (i + 1) := by
  have more := extend progress (i := i) (width := 1) (Or.inr rfl)
    (next := storeByte current (dst + i) byte) (fun j bound => by
      have zero : j = 0 := by omega
      subst j
      simp only [Nat.add_zero]
      rw [storeByteSame, ← loaded]
      exact forwardRead progress direction (by omega : i + 1 ≤ count) (byte := 0) (by decide))
    (fun address outside => storeByteOutside _ _ _ address (by omega))
  simpa using more

theorem backwardByte {entry current : ByteMemory} {src dst i count : Nat}
    (progress : Progress entry current src dst (i + 1) count)
    (direction : src ≤ dst) (fits : i < count)
    {byte : BitVec 8} (loaded : current[src + i]? = some byte) :
    Progress entry (storeByte current (dst + i) byte) src dst i count := by
  have more := extend progress (i := i) (width := 1) (Or.inl rfl)
    (next := storeByte current (dst + i) byte) (fun j bound => by
      have zero : j = 0 := by omega
      subst j
      simp only [Nat.add_zero]
      rw [storeByteSame, ← loaded]
      exact backwardRead progress direction (byte := 0) (by decide))
    (fun address outside => storeByteOutside _ _ _ address (by omega))
  simpa [Nat.min_eq_left (show i ≤ i + 1 by omega),
    Nat.max_eq_right (show i + 1 ≤ count by omega)] using more

end Riscfree.Helpers.Memmove
