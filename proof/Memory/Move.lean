import Riscfree.Memory.Model

/-!
# Lemmas about the byte-memory models

Proof-only facts about `Riscfree.Mem.move` and `Riscfree.Mem.fill`. No
approved statement depends on this module, so it may grow freely. The
pointwise characterizations `moveByte` and `fillByte` are the
facts the other lemmas, and machine-code certificates, build on.
-/

namespace Riscfree.Mem

/-- One fold step of `move` at every offset below `count`, from any
accumulated result. -/
private theorem moveFoldByte (memory result : Bytes) (dst src count address : Nat) :
    ((List.range count).foldl
        (fun result offset =>
          match memory[src + offset]? with
          | some byte => result.insert (dst + offset) byte
          | none => result.erase (dst + offset))
        result)[address]? =
      if dst ≤ address ∧ address < dst + count then memory[src + (address - dst)]?
      else result[address]? := by
  induction count with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    rw [if_neg (by omega)]
  | succ count previous =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · next byte read =>
      rw [Std.ExtHashMap.getElem?_insert, previous]
      by_cases last : dst + count = address
      · subst last
        simp [read]
      · simp only [beq_iff_eq, last, if_false]
        congr 1
        apply propext
        omega
    · next read =>
      rw [Std.ExtHashMap.getElem?_erase, previous]
      by_cases last : dst + count = address
      · subst last
        simp [read]
      · simp only [beq_iff_eq, last, if_false]
        congr 1
        apply propext
        omega

/-- Every byte of `move`: inside the destination, the original source byte
at the same offset (absent if it was absent); elsewhere, unchanged. -/
theorem moveByte (memory : Bytes) (dst src count address : Nat) :
    (move memory dst src count)[address]? =
      if dst ≤ address ∧ address < dst + count then memory[src + (address - dst)]?
      else memory[address]? :=
  moveFoldByte memory memory dst src count address

/-- Each destination byte holds the original source byte. -/
theorem moveInside (memory : Bytes) {dst src count offset : Nat} (inside : offset < count) :
    (move memory dst src count)[dst + offset]? = memory[src + offset]? := by
  rw [moveByte, if_pos (by omega), Nat.add_sub_cancel_left]

/-- Bytes outside the destination are unchanged. -/
theorem moveOutside (memory : Bytes) {dst src count address : Nat}
    (outside : address < dst ∨ dst + count ≤ address) :
    (move memory dst src count)[address]? = memory[address]? := by
  rw [moveByte, if_neg (by omega)]

/-- Copying nothing changes nothing. -/
theorem moveZero (memory : Bytes) (dst src : Nat) : move memory dst src 0 = memory := rfl

/-- Copying a range onto itself changes nothing, including absent bytes. -/
theorem moveSelf (memory : Bytes) (address count : Nat) :
    move memory address address count = memory := by
  apply Std.ExtHashMap.ext_getElem?
  intro observed
  rw [moveByte]
  split
  · next inside => rw [Nat.add_sub_cancel' inside.1]
  · rfl

/-- Two memories are equal when every byte agrees; this is how a
certificate's final memory is shown to be a `move`. -/
theorem eqMove {memory final : Bytes} {dst src count : Nat}
    (inside : ∀ offset < count, final[dst + offset]? = memory[src + offset]?)
    (outside : ∀ address, address < dst ∨ dst + count ≤ address → final[address]? = memory[address]?) :
    final = move memory dst src count := by
  apply Std.ExtHashMap.ext_getElem?
  intro address
  rw [moveByte]
  split
  · next within =>
    have := inside (address - dst) (by omega)
    rwa [Nat.add_sub_cancel' within.1] at this
  · exact outside address (by omega)

/-- One fold step of `fill` at every offset below `count`. -/
private theorem fillFoldByte (result : Bytes) (dst count address : Nat) (byte : BitVec 8) :
    ((List.range count).foldl (fun result offset => result.insert (dst + offset) byte) result)[address]? =
      if dst ≤ address ∧ address < dst + count then some byte else result[address]? := by
  induction count with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    rw [if_neg (by omega)]
  | succ count previous =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.ExtHashMap.getElem?_insert, previous]
    by_cases last : dst + count = address
    · subst last
      simp
    · simp only [beq_iff_eq, last, if_false]
      congr 1
      apply propext
      omega

/-- Every byte of `fill`: the fill byte inside the destination, unchanged
elsewhere. -/
theorem fillByte (memory : Bytes) (dst count address : Nat) (byte : BitVec 8) :
    (fill memory dst count byte)[address]? =
      if dst ≤ address ∧ address < dst + count then some byte else memory[address]? :=
  fillFoldByte memory dst count address byte

end Riscfree.Mem
