import Init

/-!
Small lemmas for constructing machine witnesses from layers of words.
Apply these before building byte memory so proofs can read a selected
layer without reducing the entire memory construction.
-/

namespace Riscfree.RV32.WitnessOverlay

/-- Replace consecutive words beginning at a word index. Later reads may
select this layer or fall through to the underlying word function. -/
def words {Word : Type} (start : Nat) (values : List Word) (rest : Nat → Word)
    (index : Nat) : Word :=
  if inside : start ≤ index ∧ index < start + values.length then
    values[index - start]'(by omega)
  else
    rest index

theorem wordsHit {Word : Type} {start : Nat} {values : List Word} {rest : Nat → Word}
    {offset : Nat} (inside : offset < values.length) :
    words start values rest (start + offset) = values[offset] := by
  unfold words
  rw [dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem wordsMiss {Word : Type} {start index : Nat} {values : List Word} {rest : Nat → Word}
    (outside : index < start ∨ start + values.length ≤ index) :
    words start values rest index = rest index := by
  unfold words
  rw [dif_neg (by omega)]

/-- Advancing a byte address by whole words advances its word index. -/
theorem offsetWordIndex {base offset : Nat} :
    (base + 4 * offset) / 4 = base / 4 + offset := by
  omega

end Riscfree.RV32.WitnessOverlay
