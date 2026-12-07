import Riscfree.BoundedVec.Spec

/-!
# Memory facts for the BoundedVec insertions

These lemmas are about byte memories only. They give the representation of
the inserted sequence from the bytes that the routine's copy and stores
leave, and the bytes `memmove` needs from the source slots.
-/

namespace Routines.BoundedVec

open Riscfree.RV32 BorrowedRawVec

/-- An element encoding of a BoundedVec: four-byte words or pairs of words. -/
structure Elements (Element : Type) where
  stride : Nat
  holds : ByteMemory → Nat → Element → Prop
  store : ByteMemory → Nat → Element → ByteMemory
  width : stride = 4 ∨ stride = 8
  here : ∀ m address value, holds (store m address value) address value
  transport : ∀ {m other : ByteMemory} {address target : Nat} {value : Element},
    holds m address value → (∀ k < stride, other[target + k]? = m[address + k]?) →
    holds other target value
  outside : ∀ m address value byte, (byte < address ∨ address + stride ≤ byte) →
    (store m address value)[byte]? = m[byte]?
  words : ∀ {m : ByteMemory} {address : Nat} {value : Element}, holds m address value →
    ∀ i, i % 4 = 0 → i + 4 ≤ stride → ∃ word, WordAt m (address + i) word

theorem wordTransport {m other : ByteMemory} {address target : Nat} {value : Word}
    (word : WordAt m address value) (same : ∀ k < 4, other[target + k]? = m[address + k]?) :
    WordAt other target value := by
  intro byte
  rw [same byte.val byte.isLt]
  exact word byte

def words : Elements Word where
  stride := 4
  holds := WordAt
  store := storeWord
  width := Or.inl rfl
  here := wordAtStore
  transport := wordTransport
  outside := storeWordOutside
  words := by
    intro m address value word i aligned fits
    have zero : i = 0 := by omega
    subst zero
    exact ⟨value, word⟩

def pairs : Elements Pair where
  stride := 8
  holds := pairAt
  store memory address value :=
    storeWord (storeWord memory address value.key) (address + 4) value.value
  width := Or.inr rfl
  here := by
    intro m address value
    exact ⟨(wordAtStore _ _ _).storeOther (Or.inl (by omega)), wordAtStore _ _ _⟩
  transport := by
    intro m other address target value held same
    refine ⟨wordTransport held.1 fun k small => same k (by omega), ?_⟩
    exact wordTransport held.2 fun k small => by
      rw [show target + 4 + k = target + (4 + k) by omega, same _ (by omega)]
      rw [show address + (4 + k) = address + 4 + k by omega]
  outside := by
    intro m address value byte outside
    rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega)]
  words := by
    intro m address value held i aligned fits
    have cases : i = 0 ∨ i = 4 := by omega
    rcases cases with rfl | rfl
    · exact ⟨value.key, held.1⟩
    · exact ⟨value.value, held.2⟩

theorem Elements.congruent (ops : Elements Element) {m other : ByteMemory} {address : Nat}
    {value : Element} (held : ops.holds m address value)
    (same : ∀ byte, address ≤ byte → byte < address + ops.stride → other[byte]? = m[byte]?) :
    ops.holds other address value :=
  ops.transport held fun k small => same _ (by omega) (by omega)

theorem Elements.positive (ops : Elements Element) : 0 < ops.stride := by
  rcases ops.width with h | h <;> omega

theorem Elements.byte (ops : Elements Element) {m : ByteMemory} {address : Nat} {value : Element}
    (held : ops.holds m address value) (k : Nat) (small : k < ops.stride) :
    ∃ b, m[address + k]? = some b := by
  have aligned : (k / 4 * 4) % 4 = 0 := by omega
  have fits : k / 4 * 4 + 4 ≤ ops.stride := by rcases ops.width with h | h <;> omega
  obtain ⟨word, at4⟩ := ops.words held _ aligned fits
  have offset := at4 ⟨k % 4, Nat.mod_lt _ (by decide)⟩
  rw [show address + k / 4 * 4 + k % 4 = address + k by omega] at offset
  exact ⟨_, offset⟩

/-! ## Inserted sequences -/

def inserted (xs : List Element) (index : Nat) (value : Element) : List Element :=
  xs.take index ++ value :: xs.drop index

theorem insertedLength (xs : List Element) (index : Nat) (value : Element)
    (inside : index ≤ xs.length) : (inserted xs index value).length = xs.length + 1 := by
  simp only [inserted, List.length_append, List.length_take, List.length_cons, List.length_drop,
    Nat.min_eq_left inside]
  omega

theorem insertedPrefix (xs : List Element) {index i : Nat} (value : Element)
    (inside : index ≤ xs.length) (before : i < index) :
    (inserted xs index value)[i]? = xs[i]? := by
  unfold inserted
  rw [List.getElem?_append_left (by simpa [List.length_take, Nat.min_eq_left inside]),
    List.getElem?_take_of_lt before]

theorem insertedIndex (xs : List Element) {index : Nat} (value : Element)
    (inside : index ≤ xs.length) :
    (inserted xs index value)[index]? = some value := by
  unfold inserted
  rw [List.getElem?_append_right (by simp [List.length_take, Nat.min_eq_left inside]),
    List.length_take, Nat.min_eq_left inside, Nat.sub_self, List.getElem?_cons_zero]

theorem insertedSuccessor (xs : List Element) {index i : Nat} (value : Element)
    (inside : index ≤ xs.length) (after : index ≤ i) :
    (inserted xs index value)[i + 1]? = xs[i]? := by
  unfold inserted
  rw [List.getElem?_append_right (by simp only [List.length_take, Nat.min_eq_left inside]; omega),
    List.length_take, Nat.min_eq_left inside, show i + 1 - index = i - index + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_drop, Nat.add_sub_of_le after]

/-! ## Representations -/

section

variable (ops : Elements Element)

/-- The layout and initialized prefix carry over to a memory that agrees on
the header and on the initialized slots. -/
theorem representationCongr {args : Storage} {elements : List Element} {before after : ByteMemory}
    (rep : BoundedVec.representation ops.stride ops.holds before args elements)
    (same : ∀ byte, ((headerRange args).contains byte 1 ∨ (backingRange ops.stride args).contains byte 1) →
      after[byte]? = before[byte]?) :
    BoundedVec.representation ops.stride ops.holds after args elements := by
  obtain ⟨⟨shape, bound, ⟨dataWord, capWord, lenWord⟩, slots⟩, endFits⟩ := rep
  have headerByte : ∀ byte, args.header.toNat ≤ byte → byte < args.header.toNat + 12 →
      after[byte]? = before[byte]? := fun byte low high =>
    same byte (Or.inl ⟨by decide, low, by simp only [headerRange]; omega⟩)
  refine ⟨⟨shape, bound, ⟨?_, ?_, ?_⟩, ?_⟩, endFits⟩
  · exact dataWord.congr fun byte low high => headerByte byte low (by omega)
  · exact capWord.congr fun byte low high => headerByte byte (by omega) (by omega)
  · exact lenWord.congr fun byte low high => headerByte byte (by omega) (by omega)
  · intro slot value selected
    have small : slot < elements.length := by
      by_contra large
      rw [List.getElem?_eq_none (by omega)] at selected
      cases selected
    have slotEnd : ops.stride * slot + ops.stride ≤ ops.stride * args.capacity.toNat := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    exact ops.congruent (slots slot value selected) fun byte low high =>
      same byte (Or.inr ⟨by decide, by simp only [backingRange]; omega, by simp only [backingRange]; omega⟩)

/-- The representation of the inserted sequence. `after` holds the original
slots from `index` one slot higher, the new value at `index`, the original
lower slots and header words, and the incremented length. -/
theorem insertedRepresentation {args : Storage} {elements : List Element} {index : Nat}
    {value : Element} {before after : ByteMemory}
    (rep : BoundedVec.representation ops.stride ops.holds before args elements)
    (inside : index ≤ elements.length) (room : elements.length < args.capacity.toNat)
    (shifted : ∀ i < ops.stride * (elements.length - index),
      after[args.data.toNat + ops.stride * (index + 1) + i]? =
        before[args.data.toNat + ops.stride * index + i]?)
    (lower : ∀ byte, args.data.toNat ≤ byte → byte < args.data.toNat + ops.stride * index →
      after[byte]? = before[byte]?)
    (valueHeld : ops.holds after (args.data.toNat + ops.stride * index) value)
    (headerWords : ∀ byte, args.header.toNat ≤ byte → byte < args.header.toNat + 8 →
      after[byte]? = before[byte]?)
    (lengthWord : WordAt after (args.header.toNat + 8) (BitVec.ofNat 32 (elements.length + 1))) :
    BoundedVec.representation ops.stride ops.holds after args (inserted elements index value) := by
  obtain ⟨⟨shape, bound, ⟨dataWord, capWord, _⟩, slots⟩, endFits⟩ := rep
  have positive := ops.positive
  refine ⟨⟨shape, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, endFits⟩
  · rw [insertedLength _ _ _ inside]; omega
  · exact dataWord.congr fun byte low high => headerWords byte low (by omega)
  · exact capWord.congr fun byte low high => headerWords byte (by omega) (by omega)
  · rw [insertedLength _ _ _ inside]; exact lengthWord
  · intro slot held selected
    rcases Nat.lt_or_ge slot index with early | late
    · rw [insertedPrefix _ _ inside early] at selected
      have slotEnd : ops.stride * slot + ops.stride ≤ ops.stride * index := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ early
      exact ops.congruent (slots slot held selected) fun byte low high =>
        lower byte (by omega) (by omega)
    · rcases Nat.eq_or_lt_of_le late with same | later
      · subst same
        rw [insertedIndex _ _ inside, Option.some.injEq] at selected
        subst selected
        exact valueHeld
      · obtain ⟨i, rfl⟩ : ∃ i, slot = i + 1 := ⟨slot - 1, by omega⟩
        rw [insertedSuccessor _ _ inside (by omega)] at selected
        have small : i < elements.length := by
          by_contra large
          rw [List.getElem?_eq_none (by omega)] at selected
          cases selected
        refine ops.transport (slots i held selected) fun k bound => ?_
        have offset : ops.stride * (i - index) + k < ops.stride * (elements.length - index) := by
          have : ops.stride * (i - index) + ops.stride ≤ ops.stride * (elements.length - index) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have moved := shifted _ offset
        have lowShift : ops.stride * (i + 1) = ops.stride * (index + 1) + ops.stride * (i - index) := by
          rw [← Nat.mul_add]; congr 1; omega
        have highShift : ops.stride * i = ops.stride * index + ops.stride * (i - index) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [lowShift, highShift]
        rw [show args.data.toNat + (ops.stride * (index + 1) + ops.stride * (i - index)) + k =
          args.data.toNat + ops.stride * (index + 1) + (ops.stride * (i - index) + k) by omega,
          show args.data.toNat + (ops.stride * index + ops.stride * (i - index)) + k =
          args.data.toNat + ops.stride * index + (ops.stride * (i - index) + k) by omega]
        exact moved

end

end Routines.BoundedVec
