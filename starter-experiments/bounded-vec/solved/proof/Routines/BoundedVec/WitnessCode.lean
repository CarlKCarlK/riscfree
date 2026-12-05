import Riscfree.RV32.ConcreteContract
import Riscfree.RV32.OutcomeTrace

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-- Store the words of a linked table, leaving every other byte alone. -/
def loadWords : Code → Nat → ByteMemory → ByteMemory
  | [], _, memory => memory
  | word :: rest, base, memory => storeWord (loadWords rest (base + 4) memory) base word.1

theorem loadWordsOutside (code : Code) (base : Nat) (memory : ByteMemory) (byte : Nat)
    (outside : byte < base ∨ base + 4 * code.length ≤ byte) :
    (loadWords code base memory)[byte]? = memory[byte]? := by
  induction code generalizing base with
  | nil => rfl
  | cons word rest ih =>
    simp only [List.length_cons] at outside
    rw [loadWords, storeWordOutside _ _ _ _ (by omega), ih _ (by omega)]

theorem loadedWord (code : Code) (base : Nat) (memory : ByteMemory)
    (index : Nat) (bound : index < code.length) :
    WordAt (loadWords code base memory) (base + 4 * index) code[index].1 := by
  induction code generalizing index base with
  | nil => simp at bound
  | cons word rest ih =>
    cases index with
    | zero => simpa [loadWords] using wordAtStore (loadWords rest (base + 4) memory) base word.1
    | succ i =>
      have next := ih (base + 4) i (by simp at bound; omega)
      have address : base + 4 + 4 * i = base + 4 * (i + 1) := by omega
      rw [address] at next
      exact next.storeOther (Or.inr (by omega))

def loadImages : List LinkedImage → ByteMemory → ByteMemory
  | [], memory => memory
  | text :: rest, memory => loadWords text.code text.base.toNat (loadImages rest memory)

theorem loadImagesOutside (images : List LinkedImage) (memory : ByteMemory) (byte : Nat)
    (outside : ∀ text ∈ images, byte < text.base.toNat ∨ text.base.toNat + 4 * text.code.length ≤ byte) :
    (loadImages images memory)[byte]? = memory[byte]? := by
  induction images with
  | nil => rfl
  | cons text rest ih =>
    rw [loadImages, loadWordsOutside _ _ _ _ (outside _ List.mem_cons_self)]
    exact ih fun other member => outside _ (List.mem_cons_of_mem _ member)

theorem loadedImageWords {images : List LinkedImage}
    (disjoint : images.Pairwise fun a b =>
      a.base.toNat + 4 * a.code.length ≤ b.base.toNat ∨ b.base.toNat + 4 * b.code.length ≤ a.base.toNat)
    (memory : ByteMemory) (text : LinkedImage) (member : text ∈ images) :
    ∀ index (bound : index < text.code.length),
      WordAt (loadImages images memory) (text.base.toNat + 4 * index) text.code[index].1 := by
  induction disjoint with
  | nil => simp at member
  | @cons first rest apart others ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact loadedWord _ _ _
    · intro index bound
      have held := ih later index bound
      apply held.congr
      intro byte low high
      exact loadWordsOutside _ _ _ _ (by rcases apart _ later with before | after <;> omega)

theorem witnessLoadedImage {images : List LinkedImage}
    (disjoint : images.Pairwise fun a b =>
      a.base.toNat + 4 * a.code.length ≤ b.base.toNat ∨ b.base.toNat + 4 * b.code.length ≤ a.base.toNat)
    {frame : Machine} (system : Concrete.System frame)
    (memory : ByteMemory) (text : LinkedImage) (member : text ∈ images)
    (fits : text.base.toNat + 4 * text.code.length ≤ 2 ^ 32) (aligned : text.base.toNat % 4 = 0) :
    text.loaded { frame with mem := loadImages images memory } := by
  refine ⟨fits, aligned, ⟨[wholeSpaceRegion], (system.withMemory _).regions, fun index bound => ?_⟩, ?_⟩
  · have address : (text.base + BitVec.ofNat 32 (index * 4)).toNat = text.base.toNat + index * 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index * 4 < 2 ^ 32)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨wholeSpaceExecutable _ (by omega), wholeSpaceExecutable _ ?_⟩
    rw [BitVec.toNat_add, address]
    simp
    omega
  · intro index bound
    rw [Nat.mul_comm index]
    exact loadedImageWords disjoint memory text member index bound

end Routines.BoundedVec
