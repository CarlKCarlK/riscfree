import Routines.BoundedVecPairInsert.Code
import Routines.BoundedVec.Panic
import Routines.BoundedVec.Memory
import Riscfree.RV32.Memmove.Call

/-!
# The linked images of the u32 insertion

The routine, the memmove shim and body, `panic_fmt`, and the panic handler,
at their checked addresses, with the facts each execution segment needs:
membership in the program's images, the reserved load range, and the final
link-writing calls.
-/

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

abbrev entryBase : Word := 0x80001590
abbrev shimBase : Word := 0x8000343c
abbrev bodyBase : Word := 0x80003444

def mainImage : LinkedImage := ⟨entryBase, instructions⟩

abbrev images : List LinkedImage := linkedImage.program.images linkedImage.entry

theorem imagesEq : images =
    [mainImage, Memmove.shimText shimBase shimOffset, Memmove.text bodyBase, panicImage,
      handlerImage] := rfl

theorem mainMember : mainImage ∈ images := by rw [imagesEq]; simp
theorem shimMember : Memmove.shimText shimBase shimOffset ∈ images := by rw [imagesEq]; simp
theorem bodyMember : Memmove.text bodyBase ∈ images := by rw [imagesEq]; simp
theorem panicMember : panicImage ∈ images := by rw [imagesEq]; simp
theorem handlerMember : handlerImage ∈ images := by rw [imagesEq]; simp

theorem instructionsLength : instructions.length = 51 := rfl

/-- Every image lies in the first reserved load range. -/
theorem reservedOf (text : LinkedImage) (low : 0x80000000 ≤ text.base.toNat)
    (high : text.base.toNat + 4 * text.code.length ≤ 0x8000381c) : ReservedText linkedImage text :=
  ⟨⟨0x80000000, 0x381c⟩, by simp [linkedImage], fun _ first last =>
    ⟨by decide, by dsimp only; omega, by dsimp only; omega⟩⟩

theorem mainReserved : ReservedText linkedImage mainImage :=
  reservedOf _ (by decide) (by simp only [mainImage, instructionsLength]; decide)

theorem shimReserved : ReservedText linkedImage (Memmove.shimText shimBase shimOffset) :=
  reservedOf _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem bodyLength : Memmove.body.length = 246 := rfl

theorem bodyReserved : ReservedText linkedImage (Memmove.text bodyBase) :=
  reservedOf _ (by decide) (by
    rw [show (Memmove.text bodyBase).code = Memmove.body from rfl, bodyLength]; decide)

theorem panicReserved : ReservedText linkedImage panicImage :=
  reservedOf _ (by decide) (by decide)

theorem mainUncompressed : ∀ word ∈ instructions, isRVC (word.1.extractLsb' 0 16) = false := by
  decide

theorem shimUncompressed : ∀ word ∈ memmoveShim, isRVC (word.1.extractLsb' 0 16) = false := by
  rw [memmoveShimWords]; decide

set_option maxRecDepth 100000 in
theorem bodyUncompressed : ∀ word ∈ Memmove.body, isRVC (word.1.extractLsb' 0 16) = false := by
  decide

/-- The final link-writing calls: the routine's call to `panic_fmt` and
`panic_fmt`'s call to the handler. -/
theorem finalLinks : finalLinkAddresses images = [entryBase + 200, panicBase + 52] := by
  rw [imagesEq]; decide

end Routines.BoundedVecPairInsert
