import Routines.BoundedVecPairInsert.Invalid
import Routines.BoundedVecPairInsert.Normal
import Routines.BoundedVec.InsertCoverage

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

set_option maxRecDepth 65536 in
private theorem disjoint : linkedImage.program.Disjoint linkedImage.entry := by
  change List.Pairwise _ images
  rw [imagesEq]
  decide

set_option maxRecDepth 65536 in
private theorem imageBounds : ∀ t ∈ images, 0x80000000 ≤ t.base.toNat ∧
    t.base.toNat + 4 * t.code.length ≤ 0x90000000 ∧ t.base.toNat % 4 = 0 := by
  rw [imagesEq]
  intro text member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · change 0x80000000 ≤ bodyBase.toNat ∧
      bodyBase.toNat + 4 * Memmove.body.length ≤ 0x90000000 ∧ bodyBase.toNat % 4 = 0
    rw [bodyLength]
    decide
  · decide
  · decide

private theorem reservationBounds : ∀ r ∈ linkedImage.reserved,
    0x80000000 ≤ r.start ∧ r.start + r.size ≤ 0x90000000 := by
  intro range member
  simp only [linkedImage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

private theorem covers : ∀ input, Spec.domain input →
    ∃ args resume sp machine, OutcomeAdmissible Spec linkedImage 64 args input resume sp machine :=
  insertionCoverage pairs true BoundedVec.pairAbi BoundedVec.pairResult
    BorrowedRawVec.Pair.key BorrowedRawVec.Pair.value (by
      intro frame base input
      exact ⟨((readXReg_succ (reg := 10)).mp (syncRead (index := 10) _ (by decide))),
      ((readXReg_succ (reg := 11)).mp (syncRead (index := 11) _ (by decide))),
      ((readXReg_succ (reg := 12)).mp (syncRead (index := 12) _ (by decide))),
      ((readXReg_succ (reg := 13)).mp (syncRead (index := 13) _ (by decide))),
      ((readXReg_succ (reg := 14)).mp (syncRead (index := 14) _ (by decide)))⟩)
    linkedImage 0x8000016c disjoint imageBounds reservationBounds rfl

private theorem correct : CorrectOutcomeCall Spec linkedImage handlerBase 64 := by
  intro args input resume sp m admissible
  have sameIndex := admissible.2.1.2.1
  have sameLength := admissible.2.1.2.2.2.1
  by_cases bad : BoundedVec.invalid args
  · have badInput : input.elements.length < input.index.toNat := by
      change args.length.toNat < args.index.toNat at bad
      rwa [sameLength, sameIndex] at bad
    have result : Spec.outcome args input = .trapped := if_pos badInput
    rw [result]
    obtain ⟨final, trace, post⟩ := invalidCall admissible bad
    exact ⟨_, final, trace, post⟩
  · have goodInput : ¬ input.elements.length < input.index.toNat := by
      change ¬ args.length.toNat < args.index.toNat at bad
      rwa [sameLength, sameIndex] at bad
    have result : Spec.outcome args input = .returned := if_neg goodInput
    rw [result]
    exact returningCall admissible bad

theorem sailCorrect : VerifiedOutcomeCall Spec linkedImage 0x8000016c 64 where
  budget := by decide
  boundedBudget := by decide
  designated := rfl
  trapFits := by decide
  trapListed := ⟨handlerImage, handlerMember, ⟨0, by decide⟩, by decide, by decide⟩
  correct := correct
  inhabited := ⟨⟨0, [], 0, ⟨0, 0⟩⟩, by change 0 ≤ 0 ∧ 8 * 0 < 2 ^ 31; decide⟩
  coverage := covers

end Routines.BoundedVecPairInsert
