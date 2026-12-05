import Routines.BoundedVecU32New.Spec
import Routines.BoundedVecU32New.Code
import Routines.BoundedVec.NewCoverage

namespace Routines.BoundedVecU32New

open Riscfree.RV32 BorrowedRawVec

theorem sailCorrect : VerifiedCall Spec linkedImage 0 where
  budget := by decide
  boundedBudget := by decide
  correct := BoundedVecNew.correct 4 WordAt linkedImage.entry (by decide) (by decide)
  inhabited := ⟨0, by change 4 * 0 < 2 ^ 31; decide⟩
  coverage := BoundedVecNew.covers 4 WordAt linkedImage.entry (by decide) (by decide) (by decide)

end Routines.BoundedVecU32New
