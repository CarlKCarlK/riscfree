import Routines.BoundedVecPairNew.Spec
import Routines.BoundedVecPairNew.Code
import Routines.BoundedVec.NewCoverage

namespace Routines.BoundedVecPairNew

open Riscfree.RV32 BorrowedRawVec

theorem sailCorrect : VerifiedCall Spec linkedImage 0 where
  budget := by decide
  boundedBudget := by decide
  correct := BoundedVecNew.correct 8 pairAt linkedImage.entry (by decide) (by decide)
  inhabited := ⟨0, by change 8 * 0 < 2 ^ 31; decide⟩
  coverage := BoundedVecNew.covers 8 pairAt linkedImage.entry (by decide) (by decide) (by decide)

end Routines.BoundedVecPairNew
