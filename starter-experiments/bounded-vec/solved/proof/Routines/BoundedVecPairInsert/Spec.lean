import Riscfree.BoundedVec.Spec

namespace Routines.BoundedVecPairInsert

open Riscfree.RV32 BoundedVec

def Spec : OutcomeBehavior InsertArgs (BorrowedRawVec.InsertInput BorrowedRawVec.Pair) :=
  insertBehavior 8 0x8000016c true BorrowedRawVec.pairAt pairAbi pairResult

end Routines.BoundedVecPairInsert
