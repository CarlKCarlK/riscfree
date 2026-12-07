import Riscfree.BoundedVec.Spec

namespace Routines.BoundedVecPairNew

open Riscfree.RV32 BorrowedRawVec

def Spec : Behavior Storage Word := BoundedVec.newBehavior 8 pairAt

end Routines.BoundedVecPairNew
