import Riscfree.BoundedVec.Spec

namespace Routines.BoundedVecU32New

open Riscfree.RV32 BorrowedRawVec

def Spec : Behavior Storage Word := BoundedVec.newBehavior 4 WordAt

end Routines.BoundedVecU32New
