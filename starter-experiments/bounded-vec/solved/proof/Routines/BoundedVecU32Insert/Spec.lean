import Riscfree.BoundedVec.Spec

namespace Routines.BoundedVecU32Insert

open Riscfree.RV32 BoundedVec

def Spec : OutcomeBehavior InsertArgs (BorrowedRawVec.InsertInput BorrowedRawVec.Word) :=
  insertBehavior 4 0x8000016c false WordAt u32Abi u32Result

end Routines.BoundedVecU32Insert
