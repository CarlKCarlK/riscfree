import Riscfree.FixedElf
import Routines.BoundedVecPairInsert
import Routines.BoundedVecPairNew
import Routines.BoundedVecU32Insert
import Routines.BoundedVecU32New

namespace Routines

open Riscfree

private def insertionHelpers : List String :=
  ["memmove",
   "_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove",
   "_RNvNtCsfdHVUBLYipf_4core9panicking9panic_fmt",
   "_RNvCs5WqGp7zLRnA_7___rustc17rust_begin_unwind"]

def registry : List FixedRoutine :=
  [ { symbol := "bounded_vec_pair_insert"
      image := BoundedVecPairInsert.linkedImage
      helperSymbols := insertionHelpers
      theoremName := ``BoundedVecPairInsert.sailCorrect
      statement := ``BoundedVecPairInsert.Spec
      decoding := ``BoundedVecPairInsert.programDecodes }
  , { symbol := "bounded_vec_pair_new"
      image := BoundedVecPairNew.linkedImage
      theoremName := ``BoundedVecPairNew.sailCorrect
      statement := ``BoundedVecPairNew.Spec
      decoding := ``BoundedVecPairNew.programDecodes }
  , { symbol := "bounded_vec_u32_insert"
      image := BoundedVecU32Insert.linkedImage
      helperSymbols := insertionHelpers
      theoremName := ``BoundedVecU32Insert.sailCorrect
      statement := ``BoundedVecU32Insert.Spec
      decoding := ``BoundedVecU32Insert.programDecodes }
  , { symbol := "bounded_vec_u32_new"
      image := BoundedVecU32New.linkedImage
      theoremName := ``BoundedVecU32New.sailCorrect
      statement := ``BoundedVecU32New.Spec
      decoding := ``BoundedVecU32New.programDecodes } ]

end Routines
