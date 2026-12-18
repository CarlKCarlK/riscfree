import Riscfree.Composition
import Riscfree.FixedElf
import Routines.Popcount128
import Routines.SecondImage.Code

namespace Routines

open Riscfree

/-- Test registry for composition digests and axiom coverage in a private
copy of the built library. Only Popcount128 is a real compiled export. -/
def registry : List FixedRoutine :=
  [ { symbol := "popcount128"
      image := Popcount128.linkedImage
      theoremName := ``Popcount128.popcount128SailCorrect
      statement := ``Popcount128.Spec
      decoding := ``Popcount128.programDecodes },
    { symbol := "second_fixture"
      image := SecondImage.linkedImage
      theoremName := ``SecondImage.programDecodes
      statement := ``Popcount128.Spec
      decoding := ``SecondImage.programDecodes } ]

def compositions : List CompositionStatement := []

end Routines
