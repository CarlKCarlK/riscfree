import Riscfree.FixedElf
import Routines.Popcount128

namespace Routines

-- Register the linked certificate here after proving the approved behavior.
def registry : List Riscfree.FixedRoutine :=
  [ { symbol := "popcount128"
      image := Popcount128.linkedImage
      theoremName := ``Popcount128.popcount128SailCorrect
      statement := ``Popcount128.Spec
      decoding := ``Popcount128.programDecodes } ]

end Routines
