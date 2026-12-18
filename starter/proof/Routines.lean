import Riscfree.Composition
import Riscfree.FixedElf
import Routines.Popcount128

/-! Each entry names the exact image, decoding, behavioral specification
and kernel-checked call certificate for a linked export. -/

namespace Routines

open Riscfree

def registry : List FixedRoutine :=
  [ { symbol := "popcount128"
      image := Popcount128.linkedImage
      theoremName := ``Popcount128.popcount128SailCorrect
      statement := ``Popcount128.Spec
      decoding := ``Popcount128.programDecodes } ]

def compositions : List CompositionStatement := []

end Routines
