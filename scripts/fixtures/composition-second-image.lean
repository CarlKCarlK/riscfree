import Routines.Popcount128.Code
import Routines.Popcount128.Spec

namespace Routines.SecondImage

/-- A second named image for testing composition digests and instruction roots.
The fixture registry is tested without an ELF. -/
def linkedImage : Riscfree.RV32.ExecutableImage :=
  { Popcount128.linkedImage with entry := Popcount128.linkedImage.entry + 4 }

/-- Give the synthetic routine its own name so a statement can use its image
without using its specification. -/
def Spec := Popcount128.Spec

theorem programDecodes : Riscfree.RV32.ProgramDecodes linkedImage.program :=
  Popcount128.programDecodes

end Routines.SecondImage
