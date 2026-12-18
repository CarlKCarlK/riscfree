import Routines.Popcount128.Code

namespace Routines.SecondImage

/-- A second named image for testing composition digests and instruction roots.
The fixture registry is tested without an ELF. -/
def linkedImage : Riscfree.RV32.ExecutableImage :=
  { Popcount128.linkedImage with entry := Popcount128.linkedImage.entry + 4 }

theorem programDecodes : Riscfree.RV32.ProgramDecodes linkedImage.program :=
  Popcount128.programDecodes

end Routines.SecondImage
