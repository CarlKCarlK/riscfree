import Riscfree.RV32.Instructions
import Riscfree.RV32.CallContract

namespace Routines.BoundedVecPairNew

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def instructions : List (BitVec 32 × instruction) :=
  [ (0x00b52023, .STORE (0, reg 11, reg 10, 4))  --   0: sw a1, 0x0(a0)
  , (0x00c52223, .STORE (4, reg 12, reg 10, 4))  --   4: sw a2, 0x4(a0)
  , (0x00052423, .STORE (8, reg 0, reg 10, 4))  --   8: sw zero, 0x8(a0)
  , (0x00008067, .JALR (0, reg 1, reg 0))  --  12: ret
  ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table instructions [privilege, landingPad, misaRead, multiply]

def program : Program := { main := instructions }

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

def linkedImage : ExecutableImage :=
  ⟨0x8000165c, program, none, [⟨0x80000000, 0x381c⟩, ⟨0x8000381c, 0x5bf⟩]⟩

end Routines.BoundedVecPairNew
