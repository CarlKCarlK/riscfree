import Riscfree.RV32.Decode

/-!
# Linked code of `add_wrapping_u32`

Drafted by `just draft-table add_wrapping_u32` from the linked QEMU ELF.
`just prove` checks that these words are exactly the linked bytes, and
`linkedWordsDecode` below checks, in Lean's kernel, that Sail decodes each word
to the instruction written next to it. Neither check trusts the drafting
script or a disassembler.
-/

namespace Routines.AddWrapping

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- Each word is a little-endian instruction from the linked symbol, with the
-- Sail AST its decoder returns.
def instructions : List (BitVec 32 × instruction) :=
  [ (0x00a58533, .RTYPE (reg 10, reg 11, reg 10, .ADD))  -- add a0, a1, a0
  , (0x00008067, .JALR (0, reg 1, reg 0))                -- ret
  ]

theorem linkedWordsDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ∀ entry ∈ instructions, ext_decode entry.1 state = .ok entry.2 state := by
  decode_table instructions [privilege, landingPad]

end Routines.AddWrapping
