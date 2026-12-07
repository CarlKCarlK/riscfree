import Helpers.Memmove.Call
import Riscfree.RV32.DecodeFast

/-!
# A synthetic caller of the pinned `memmove`

Experiment only, for measuring what one call site costs (compiler-helper
step 5). Not a starter routine, not registered, and outside every export.

`move_words(dst, src, count)` from
`experiments/riscfree-compiler-helpers/fixtures/memmove-caller.rs`, linked
with the pinned toolchain (`scripts/check-helper-resolver.sh`): it saves
`ra`, calls `memmove` through the linked trampoline, restores `ra` and
returns `dst`. The trampoline sits `0x1c` bytes after the caller and the
body `0x294` bytes after it.
-/

namespace HelperExperiments.MoveWords

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.Helpers

/-- The seven words of `move_words`, as linked. -/
def caller : Code :=
  [ (0xff010113, .ITYPE (0xff0, reg 2, reg 2, .ADDI))  --  0: addi sp, sp, -0x10
  , (0x00112623, .STORE (12, reg 1, reg 2, 4))  --  4: sw ra, 0xc(sp)
  , (0x00000097, .UTYPE (0, reg 1, .AUIPC))  --  8: auipc ra, 0x0
  , (0x014080e7, .JALR (20, reg 1, reg 1))  -- 12: jalr 0x14(ra) <memmove>
  , (0x00c12083, .LOAD (12, reg 2, reg 1, false, 4))  -- 16: lw ra, 0xc(sp)
  , (0x01010113, .ITYPE (16, reg 2, reg 2, .ADDI))  -- 20: addi sp, sp, 0x10
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- 24: ret
  ]

theorem callerDecodes : TableDecodes caller := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast caller [privilege, landingPad, misaRead, multiply]

/-- The trampoline's immediates in this link. -/
abbrev hi : BitVec 20 := 0
abbrev lo : BitVec 12 := 0x278

/-- The caller, the trampoline at `+0x1c` and the body at `+0x294`. -/
def program : Program := ⟨caller, [⟨0x1c, Memmove.shimAt hi lo⟩, ⟨0x294, Memmove.body⟩]⟩

end HelperExperiments.MoveWords
