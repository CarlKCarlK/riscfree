import Helpers.Memmove.Code

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Tables.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

-- The body is position-independent. The linker places the two-word
-- trampoline `memmove` at some distance from the body and binds its
-- `R_RISCV_CALL_PLT` relocation by choosing both immediates of
-- `auipc t1, hi; jr lo(t1)`, so the trampoline is a function of `(hi, lo)`.

/-- The encoding of `auipc t1, hi`. -/
def shimUpperWord (hi : BitVec 20) : BitVec 32 := hi ++ (0x317 : BitVec 12)

/-- The encoding of `jr lo(t1)`. -/
def shimJumpWord (lo : BitVec 12) : BitVec 32 := lo ++ (0x30067 : BitVec 20)

/-- `auipc t1, hi; jr lo(t1)`: the tail call from `memmove` to the body. -/
def shimAt (hi : BitVec 20) (lo : BitVec 12) : List (BitVec 32 × instruction) :=
  [ (shimUpperWord hi, .UTYPE (hi, reg 6, .AUIPC))
  , (shimJumpWord lo, .JALR (lo, reg 6, reg 0))
  ]

/-- The byte distance from the trampoline's entry to its jump target. -/
def shimTarget (hi : BitVec 20) (lo : BitVec 12) : BitVec 32 := (hi ++ 0#12) + lo.signExtend 32

end Riscfree.Helpers.Memmove
