import Riscfree.RV32.Instructions
import Riscfree.RV32.CallContract
import Riscfree.RV32.OutcomeCall
import Riscfree.RV32.Memmove.Tables

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-! Linked helpers shared by both insertion images: the memmove shim, the
panic path, and the canonical trap. -/

/-- `core::panicking::panic_fmt` at `0x80002cc8`. -/
def panicFmt : List (BitVec 32 × instruction) :=
  [ (0xfe010113, .ITYPE (0xfe0, reg 2, reg 2, .ADDI))  --   0: addi sp, sp, -0x20
  , (0x00112e23, .STORE (28, reg 1, reg 2, 4))  --   4: sw ra, 0x1c(sp)
  , (0x00812c23, .STORE (24, reg 8, reg 2, 4))  --   8: sw s0, 0x18(sp)
  , (0x02010413, .ITYPE (32, reg 2, reg 8, .ADDI))  --  12: addi s0, sp, 0x20
  , (0x00b12423, .STORE (8, reg 11, reg 2, 4))  --  16: sw a1, 0x8(sp)
  , (0x00a12223, .STORE (4, reg 10, reg 2, 4))  --  20: sw a0, 0x4(sp)
  , (0x00410513, .ITYPE (4, reg 2, reg 10, .ADDI))  --  24: addi a0, sp, 0x4
  , (0x00100593, .ITYPE (1, reg 0, reg 11, .ADDI))  --  28: li a1, 0x1
  , (0x00a12623, .STORE (12, reg 10, reg 2, 4))  --  32: sw a0, 0xc(sp)
  , (0x00c12823, .STORE (16, reg 12, reg 2, 4))  --  36: sw a2, 0x10(sp)
  , (0x00b11a23, .STORE (20, reg 11, reg 2, 2))  --  40: sh a1, 0x14(sp)
  , (0x00c10513, .ITYPE (12, reg 2, reg 10, .ADDI))  --  44: addi a0, sp, 0xc
  , (0xffffd097, .UTYPE (0xffffd, reg 1, .AUIPC))  --  48: auipc ra, 0xffffd
  , (0x474080e7, .JALR (0x474, reg 1, reg 1))  --  52: jalr 0x474(ra) <_RNvCs5WqGp7zLRnA_7___rustc17rust_begin_unwind>
  ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem panicFmtDecodes : TableDecodes panicFmt := by
  intro state privilege landingPad misa misaRead multiply
  decode_table panicFmt [privilege, landingPad, misaRead, multiply]

/-- The panic handler at `0x8000016c`: two canonical trap words. -/
def handler : List (BitVec 32 × instruction) :=
  [ (0xc0001073, .ILLEGAL 0xc0001073)  --   0: unimp
  , (0xc0001073, .ILLEGAL 0xc0001073)  --   4: unimp
  ]

theorem handlerDecodes : TrapTableDecodes handler := by
  intro state _ _ _ _ _ entry member
  simp only [handler, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact Or.inl rfl

/-- The jump immediate of the linked `memmove` shim at `0x80003cf4`: the body
is at `0x80003788`. -/
abbrev shimOffset : BitVec 12 := 0xa94

def memmoveShim : List (BitVec 32 × instruction) := Memmove.shimAt shimOffset

/-- The drafted words of the linked shim. -/
def memmoveShimTable : List (BitVec 32 × instruction) :=
  [ (0x00000317, .UTYPE (0, reg 6, .AUIPC))  --   0: auipc t1, 0x0
  , (0xa9430067, .JALR (0xa94, reg 6, reg 0))  --   4: jr -0x56c(t1) <_RNvNtCs1UerrGeIbBO_17compiler_builtins3mem7memmove>
  ]

theorem memmoveShimWords : memmoveShim = memmoveShimTable := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem memmoveShimTableDecodes : TableDecodes memmoveShimTable := by
  intro state privilege landingPad misa misaRead multiply
  decode_table memmoveShimTable [privilege, landingPad, misaRead, multiply]

theorem memmoveShimDecodes : TableDecodes memmoveShim :=
  memmoveShimWords ▸ memmoveShimTableDecodes

end Routines.BoundedVec
