import Riscfree.RV32.Multiply
import Riscfree.RV32.Divide
import Riscfree.RV32.Tests.Harness

/-!
# Instruction tests for the M extension's high multiplies, divides, and remainders

Each test runs one instruction `op a0, a1, a2` and then `ret` on a concrete
machine (see `Riscfree.RV32.Tests.Harness`), and states the value written to
`a0` as a literal. The literals were computed outside Lean, directly from the
RISC-V ISA manual's definitions (floor-shifted products, quotients rounded
toward zero, and the manual's division-by-zero and overflow table), so the
tests check the value definitions as well as the steps.

The cases include operands on which `mulh`, `mulhsu`, and `mulhu` differ,
truncation toward zero, division by zero for all four divide and remainder
instructions, and the signed overflow `-2^31 / -1`.
-/

namespace Riscfree.RV32.Tests.MulDiv

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Witness Riscfree.RV32.Tests

-- mulh a0, a1, a2
def mulhEntry : BitVec 32 × instruction :=
  (0x02c59533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem mulhDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c59533 state = .ok (.MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed })) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem mulhDecodes : Decodes mulhEntry := fun state privilege landingPad misaRead =>
  mulhDecode state privilege landingPad misaRead (by decide)

-- (-1) * (-1) = 1: upper word 0
theorem mulhAllOnesStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base mulhEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode mulhEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok mulhEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0000, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  Step.mulh fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhAllOnes : run 2 (machineOf mulhEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf mulhEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0000, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x0000_0000, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
    mulhDecodes (by decide) mulhAllOnesStep rfl

-- (-2^31) * (-2^31) = 2^62
theorem mulhIntMinStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok (.F_Base mulhEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)))
    (decoded : ext_decode mulhEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok mulhEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  Step.mulh fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhIntMin : run 2 (machineOf mulhEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf mulhEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
    mulhDecodes (by decide) mulhIntMinStep rfl

-- a positive times a negative operand
theorem mulhMixedStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) =
      .ok (.F_Base mulhEntry.1) (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)))
    (decoded : ext_decode mulhEntry.1 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) =
      .ok mulhEntry.2 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffeb_4992, a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) :=
  Step.mulh fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhMixed : run 2 (machineOf mulhEntry [] ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) =
    some (sync codeBase (machineOf mulhEntry [] ({ a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffeb_4992, a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffeb_4992, a1 := 0x1234_5678, a2 := 0xfedc_ba98 } : Regs))
    mulhDecodes (by decide) mulhMixedStep rfl

-- mulhsu a0, a1, a2
def mulhsuEntry : BitVec 32 × instruction :=
  (0x02c5a533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem mulhsuDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5a533 state = .ok (.MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned })) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem mulhsuDecodes : Decodes mulhsuEntry := fun state privilege landingPad misaRead =>
  mulhsuDecode state privilege landingPad misaRead (by decide)

-- (-1) * (2^32 - 1): upper word -1
theorem mulhsuAllOnesStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base mulhsuEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode mulhsuEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok mulhsuEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_ffff, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  Step.mulhsu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhsuAllOnes : run 2 (machineOf mulhsuEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf mulhsuEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_ffff, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_ffff, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
    mulhsuDecodes (by decide) mulhsuAllOnesStep rfl

-- (-2^31) * 2^31 = -2^62
theorem mulhsuIntMinStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok (.F_Base mulhsuEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)))
    (decoded : ext_decode mulhsuEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok mulhsuEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  Step.mulhsu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhsuIntMin : run 2 (machineOf mulhsuEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf mulhsuEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
    mulhsuDecodes (by decide) mulhsuIntMinStep rfl

-- mulhu a0, a1, a2
def mulhuEntry : BitVec 32 × instruction :=
  (0x02c5b533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem mulhuDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5b533 state = .ok (.MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem mulhuDecodes : Decodes mulhuEntry := fun state privilege landingPad misaRead =>
  mulhuDecode state privilege landingPad misaRead (by decide)

-- (2^32 - 1)^2 = 2^64 - 2^33 + 1: upper word 2^32 - 2
theorem mulhuAllOnesStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base mulhuEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode mulhuEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      .ok mulhuEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_fffe, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  Step.mulhu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhuAllOnes : run 2 (machineOf mulhuEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf mulhuEntry [] ({ a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_fffe, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_fffe, a1 := 0xffff_ffff, a2 := 0xffff_ffff } : Regs))
    mulhuDecodes (by decide) mulhuAllOnesStep rfl

-- 2^31 * 2^31 = 2^62
theorem mulhuIntMinStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok (.F_Base mulhuEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)))
    (decoded : ext_decode mulhuEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      .ok mulhuEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  Step.mulhu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem mulhuIntMin : run 2 (machineOf mulhuEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf mulhuEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
    mulhuDecodes (by decide) mulhuIntMinStep rfl

-- div a0, a1, a2
def divEntry : BitVec 32 × instruction :=
  (0x02c5c533, .DIV (reg 12, reg 11, reg 10, false))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem divDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5c533 state = .ok (.DIV (reg 12, reg 11, reg 10, false)) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem divDecodes : Decodes divEntry := fun state privilege landingPad misaRead =>
  divDecode state privilege landingPad misaRead (by decide)

-- -7 / 2 rounds toward zero to -3
theorem divTruncateStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok (.F_Base divEntry.1) (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)))
    (decoded : ext_decode divEntry.1 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok divEntry.2 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_fffd, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  Step.div fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divTruncate : run 2 (machineOf divEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
    some (sync codeBase (machineOf divEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_fffd, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_fffd, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
    divDecodes (by decide) divTruncateStep rfl

-- 7 / -2 = -3
theorem divNegativeDivisorStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      .ok (.F_Base divEntry.1) (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)))
    (decoded : ext_decode divEntry.1 (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      .ok divEntry.2 (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_fffd, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) :=
  Step.div fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divNegativeDivisor : run 2 (machineOf divEntry [] ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
    some (sync codeBase (machineOf divEntry [] ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_fffd, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_fffd, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))
    divDecodes (by decide) divNegativeDivisorStep rfl

-- division by zero gives -1
theorem divByZeroStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok (.F_Base divEntry.1) (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)))
    (decoded : ext_decode divEntry.1 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok divEntry.2 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  Step.div fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divByZero : run 2 (machineOf divEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
    some (sync codeBase (machineOf divEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
    divDecodes (by decide) divByZeroStep rfl

-- -2^31 / -1 overflows to -2^31
theorem divOverflowStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base divEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode divEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok divEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  Step.div fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divOverflow : run 2 (machineOf divEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf divEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
    divDecodes (by decide) divOverflowStep rfl

-- divu a0, a1, a2
def divuEntry : BitVec 32 × instruction :=
  (0x02c5d533, .DIV (reg 12, reg 11, reg 10, true))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem divuDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5d533 state = .ok (.DIV (reg 12, reg 11, reg 10, true)) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem divuDecodes : Decodes divuEntry := fun state privilege landingPad misaRead =>
  divuDecode state privilege landingPad misaRead (by decide)

-- unsigned (2^32 - 7) / 2
theorem divuLargeStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok (.F_Base divuEntry.1) (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)))
    (decoded : ext_decode divuEntry.1 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok divuEntry.2 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x7fff_fffc, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  Step.divu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divuLarge : run 2 (machineOf divuEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
    some (sync codeBase (machineOf divuEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x7fff_fffc, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x7fff_fffc, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
    divuDecodes (by decide) divuLargeStep rfl

-- division by zero gives 2^32 - 1
theorem divuByZeroStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok (.F_Base divuEntry.1) (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)))
    (decoded : ext_decode divuEntry.1 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok divuEntry.2 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  Step.divu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divuByZero : run 2 (machineOf divuEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
    some (sync codeBase (machineOf divuEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_ffff, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
    divuDecodes (by decide) divuByZeroStep rfl

-- unsigned: 2^31 / (2^32 - 1) = 0
theorem divuOverflowOperandsStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base divuEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode divuEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok divuEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  Step.divu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem divuOverflowOperands : run 2 (machineOf divuEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf divuEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
    divuDecodes (by decide) divuOverflowOperandsStep rfl

-- rem a0, a1, a2
def remEntry : BitVec 32 × instruction :=
  (0x02c5e533, .REM (reg 12, reg 11, reg 10, false))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem remDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5e533 state = .ok (.REM (reg 12, reg 11, reg 10, false)) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem remDecodes : Decodes remEntry := fun state privilege landingPad misaRead =>
  remDecode state privilege landingPad misaRead (by decide)

-- -7 rem 2 = -1, the sign of the dividend
theorem remTruncateStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok (.F_Base remEntry.1) (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)))
    (decoded : ext_decode remEntry.1 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok remEntry.2 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_ffff, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  Step.rem fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remTruncate : run 2 (machineOf remEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
    some (sync codeBase (machineOf remEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_ffff, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0xffff_ffff, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
    remDecodes (by decide) remTruncateStep rfl

-- 7 rem -2 = 1
theorem remNegativeDivisorStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      .ok (.F_Base remEntry.1) (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)))
    (decoded : ext_decode remEntry.1 (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      .ok remEntry.2 (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0001, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) :=
  Step.rem fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remNegativeDivisor : run 2 (machineOf remEntry [] ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) =
    some (sync codeBase (machineOf remEntry [] ({ a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0001, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x0000_0001, a1 := 0x0000_0007, a2 := 0xffff_fffe } : Regs))
    remDecodes (by decide) remNegativeDivisorStep rfl

-- remainder by zero gives the dividend
theorem remByZeroStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok (.F_Base remEntry.1) (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)))
    (decoded : ext_decode remEntry.1 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok remEntry.2 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  Step.rem fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remByZero : run 2 (machineOf remEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
    some (sync codeBase (machineOf remEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
    remDecodes (by decide) remByZeroStep rfl

-- -2^31 rem -1 = 0
theorem remOverflowStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base remEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode remEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok remEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  Step.rem fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remOverflow : run 2 (machineOf remEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf remEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x0000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
    remDecodes (by decide) remOverflowStep rfl

-- remu a0, a1, a2
def remuEntry : BitVec 32 × instruction :=
  (0x02c5f533, .REM (reg 12, reg 11, reg 10, true))

-- Sail decodes the M extension only when `misa.M` is set. As in the routine
-- proofs' `linkedWordsDecode`, the decoding is proved for any such `misa`.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem remuDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ext_decode 0x02c5f533 state = .ok (.REM (reg 12, reg 11, reg 10, true)) state := by
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad, misaRead, multiply]

theorem remuDecodes : Decodes remuEntry := fun state privilege landingPad misaRead =>
  remuDecode state privilege landingPad misaRead (by decide)

-- unsigned (2^32 - 7) mod 2
theorem remuLargeStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok (.F_Base remuEntry.1) (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)))
    (decoded : ext_decode remuEntry.1 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      .ok remuEntry.2 (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0001, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  Step.remu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remuLarge : run 2 (machineOf remuEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) =
    some (sync codeBase (machineOf remuEntry [] ({ a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0001, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x0000_0001, a1 := 0xffff_fff9, a2 := 0x0000_0002 } : Regs))
    remuDecodes (by decide) remuLargeStep rfl

-- remainder by zero gives the dividend
theorem remuByZeroStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok (.F_Base remuEntry.1) (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)))
    (decoded : ext_decode remuEntry.1 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      .ok remuEntry.2 (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  Step.remu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remuByZero : run 2 (machineOf remuEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) =
    some (sync codeBase (machineOf remuEntry [] ({ a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x1234_5678, a1 := 0x1234_5678, a2 := 0x0000_0000 } : Regs))
    remuDecodes (by decide) remuByZeroStep rfl

-- unsigned: 2^31 mod (2^32 - 1) = 2^31
theorem remuOverflowOperandsStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base remuEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode remuEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      .ok remuEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  Step.remu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
    (by advance [viewPc])

theorem remuOverflowOperands : run 2 (machineOf remuEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf remuEntry [] ({ a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := ({ pc := 4, a0 := 0x8000_0000, a1 := 0x8000_0000, a2 := 0xffff_ffff } : Regs))
    remuDecodes (by decide) remuOverflowOperandsStep rfl

end Riscfree.RV32.Tests.MulDiv
