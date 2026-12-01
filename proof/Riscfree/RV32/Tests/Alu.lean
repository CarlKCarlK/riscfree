import Riscfree.RV32.Compare
import Riscfree.RV32.Logic
import Riscfree.RV32.Shift
import Riscfree.RV32.Tests.Harness

/-!
# End-to-end tests for OR, ORI, the shifts, SLT, and SLTI

Each test runs one instruction and `ret` through the whole Sail loop on a
concrete witness machine (see `Riscfree.RV32.Tests.Harness`). The registers are
`a0` (`rd`), `a1` (`rs1`), and `a2` (`rs2`). The cases cover the RISC-V corner
cases: register shifts use only the low five bits of `rs2`, `sra`/`srai` fill
with the sign bit while `srl` fills with zeros, and signed comparisons differ
from unsigned ones when the sign bits differ.
-/

namespace Riscfree.RV32.Tests.Alu

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Witness Riscfree.RV32.Tests

-- or a0, a1, a2
def orEntry : BitVec 32 × instruction := (0x00c5e533, .RTYPE (reg 12, reg 11, reg 10, .OR))

theorem orDecodes : Decodes orEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem orStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) =
      .ok (.F_Base orEntry.1) (sync codeBase frame ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)))
    (decoded : ext_decode orEntry.1 (sync codeBase frame ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) =
      .ok orEntry.2 (sync codeBase frame ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xf0f0_0f0f, a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) :=
  Step.or fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem orRuns : run 2 (machineOf orEntry [] ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) =
    some (sync codeBase (machineOf orEntry [] ({ a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xf0f0_0f0f, a1 := 0xf0f0_0000, a2 := 0x0000_0f0f } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xf0f0_0f0f, a1 := 0xf0f0_0000, a2 := 0x0000_0f0f }) orDecodes (by decide) orStep rfl

-- ori a0, a1, 0xf0
def oriEntry : BitVec 32 × instruction := (0x0f05e513, .ITYPE (0x0f0, reg 11, reg 10, .ORI))

theorem oriDecodes : Decodes oriEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem oriStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x1200_0000 } : Regs)) =
      .ok (.F_Base oriEntry.1) (sync codeBase frame ({ a1 := 0x1200_0000 } : Regs)))
    (decoded : ext_decode oriEntry.1 (sync codeBase frame ({ a1 := 0x1200_0000 } : Regs)) =
      .ok oriEntry.2 (sync codeBase frame ({ a1 := 0x1200_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x1200_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x1200_00f0, a1 := 0x1200_0000 } : Regs)) :=
  Step.ori fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem oriRuns : run 2 (machineOf oriEntry [] ({ a1 := 0x1200_0000 } : Regs)) =
    some (sync codeBase (machineOf oriEntry [] ({ a1 := 0x1200_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x1200_00f0, a1 := 0x1200_0000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x1200_00f0, a1 := 0x1200_0000 }) oriDecodes (by decide) oriStep rfl

-- ori a0, a1, -16: the immediate is sign-extended
def oriNegativeEntry : BitVec 32 × instruction := (0xff05e513, .ITYPE (0xff0, reg 11, reg 10, .ORI))

theorem oriNegativeDecodes : Decodes oriNegativeEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem oriNegativeStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x0000_0005 } : Regs)) =
      .ok (.F_Base oriNegativeEntry.1) (sync codeBase frame ({ a1 := 0x0000_0005 } : Regs)))
    (decoded : ext_decode oriNegativeEntry.1 (sync codeBase frame ({ a1 := 0x0000_0005 } : Regs)) =
      .ok oriNegativeEntry.2 (sync codeBase frame ({ a1 := 0x0000_0005 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x0000_0005 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_fff5, a1 := 0x0000_0005 } : Regs)) :=
  Step.ori fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem oriNegativeRuns : run 2 (machineOf oriNegativeEntry [] ({ a1 := 0x0000_0005 } : Regs)) =
    some (sync codeBase (machineOf oriNegativeEntry [] ({ a1 := 0x0000_0005 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_fff5, a1 := 0x0000_0005 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_fff5, a1 := 0x0000_0005 }) oriNegativeDecodes (by decide) oriNegativeStep rfl

-- sll a0, a1, a2 with a2 = 33: only the low five bits (1) count
def sllEntry : BitVec 32 × instruction := (0x00c59533, .RTYPE (reg 12, reg 11, reg 10, .SLL))

theorem sllDecodes : Decodes sllEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sllStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x0000_0001, a2 := 33 } : Regs)) =
      .ok (.F_Base sllEntry.1) (sync codeBase frame ({ a1 := 0x0000_0001, a2 := 33 } : Regs)))
    (decoded : ext_decode sllEntry.1 (sync codeBase frame ({ a1 := 0x0000_0001, a2 := 33 } : Regs)) =
      .ok sllEntry.2 (sync codeBase frame ({ a1 := 0x0000_0001, a2 := 33 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x0000_0001, a2 := 33 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0002, a1 := 0x0000_0001, a2 := 33 } : Regs)) :=
  Step.sll fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sllRuns : run 2 (machineOf sllEntry [] ({ a1 := 0x0000_0001, a2 := 33 } : Regs)) =
    some (sync codeBase (machineOf sllEntry [] ({ a1 := 0x0000_0001, a2 := 33 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0002, a1 := 0x0000_0001, a2 := 33 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_0002, a1 := 0x0000_0001, a2 := 33 }) sllDecodes (by decide) sllStep rfl

-- sll a0, a1, a2 with a2 = 0xffffffe1: the low five bits are 1
def sllHighEntry : BitVec 32 × instruction := (0x00c59533, .RTYPE (reg 12, reg 11, reg 10, .SLL))

theorem sllHighDecodes : Decodes sllHighEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sllHighStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) =
      .ok (.F_Base sllHighEntry.1) (sync codeBase frame ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)))
    (decoded : ext_decode sllHighEntry.1 (sync codeBase frame ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) =
      .ok sllHighEntry.2 (sync codeBase frame ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0000_0002, a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) :=
  Step.sll fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sllHighRuns : run 2 (machineOf sllHighEntry [] ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) =
    some (sync codeBase (machineOf sllHighEntry [] ({ a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0000_0002, a1 := 0x8000_0001, a2 := 0xffff_ffe1 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_0002, a1 := 0x8000_0001, a2 := 0xffff_ffe1 }) sllHighDecodes (by decide) sllHighStep rfl

-- srl a0, a1, a2 with a2 = 33: shift by 1, zero fill
def srlEntry : BitVec 32 × instruction := (0x00c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRL))

theorem srlDecodes : Decodes srlEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem srlStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      .ok (.F_Base srlEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)))
    (decoded : ext_decode srlEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      .ok srlEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 33 } : Regs)) :=
  Step.srl fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem srlRuns : run 2 (machineOf srlEntry [] ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
    some (sync codeBase (machineOf srlEntry [] ({ a1 := 0x8000_0000, a2 := 33 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 33 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x4000_0000, a1 := 0x8000_0000, a2 := 33 }) srlDecodes (by decide) srlStep rfl

-- srl a0, a1, a2 with a2 = 0xffffffe4: shift by 4, zero fill
def srlHighEntry : BitVec 32 × instruction := (0x00c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRL))

theorem srlHighDecodes : Decodes srlHighEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem srlHighStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      .ok (.F_Base srlHighEntry.1) (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)))
    (decoded : ext_decode srlHighEntry.1 (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      .ok srlHighEntry.2 (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0f00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) :=
  Step.srl fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem srlHighRuns : run 2 (machineOf srlHighEntry [] ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
    some (sync codeBase (machineOf srlHighEntry [] ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0f00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0f00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 }) srlHighDecodes (by decide) srlHighStep rfl

-- sra a0, a1, a2 with a2 = 33: shift by 1, sign fill (compare `srl`)
def sraEntry : BitVec 32 × instruction := (0x40c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRA))

theorem sraDecodes : Decodes sraEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      .ok (.F_Base sraEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)))
    (decoded : ext_decode sraEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      .ok sraEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 33 } : Regs)) :=
  Step.sra fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraRuns : run 2 (machineOf sraEntry [] ({ a1 := 0x8000_0000, a2 := 33 } : Regs)) =
    some (sync codeBase (machineOf sraEntry [] ({ a1 := 0x8000_0000, a2 := 33 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 33 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xc000_0000, a1 := 0x8000_0000, a2 := 33 }) sraDecodes (by decide) sraStep rfl

-- sra a0, a1, a2 with a2 = 0xffffffe4: shift by 4, sign fill (compare `srlHigh`)
def sraHighEntry : BitVec 32 × instruction := (0x40c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRA))

theorem sraHighDecodes : Decodes sraHighEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraHighStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      .ok (.F_Base sraHighEntry.1) (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)))
    (decoded : ext_decode sraHighEntry.1 (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      .ok sraHighEntry.2 (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xff00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) :=
  Step.sra fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraHighRuns : run 2 (machineOf sraHighEntry [] ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) =
    some (sync codeBase (machineOf sraHighEntry [] ({ a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xff00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xff00_0000, a1 := 0xf000_0000, a2 := 0xffff_ffe4 }) sraHighDecodes (by decide) sraHighStep rfl

-- sra a0, a1, a2 on a nonnegative value: zero fill
def sraPositiveEntry : BitVec 32 × instruction := (0x40c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRA))

theorem sraPositiveDecodes : Decodes sraPositiveEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraPositiveStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x7000_0000, a2 := 4 } : Regs)) =
      .ok (.F_Base sraPositiveEntry.1) (sync codeBase frame ({ a1 := 0x7000_0000, a2 := 4 } : Regs)))
    (decoded : ext_decode sraPositiveEntry.1 (sync codeBase frame ({ a1 := 0x7000_0000, a2 := 4 } : Regs)) =
      .ok sraPositiveEntry.2 (sync codeBase frame ({ a1 := 0x7000_0000, a2 := 4 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x7000_0000, a2 := 4 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0700_0000, a1 := 0x7000_0000, a2 := 4 } : Regs)) :=
  Step.sra fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraPositiveRuns : run 2 (machineOf sraPositiveEntry [] ({ a1 := 0x7000_0000, a2 := 4 } : Regs)) =
    some (sync codeBase (machineOf sraPositiveEntry [] ({ a1 := 0x7000_0000, a2 := 4 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0700_0000, a1 := 0x7000_0000, a2 := 4 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0700_0000, a1 := 0x7000_0000, a2 := 4 }) sraPositiveDecodes (by decide) sraPositiveStep rfl

-- sra a0, a1, a2 by 31 on a negative value gives -1
def sraAllEntry : BitVec 32 × instruction := (0x40c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRA))

theorem sraAllDecodes : Decodes sraAllEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraAllStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 31 } : Regs)) =
      .ok (.F_Base sraAllEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 31 } : Regs)))
    (decoded : ext_decode sraAllEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 31 } : Regs)) =
      .ok sraAllEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 31 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000, a2 := 31 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xffff_ffff, a1 := 0x8000_0000, a2 := 31 } : Regs)) :=
  Step.sra fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraAllRuns : run 2 (machineOf sraAllEntry [] ({ a1 := 0x8000_0000, a2 := 31 } : Regs)) =
    some (sync codeBase (machineOf sraAllEntry [] ({ a1 := 0x8000_0000, a2 := 31 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xffff_ffff, a1 := 0x8000_0000, a2 := 31 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_ffff, a1 := 0x8000_0000, a2 := 31 }) sraAllDecodes (by decide) sraAllStep rfl

-- srai a0, a1, 4 on a negative value: sign fill
def sraiEntry : BitVec 32 × instruction := (0x4045d513, .SHIFTIOP (4, reg 11, reg 10, .SRAI))

theorem sraiDecodes : Decodes sraiEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraiStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      .ok (.F_Base sraiEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)))
    (decoded : ext_decode sraiEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      .ok sraiEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0xf800_0000, a1 := 0x8000_0000 } : Regs)) :=
  Step.srai fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraiRuns : run 2 (machineOf sraiEntry [] ({ a1 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf sraiEntry [] ({ a1 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0xf800_0000, a1 := 0x8000_0000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xf800_0000, a1 := 0x8000_0000 }) sraiDecodes (by decide) sraiStep rfl

-- srai a0, a1, 4 on a nonnegative value: zero fill
def sraiPositiveEntry : BitVec 32 × instruction := (0x4045d513, .SHIFTIOP (4, reg 11, reg 10, .SRAI))

theorem sraiPositiveDecodes : Decodes sraiPositiveEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sraiPositiveStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x7000_0000 } : Regs)) =
      .ok (.F_Base sraiPositiveEntry.1) (sync codeBase frame ({ a1 := 0x7000_0000 } : Regs)))
    (decoded : ext_decode sraiPositiveEntry.1 (sync codeBase frame ({ a1 := 0x7000_0000 } : Regs)) =
      .ok sraiPositiveEntry.2 (sync codeBase frame ({ a1 := 0x7000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x7000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0700_0000, a1 := 0x7000_0000 } : Regs)) :=
  Step.srai fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sraiPositiveRuns : run 2 (machineOf sraiPositiveEntry [] ({ a1 := 0x7000_0000 } : Regs)) =
    some (sync codeBase (machineOf sraiPositiveEntry [] ({ a1 := 0x7000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0700_0000, a1 := 0x7000_0000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0700_0000, a1 := 0x7000_0000 }) sraiPositiveDecodes (by decide) sraiPositiveStep rfl

-- srli a0, a1, 4 on the same negative value: zero fill (compare `srai`)
def srliEntry : BitVec 32 × instruction := (0x0045d513, .SHIFTIOP (4, reg 11, reg 10, .SRLI))

theorem srliDecodes : Decodes srliEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem srliStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      .ok (.F_Base srliEntry.1) (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)))
    (decoded : ext_decode srliEntry.1 (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      .ok srliEntry.2 (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0x8000_0000 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0x0800_0000, a1 := 0x8000_0000 } : Regs)) :=
  Step.srli fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem srliRuns : run 2 (machineOf srliEntry [] ({ a1 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf srliEntry [] ({ a1 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0x0800_0000, a1 := 0x8000_0000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0800_0000, a1 := 0x8000_0000 }) srliDecodes (by decide) srliStep rfl

-- slt a0, a1, a2 with a1 = -1, a2 = 1: signed -1 < 1
def sltEntry : BitVec 32 × instruction := (0x00c5a533, .RTYPE (reg 12, reg 11, reg 10, .SLT))

theorem sltDecodes : Decodes sltEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok (.F_Base sltEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (decoded : ext_decode sltEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok sltEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 1, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  Step.slt fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltRuns : run 2 (machineOf sltEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf sltEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 1, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 1, a1 := 0xffff_ffff, a2 := 1 }) sltDecodes (by decide) sltStep rfl

-- sltu a0, a1, a2 on the same values: unsigned 0xffffffff is not below 1
def sltuEntry : BitVec 32 × instruction := (0x00c5b533, .RTYPE (reg 12, reg 11, reg 10, .SLTU))

theorem sltuDecodes : Decodes sltuEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltuStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok (.F_Base sltuEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (decoded : ext_decode sltuEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok sltuEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  Step.sltu fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltuRuns : run 2 (machineOf sltuEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf sltuEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0, a1 := 0xffff_ffff, a2 := 1 }) sltuDecodes (by decide) sltuStep rfl

-- slt a0, a1, a2 with a1 = 1, a2 = -1: signed 1 is not below -1
def sltReversedEntry : BitVec 32 × instruction := (0x00c5a533, .RTYPE (reg 12, reg 11, reg 10, .SLT))

theorem sltReversedDecodes : Decodes sltReversedEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltReversedStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base sltReversedEntry.1) (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode sltReversedEntry.1 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok sltReversedEntry.2 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  Step.slt fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltReversedRuns : run 2 (machineOf sltReversedEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf sltReversedEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0, a1 := 1, a2 := 0xffff_ffff }) sltReversedDecodes (by decide) sltReversedStep rfl

-- slti a0, a1, 1 with a1 = -1: signed -1 < 1
def sltiEntry : BitVec 32 × instruction := (0x0015a513, .ITYPE (1, reg 11, reg 10, .SLTI))

theorem sltiDecodes : Decodes sltiEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltiStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base sltiEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode sltiEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      .ok sltiEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 1, a1 := 0xffff_ffff } : Regs)) :=
  Step.slti fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltiRuns : run 2 (machineOf sltiEntry [] ({ a1 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf sltiEntry [] ({ a1 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 1, a1 := 0xffff_ffff } : Regs)) :=
  runOne (next := { pc := 4, a0 := 1, a1 := 0xffff_ffff }) sltiDecodes (by decide) sltiStep rfl

-- sltiu a0, a1, 1 with a1 = -1: unsigned 0xffffffff is not below 1
def sltiuEntry : BitVec 32 × instruction := (0x0015b513, .ITYPE (1, reg 11, reg 10, .SLTIU))

theorem sltiuDecodes : Decodes sltiuEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltiuStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base sltiuEntry.1) (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode sltiuEntry.1 (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      .ok sltiuEntry.2 (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0, a1 := 0xffff_ffff } : Regs)) :=
  Step.sltiu fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltiuRuns : run 2 (machineOf sltiuEntry [] ({ a1 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf sltiuEntry [] ({ a1 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0, a1 := 0xffff_ffff } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0, a1 := 0xffff_ffff }) sltiuDecodes (by decide) sltiuStep rfl

-- slti a0, a1, -1 with a1 = -2: the immediate is sign-extended and compared signed
def sltiNegativeEntry : BitVec 32 × instruction := (0xfff5a513, .ITYPE (0xfff, reg 11, reg 10, .SLTI))

theorem sltiNegativeDecodes : Decodes sltiNegativeEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltiNegativeStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_fffe } : Regs)) =
      .ok (.F_Base sltiNegativeEntry.1) (sync codeBase frame ({ a1 := 0xffff_fffe } : Regs)))
    (decoded : ext_decode sltiNegativeEntry.1 (sync codeBase frame ({ a1 := 0xffff_fffe } : Regs)) =
      .ok sltiNegativeEntry.2 (sync codeBase frame ({ a1 := 0xffff_fffe } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_fffe } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 1, a1 := 0xffff_fffe } : Regs)) :=
  Step.slti fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltiNegativeRuns : run 2 (machineOf sltiNegativeEntry [] ({ a1 := 0xffff_fffe } : Regs)) =
    some (sync codeBase (machineOf sltiNegativeEntry [] ({ a1 := 0xffff_fffe } : Regs))
      ({ pc := returnTo - codeBase, a0 := 1, a1 := 0xffff_fffe } : Regs)) :=
  runOne (next := { pc := 4, a0 := 1, a1 := 0xffff_fffe }) sltiNegativeDecodes (by decide) sltiNegativeStep rfl

-- slti a0, a1, -1 with a1 = 0: 0 is not below -1
def sltiNegativeZeroEntry : BitVec 32 × instruction := (0xfff5a513, .ITYPE (0xfff, reg 11, reg 10, .SLTI))

theorem sltiNegativeZeroDecodes : Decodes sltiNegativeZeroEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sltiNegativeZeroStep {frame : Machine}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0 } : Regs)) =
      .ok (.F_Base sltiNegativeZeroEntry.1) (sync codeBase frame ({ a1 := 0 } : Regs)))
    (decoded : ext_decode sltiNegativeZeroEntry.1 (sync codeBase frame ({ a1 := 0 } : Regs)) =
      .ok sltiNegativeZeroEntry.2 (sync codeBase frame ({ a1 := 0 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a0 := 0, a1 := 0 } : Regs)) :=
  Step.slti fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

theorem sltiNegativeZeroRuns : run 2 (machineOf sltiNegativeZeroEntry [] ({ a1 := 0 } : Regs)) =
    some (sync codeBase (machineOf sltiNegativeZeroEntry [] ({ a1 := 0 } : Regs))
      ({ pc := returnTo - codeBase, a0 := 0, a1 := 0 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0, a1 := 0 }) sltiNegativeZeroDecodes (by decide) sltiNegativeZeroStep rfl

end Riscfree.RV32.Tests.Alu
