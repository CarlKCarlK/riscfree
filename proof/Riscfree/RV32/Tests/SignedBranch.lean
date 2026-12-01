import Riscfree.RV32.PlatformBranches
import Riscfree.RV32.Tests.Harness

/-!
# End-to-end tests for the conditional branches

`blt` and `bge` compare `a1` (`rs1`) and `a2` (`rs2`) as signed integers;
`bltu` and `bgeu` compare them unsigned. With `a1 = 0xffffffff` (-1) and
`a2 = 1`, the signed and unsigned answers disagree.

The `...Runs` tests use offset 4, so taken and not-taken both reach the `ret`
at PC 4 and the whole two-instruction run goes through the platform wrappers.
The `...Target` tests use offset 8 under an abstract frame, through the
platform-free step theorems with an explicit alignment premise, and show that
a taken branch lands on PC 8 while a not-taken branch falls through to PC 4.
-/

namespace Riscfree.RV32.Tests.SignedBranch

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Witness Riscfree.RV32.Tests

-- blt a1, a2, +4 with a1 = -1, a2 = 1: taken (signed)
def bltTakenEntry : BitVec 32 × instruction := (0x00c5c263, .BTYPE (4, reg 12, reg 11, .BLT))

theorem bltTakenDecodes : Decodes bltTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bltTakenRuns : run 2 (machineOf bltTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf bltTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 0xffff_ffff, a2 := 1 }) bltTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bltTakenEntry) (data := []) (initial := ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))).blt
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- blt a1, a2, +4 with a1 = 1, a2 = -1: not taken
def bltNotTakenEntry : BitVec 32 × instruction := (0x00c5c263, .BTYPE (4, reg 12, reg 11, .BLT))

theorem bltNotTakenDecodes : Decodes bltNotTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bltNotTakenRuns : run 2 (machineOf bltNotTakenEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf bltNotTakenEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := { pc := 4, a1 := 1, a2 := 0xffff_ffff }) bltNotTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bltNotTakenEntry) (data := []) (initial := ({ a1 := 1, a2 := 0xffff_ffff } : Regs))).blt
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- bge a1, a2, +4 with a1 = 1, a2 = -1: taken (signed)
def bgeTakenEntry : BitVec 32 × instruction := (0x00c5d263, .BTYPE (4, reg 12, reg 11, .BGE))

theorem bgeTakenDecodes : Decodes bgeTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bgeTakenRuns : run 2 (machineOf bgeTakenEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
    some (sync codeBase (machineOf bgeTakenEntry [] ({ a1 := 1, a2 := 0xffff_ffff } : Regs))
      ({ pc := returnTo - codeBase, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  runOne (next := { pc := 4, a1 := 1, a2 := 0xffff_ffff }) bgeTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bgeTakenEntry) (data := []) (initial := ({ a1 := 1, a2 := 0xffff_ffff } : Regs))).bge
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- bge a1, a2, +4 with a1 = -1, a2 = 1: not taken
def bgeNotTakenEntry : BitVec 32 × instruction := (0x00c5d263, .BTYPE (4, reg 12, reg 11, .BGE))

theorem bgeNotTakenDecodes : Decodes bgeNotTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bgeNotTakenRuns : run 2 (machineOf bgeNotTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf bgeNotTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 0xffff_ffff, a2 := 1 }) bgeNotTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bgeNotTakenEntry) (data := []) (initial := ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))).bge
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- bge a1, a2, +4 with a1 = a2: taken
def bgeEqualEntry : BitVec 32 × instruction := (0x00c5d263, .BTYPE (4, reg 12, reg 11, .BGE))

theorem bgeEqualDecodes : Decodes bgeEqualEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bgeEqualRuns : run 2 (machineOf bgeEqualEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) =
    some (sync codeBase (machineOf bgeEqualEntry [] ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 0x8000_0000, a2 := 0x8000_0000 }) bgeEqualDecodes (by decide)
    (fun fetched decoded => (platform (entry := bgeEqualEntry) (data := []) (initial := ({ a1 := 0x8000_0000, a2 := 0x8000_0000 } : Regs))).bge
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- bltu a1, a2, +4 with a1 = 0xffffffff, a2 = 1: not taken (unsigned)
def bltuNotTakenEntry : BitVec 32 × instruction := (0x00c5e263, .BTYPE (4, reg 12, reg 11, .BLTU))

theorem bltuNotTakenDecodes : Decodes bltuNotTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bltuNotTakenRuns : run 2 (machineOf bltuNotTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf bltuNotTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 0xffff_ffff, a2 := 1 }) bltuNotTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bltuNotTakenEntry) (data := []) (initial := ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))).bltu
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- bgeu a1, a2, +4 with a1 = 0xffffffff, a2 = 1: taken (unsigned)
def bgeuTakenEntry : BitVec 32 × instruction := (0x00c5f263, .BTYPE (4, reg 12, reg 11, .BGEU))

theorem bgeuTakenDecodes : Decodes bgeuTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem bgeuTakenRuns : run 2 (machineOf bgeuTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
    some (sync codeBase (machineOf bgeuTakenEntry [] ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 0xffff_ffff, a2 := 1 }) bgeuTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := bgeuTakenEntry) (data := []) (initial := ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))).bgeu
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- beq a1, a2, +4 with a1 = a2: taken
def beqTakenEntry : BitVec 32 × instruction := (0x00c58263, .BTYPE (4, reg 12, reg 11, .BEQ))

theorem beqTakenDecodes : Decodes beqTakenEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem beqTakenRuns : run 2 (machineOf beqTakenEntry [] ({ a1 := 7, a2 := 7 } : Regs)) =
    some (sync codeBase (machineOf beqTakenEntry [] ({ a1 := 7, a2 := 7 } : Regs))
      ({ pc := returnTo - codeBase, a1 := 7, a2 := 7 } : Regs)) :=
  runOne (next := { pc := 4, a1 := 7, a2 := 7 }) beqTakenDecodes (by decide)
    (fun fetched decoded => (platform (entry := beqTakenEntry) (data := []) (initial := ({ a1 := 7, a2 := 7 } : Regs))).beq
      fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide)
      (by advance [viewPc])) rfl

-- Offset-8 entries, for the step-level target tests.
def blt8Entry : BitVec 32 × instruction := (0x00c5c463, .BTYPE (8, reg 12, reg 11, .BLT))

theorem blt8Decodes : Decodes blt8Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

def bge8Entry : BitVec 32 × instruction := (0x00c5d463, .BTYPE (8, reg 12, reg 11, .BGE))

theorem bge8Decodes : Decodes bge8Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- blt a1, a2, +8 with a1 = -1, a2 = 1 (signed less): lands on PC 8
theorem bltTakenTarget {frame : Machine} {misa : RegisterType Register.misa}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok (.F_Base blt8Entry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (decoded : ext_decode blt8Entry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok blt8Entry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (misaRead : Sail.readReg Register.misa (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok misa (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      some (sync codeBase frame ({ pc := 8, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  Step.blt fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) misaRead
    (fun _ => by decide) (by advance [viewPc])

-- blt a1, a2, +8 with a1 = 1, a2 = -1: falls through to PC 4
theorem bltNotTakenTarget {frame : Machine} {misa : RegisterType Register.misa}
    (fetched : fetch () (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base blt8Entry.1) (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode blt8Entry.1 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok blt8Entry.2 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)))
    (misaRead : Sail.readReg Register.misa (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok misa (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  Step.blt fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) misaRead
    (fun _ => by decide) (by advance [viewPc])

-- bge a1, a2, +8 with a1 = 1, a2 = -1 (signed greater): lands on PC 8
theorem bgeTakenTarget {frame : Machine} {misa : RegisterType Register.misa}
    (fetched : fetch () (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok (.F_Base bge8Entry.1) (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)))
    (decoded : ext_decode bge8Entry.1 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok bge8Entry.2 (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)))
    (misaRead : Sail.readReg Register.misa (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      .ok misa (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs))) :
    step (sync codeBase frame ({ a1 := 1, a2 := 0xffff_ffff } : Regs)) =
      some (sync codeBase frame ({ pc := 8, a1 := 1, a2 := 0xffff_ffff } : Regs)) :=
  Step.bge fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) misaRead
    (fun _ => by decide) (by advance [viewPc])

-- bge a1, a2, +8 with a1 = -1, a2 = 1: falls through to PC 4
theorem bgeNotTakenTarget {frame : Machine} {misa : RegisterType Register.misa}
    (fetched : fetch () (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok (.F_Base bge8Entry.1) (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (decoded : ext_decode bge8Entry.1 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok bge8Entry.2 (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)))
    (misaRead : Sail.readReg Register.misa (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      .ok misa (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs))) :
    step (sync codeBase frame ({ a1 := 0xffff_ffff, a2 := 1 } : Regs)) =
      some (sync codeBase frame ({ pc := 4, a1 := 0xffff_ffff, a2 := 1 } : Regs)) :=
  Step.bge fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) misaRead
    (fun _ => by decide) (by advance [viewPc])

end Riscfree.RV32.Tests.SignedBranch
