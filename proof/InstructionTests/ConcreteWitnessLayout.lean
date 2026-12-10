import Riscfree.RV32.ConcreteWitness

namespace Riscfree.RV32.Concrete
open LeanRV32D LeanRV32D.Functions RV32IM

private def mainText : Code := [(0x1000006f, .JAL (0x100, reg 0))]

private def helperText : Code :=
  [(0xffc12503, .LOAD (0xffc, reg 2, reg 10, false, 4)),
   (0x0005c583, .LOAD (0, reg 11, reg 11, true, 1)),
   (0x00008067, .JALR (0, reg 1, reg 0))]

private def initial : Initial where
  image := ⟨0x6000, ⟨mainText, [⟨0x100, helperText⟩]⟩,
    some ⟨0x6301, [0xab, 0xcd, 0xef]⟩, [⟨0x6000, 0x304⟩], []⟩
  registers := [(11, 0x6303)]
  memory := [MemoryBlock.word 0x4ffc 0xcafebabe]

private theorem decodes : ProgramDecodes initial.image.program := by
  constructor
  · change TableDecodes mainText
    intro state privilege landingPad misa misaRead multiply
    decode_table mainText [privilege, landingPad, misaRead, multiply]
  · intro helper member
    simp [initial] at member
    subst helper
    intro state privilege landingPad misa misaRead multiply
    decode_table helperText [privilege, landingPad, misaRead, multiply]

/-- The linked helper loads a stack word and the last byte of the constant pool. -/
example : ∃ final, Prefix initial.resume 4 initial.machine final ∧
    final.regs.get? Register.x10 = some 0xcafebabe ∧
    final.regs.get? Register.x11 = some 0xef := by
  refine' ⟨_, _, _, _⟩
  rotate_left
  · concrete_run 4 using initial, decodes
  · exact (readReg_succ (reg := Register.x10)).mp (syncRead _ (index := 10) (by decide))
  · exact (readReg_succ (reg := Register.x11)).mp (syncRead _ (index := 11) (by decide))

-- Keep the original contiguous-table entry point usable.
example : ∃ final,
    Prefix 0x2000 1 (sync 0 (Witness.machine mainText [] [] 0x6000) initial.snapshot) final := by
  refine' ⟨_, _⟩
  rotate_left
  concrete_run 1 from 0x6000 using mainText, decodes.1

example : MachineEntry initial.image initial.resume initial.stackTop 16 [] initial.machine :=
  initial.machineEntry (by concrete_layout)

example : MachineEntry initial.image initial.resume initial.stackTop 0 [] initial.machine :=
  initial.machineEntry (by concrete_layout)

example : initial.frame.mem[0x6004]? = none := by concrete_byte
example : initial.frame.mem[0x6304]? = none := by concrete_byte

-- An agreeing alias is permitted. A conflicting initializer and an address
-- beyond RV32's physical witness range both fail the finite checks.
example : ({ initial with memory := ⟨0x6303, [0xef]⟩ :: initial.memory }).valid = true := by
  decide +kernel

example : ({ initial with memory := ⟨0x6303, [0xee]⟩ :: initial.memory }).valid = false := by
  decide +kernel

example : ({ initial with memory := [⟨2 ^ 32 - 1, [0xaa, 0xbb]⟩] }).valid = false := by
  decide +kernel

-- Writable grants cannot overlap reserved ELF ranges. The read-only alias
-- uses the same exact layout check.
example : initial.Layout 16 [⟨⟨0x6303, 1⟩, true, false, false⟩] := by concrete_layout

example : ¬ initial.Layout 16 [⟨⟨0x6303, 1⟩, true, true, false⟩] := by
  intro layout
  have owned := layout.callerOwned
  revert owned
  decide +kernel

-- An owned allocation outside the image and stack grants nothing and needs
-- no access permission. Its validity comes from the concrete PMA map.
private def storage : CallerRegion := { range := ⟨0x8000, 64⟩, read := false, write := false, owned := true }

example : MachineEntry initial.image initial.resume initial.stackTop 16 [storage] initial.machine :=
  initial.machineEntry (by concrete_layout)

-- An owned metadata object with a read grant, beside separate owned storage.
example : initial.Layout 16
    [{ range := ⟨0x7000, 12⟩, read := true, write := false, owned := true }, storage] := by
  concrete_layout

-- A zero-size owned range needs no separation or mapping, even inside the image.
example : initial.Layout 16 [{ range := ⟨0x6100, 0⟩, read := false, write := false, owned := true }] := by
  concrete_layout

-- Ownership of an ELF load range is rejected even without a write grant.
example : ¬ initial.Layout 16 [{ range := ⟨0x6303, 1⟩, read := false, write := false, owned := true }] := by
  intro layout
  have allocations := layout.allocations
  revert allocations
  decide +kernel

-- Two owned allocations may not overlap.
example : ¬ initial.Layout 16 [storage, { storage with range := ⟨0x8020, 64⟩ }] := by
  intro layout
  have separate := layout.allocationsSeparate
  revert separate
  decide +kernel

-- An unowned grant may overlap an owned allocation.
example : initial.Layout 16 [storage, { range := ⟨0x8000, 4⟩, read := true, write := false }] := by
  concrete_layout


/-! The segment and two-part theorems accept a witness that the finite checks
also accept: two text images, a three-byte constant pool, one preinitialized
stack word, and an owned writable caller region with separate owned storage. -/

private def callerRegions : List CallerRegion :=
  [{ range := ⟨0x7000, 12⟩, read := true, write := true, owned := true }, storage]

example : initial.Layout 16 callerRegions := by concrete_layout

private theorem imageSegmentsCheck : ImageSegmentsValid initial.image initial.image.reserved := by
  image_segments_valid

private theorem validBySegments : initial.valid = true :=
  initial.validOfSegments [Segment.words 0x4ffc [0xcafebabe]] initial.image.reserved rfl rfl
    imageSegmentsCheck
    (fun segment member => by
      rw [List.mem_singleton] at member
      subst segment
      exact Segment.wordsValid _ _)
    (by decide) (by decide) (by decide)

private theorem layoutByParts : initial.Layout 16 callerRegions :=
  .ofParts validBySegments (by image_layout)
    ⟨by decide, by decide, by decide, by decide, by decide⟩

example : MachineEntry initial.image initial.resume initial.stackTop 16 callerRegions initial.machine :=
  initial.machineEntry layoutByParts

-- The finite checks give back both parts.
example : RegionLayout initial.image initial.stackTop 16 callerRegions :=
  (show initial.Layout 16 callerRegions by concrete_layout).regionLayout

example : ImageLayout initial.image initial.resume initial.stackTop 16 :=
  (show initial.Layout 16 callerRegions by concrete_layout).imageLayout

-- Entry registers: a listed register, `ra` and `sp`, and an unlisted register.
example : initial.machine.regs.get? Register.x11 = some 0x6303 := by initial_register
example : initial.machine.regs.get? Register.x1 = some initial.resume := by initial_register
example : initial.machine.regs.get? Register.x2 = some initial.stackTop := by initial_register
example : initial.machine.regs.get? Register.x12 = some 0 := by initial_register
example : initial.snapshot.value 11 = 0x6303 := Initial.valueListed validBySegments (by decide)
example : initial.snapshot.value 12 = 0 := initial.valueUnlisted (by decide) (by simp [initial])

end Riscfree.RV32.Concrete
