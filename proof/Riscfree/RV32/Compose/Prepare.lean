import Riscfree.RV32.Compose.Resources

/-!
# Shared ABI register preparation, byte relocation and entry construction

Data-structure-independent caller preparation machinery for RV32ILP32 calls:

* `Passes`: at most eight argument words in `a0..a7` (`x10..x17`).
* `relocateBytes`: generic byte-range copy (present or absent) for moving
  handles/metadata between caller-chosen locations.
* `prepareRegisters`: sets `PC`, `nextPC`, `ra`, `sp`, and argument registers
  `a0..a7`, keeping unused caller-saved registers when present and preserving
  every register outside `PreparedRegisters`.
* `callEntryOf`: constructs `CallEntry` from `ImageWellFormed`, `ProgramLoaded`,
  `MachineReady`, `StackSlot`, `ReturnSite`, and prepared register state.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-! ## Argument passing -/

/-- Register-only RV32 ABI binding. Every argument word must fit in
`a0..a7`. Stack-passed operands need a separate machine binding. -/
def Passes (machine : Machine) (arguments : List (BitVec 32)) : Prop :=
  arguments.length ≤ 8 ∧
  (∀ v, arguments[0]? = some v → machine.regs.get? Register.x10 = some v) ∧
  (∀ v, arguments[1]? = some v → machine.regs.get? Register.x11 = some v) ∧
  (∀ v, arguments[2]? = some v → machine.regs.get? Register.x12 = some v) ∧
  (∀ v, arguments[3]? = some v → machine.regs.get? Register.x13 = some v) ∧
  (∀ v, arguments[4]? = some v → machine.regs.get? Register.x14 = some v) ∧
  (∀ v, arguments[5]? = some v → machine.regs.get? Register.x15 = some v) ∧
  (∀ v, arguments[6]? = some v → machine.regs.get? Register.x16 = some v) ∧
  (∀ v, arguments[7]? = some v → machine.regs.get? Register.x17 = some v)

/-! ## Generic byte relocation -/

/-- Copy `count` bytes from `old` to `new` (preserving presence and absence),
reading all source bytes from the original `memory`. -/
def relocateBytes (memory : ByteMemory) (old new : Nat) : Nat → ByteMemory
  | 0 => memory
  | count + 1 =>
    let earlier := relocateBytes memory old new count
    match memory[old + count]? with
    | some value => earlier.insert (new + count) value
    | none => earlier.erase (new + count)

theorem relocateBytes_get (memory : ByteMemory) (old new count byte : Nat) :
    (relocateBytes memory old new count)[byte]? =
      if new ≤ byte ∧ byte < new + count then memory[old + (byte - new)]? else memory[byte]? := by
  induction count with
  | zero => simp [relocateBytes]
  | succ count previous =>
    simp only [relocateBytes]
    split
    · rename_i value stored
      rw [Std.ExtHashMap.getElem?_insert]
      split
      · rename_i same
        have : byte = new + count := by simp at same; omega
        subst this
        rw [if_pos (by omega), show new + count - new = count by omega, stored]
      · rename_i different
        have : byte ≠ new + count := fun h => different (by simp [h])
        rw [previous]
        by_cases inside : new ≤ byte ∧ byte < new + count
        · rw [if_pos inside, if_pos (by omega)]
        · rw [if_neg inside, if_neg (by omega)]
    · rename_i absent
      rw [Std.ExtHashMap.getElem?_erase]
      split
      · rename_i same
        have : byte = new + count := by simp at same; omega
        subst this
        rw [if_pos (by omega), show new + count - new = count by omega, absent]
      · rename_i different
        have : byte ≠ new + count := fun h => different (by simp [h])
        rw [previous]
        by_cases inside : new ≤ byte ∧ byte < new + count
        · rw [if_pos inside, if_pos (by omega)]
        · rw [if_neg inside, if_neg (by omega)]

theorem relocateBytes_moved (memory : ByteMemory) (old new count : Nat) {offset : Nat}
    (small : offset < count) :
    (relocateBytes memory old new count)[new + offset]? = memory[old + offset]? := by
  rw [relocateBytes_get, if_pos (by omega), Nat.add_sub_cancel_left]

theorem relocateBytes_elsewhere (memory : ByteMemory) (old new count : Nat) {byte : Nat}
    (outside : ¬ (⟨new, count⟩ : ByteRange).contains byte 1) :
    (relocateBytes memory old new count)[byte]? = memory[byte]? := by
  rw [relocateBytes_get, if_neg]
  intro inside
  exact outside ⟨Nat.one_pos, inside.1, by dsimp only; omega⟩

/-! ## Register preparation -/

theorem getWriteSelf (machine : Machine) (key : Register) (value : RegisterType key) :
    (write_reg_state machine key value).regs.get? key = some value := by
  unfold write_reg_state
  simp

theorem getWriteOther (machine : Machine) (key : Register) (value : RegisterType key) {other : Register}
    (different : key ≠ other) :
    (write_reg_state machine key value).regs.get? other = machine.regs.get? other := by
  unfold write_reg_state
  simp [Std.ExtDHashMap.get?_insert, different]

/-- Keep a register's existing value, or supply `default` if absent. -/
abbrev keepReg (machine : Machine) (key : Register) (default : RegisterType key) : Machine :=
  write_reg_state machine key ((machine.regs.get? key).getD default)

/-- Prepare all registers in `PreparedRegisters` for a call to `entry` returning
to `resume` with stack pointer `sp` and argument list `args` (up to `a0..a7`).
Every register outside `PreparedRegisters` is unchanged; unused caller-saved
registers retain their values when present (or `0` if absent). -/
def prepareRegisters (returned : Machine) (entry resume sp : BitVec 32)
    (args : List (BitVec 32)) : Machine :=
  let m := keepReg returned Register.x5 (0 : BitVec 32)
  let m := keepReg m Register.x6 (0 : BitVec 32)
  let m := keepReg m Register.x7 (0 : BitVec 32)
  let m := keepReg m Register.x28 (0 : BitVec 32)
  let m := keepReg m Register.x29 (0 : BitVec 32)
  let m := keepReg m Register.x30 (0 : BitVec 32)
  let m := keepReg m Register.x31 (0 : BitVec 32)
  let m := write_reg_state m Register.x17 (args[7]?.getD ((returned.regs.get? Register.x17).getD 0))
  let m := write_reg_state m Register.x16 (args[6]?.getD ((returned.regs.get? Register.x16).getD 0))
  let m := write_reg_state m Register.x15 (args[5]?.getD ((returned.regs.get? Register.x15).getD 0))
  let m := write_reg_state m Register.x14 (args[4]?.getD ((returned.regs.get? Register.x14).getD 0))
  let m := write_reg_state m Register.x13 (args[3]?.getD ((returned.regs.get? Register.x13).getD 0))
  let m := write_reg_state m Register.x12 (args[2]?.getD ((returned.regs.get? Register.x12).getD 0))
  let m := write_reg_state m Register.x11 (args[1]?.getD ((returned.regs.get? Register.x11).getD 0))
  let m := write_reg_state m Register.x10 (args[0]?.getD ((returned.regs.get? Register.x10).getD 0))
  let m := write_reg_state m Register.x2 sp
  let m := write_reg_state m Register.x1 resume
  let m := write_reg_state m Register.nextPC entry
  write_reg_state m Register.PC entry

section PrepareRegisters

variable (returned : Machine) (entry resume sp : BitVec 32) (args : List (BitVec 32))

theorem prepareRegisters_mem :
    (prepareRegisters returned entry resume sp args).mem = returned.mem := rfl

theorem prepareRegisters_kept {register : Register} (outside : register ∉ PreparedRegisters) :
    (prepareRegisters returned entry resume sp args).regs.get? register =
      returned.regs.get? register := by
  simp only [PreparedRegisters, CallClobbered, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at outside
  obtain ⟨h2, hPC, hNext, h1, h5, h6, h7, h10, h11, h12, h13, h14, h15, h16, h17,
    h28, h29, h30, h31⟩ := outside
  simp only [prepareRegisters, keepReg]
  rw [getWriteOther _ _ _ (Ne.symm hPC), getWriteOther _ _ _ (Ne.symm hNext),
    getWriteOther _ _ _ (Ne.symm h1), getWriteOther _ _ _ (Ne.symm h2),
    getWriteOther _ _ _ (Ne.symm h10), getWriteOther _ _ _ (Ne.symm h11),
    getWriteOther _ _ _ (Ne.symm h12), getWriteOther _ _ _ (Ne.symm h13),
    getWriteOther _ _ _ (Ne.symm h14), getWriteOther _ _ _ (Ne.symm h15),
    getWriteOther _ _ _ (Ne.symm h16), getWriteOther _ _ _ (Ne.symm h17),
    getWriteOther _ _ _ (Ne.symm h31), getWriteOther _ _ _ (Ne.symm h30),
    getWriteOther _ _ _ (Ne.symm h29), getWriteOther _ _ _ (Ne.symm h28),
    getWriteOther _ _ _ (Ne.symm h7), getWriteOther _ _ _ (Ne.symm h6),
    getWriteOther _ _ _ (Ne.symm h5)]

theorem prepareRegisters_pc :
    (prepareRegisters returned entry resume sp args).regs.get? Register.PC = some entry :=
  getWriteSelf _ _ _

theorem prepareRegisters_nextPC :
    (prepareRegisters returned entry resume sp args).regs.get? Register.nextPC = some entry := by
  simp only [prepareRegisters]
  rw [getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_ra :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x1 = some resume := by
  simp only [prepareRegisters]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_sp :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x2 = some sp := by
  simp only [prepareRegisters]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_a0 {v : BitVec 32} (h : args[0]? = some v) :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x10 = some v := by
  simp only [prepareRegisters, h, Option.getD_some]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_a1 {v : BitVec 32} (h : args[1]? = some v) :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x11 = some v := by
  simp only [prepareRegisters, h, Option.getD_some]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_a2 {v : BitVec 32} (h : args[2]? = some v) :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x12 = some v := by
  simp only [prepareRegisters, h, Option.getD_some]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_a3 {v : BitVec 32} (h : args[3]? = some v) :
    (prepareRegisters returned entry resume sp args).regs.get? Register.x13 = some v := by
  simp only [prepareRegisters, h, Option.getD_some]
  rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
    getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_passes (supported : args.length ≤ 8) :
    Passes (prepareRegisters returned entry resume sp args) args := by
  refine ⟨supported, fun v h => prepareRegisters_a0 returned entry resume sp args h,
    fun v h => prepareRegisters_a1 returned entry resume sp args h,
    fun v h => prepareRegisters_a2 returned entry resume sp args h,
    fun v h => prepareRegisters_a3 returned entry resume sp args h, ?_, ?_, ?_, ?_⟩
  · intro v h
    simp only [prepareRegisters, h, Option.getD_some]
    rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide), getWriteSelf]
  · intro v h
    simp only [prepareRegisters, h, Option.getD_some]
    rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteSelf]
  · intro v h
    simp only [prepareRegisters, h, Option.getD_some]
    rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide), getWriteSelf]
  · intro v h
    simp only [prepareRegisters, h, Option.getD_some]
    rw [getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteOther _ _ _ (by decide),
      getWriteOther _ _ _ (by decide), getWriteSelf]

theorem prepareRegisters_samePma :
    SamePma returned (prepareRegisters returned entry resume sp args) :=
  prepareRegisters_kept returned entry resume sp args (by decide)

theorem prepareRegisters_ready (ready : MachineReady returned) :
    MachineReady (prepareRegisters returned entry resume sp args) :=
  ready.ofPreparedKept
    (fun _ outside => prepareRegisters_kept returned entry resume sp args outside)
    ⟨sp, prepareRegisters_sp returned entry resume sp args⟩

theorem prepareRegisters_registersPresent (ready : MachineReady returned) :
    IntegerRegistersPresent (prepareRegisters returned entry resume sp args) := by
  intro index nonzero
  by_cases outside : reg_of_fin index ∉ PreparedRegisters
  · rw [prepareRegisters_kept returned entry resume sp args outside]
    have notClob : reg_of_fin index ∉ CallClobbered :=
      fun h => outside (List.mem_cons_of_mem _ h)
    exact ready.present index nonzero notClob
  · fin_cases index
    · exact absurd rfl nonzero
    all_goals
      first
      | exact absurd (by decide) outside
      | (simp only [reg_of_fin, prepareRegisters, keepReg]
         repeat rw [getWriteOther _ _ _ (by decide)]
         exact ⟨_, getWriteSelf _ _ _⟩)

end PrepareRegisters

/-! ## Building `CallEntry` from shared machine resources -/

/-- Construct `CallEntry` from `ImageWellFormed`, `ProgramLoaded`, `MachineReady`,
`StackSlot`, `ReturnSite`, and entry register equalities. -/
theorem callEntryOf {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {machine : Machine}
    (wellFormed : ImageWellFormed image)
    (loaded : ProgramLoaded image machine)
    (ready : MachineReady machine)
    (stack : StackSlot image.allLoadRanges sp stackBytes machine)
    (ret : ReturnSite image resume)
    (pc : machine.regs.get? Register.PC = some image.entry)
    (nextPC : machine.regs.get? Register.nextPC = some image.entry)
    (ra : machine.regs.get? Register.x1 = some resume)
    (spReg : machine.regs.get? Register.x2 = some sp)
    (registers : IntegerRegistersPresent machine) :
    CallEntry image.program image.entry resume sp stackBytes machine where
  pc := pc
  nextPC := nextPC
  mode :=
    { toMachineState := ready.state
      returnLow := (BitVec.and_comm _ _).trans ret.returnLow
      returnNext := ret.returnNext
      ra := readReg_succ.mpr ra }
  registers := registers
  loaded := loaded.1
  disjoint := wellFormed.disjoint
  resumeOutside := ret.outsideText
  sp := spReg
  stackAligned := stack.aligned
  frameFits := stack.frameFits
  stackAccessible := stack.accessible
  textOutsideStack := by
    intro address inText inStack
    obtain ⟨reserved, member, inside⟩ := wellFormed.textReserved address inText
    have apart := stack.outsideLoads reserved (List.mem_append_left _ member)
    have fits := stack.fits
    simp only [StackRange.below, StackRange.contains] at inStack
    simp only [ByteRange.disjoint, ByteRange.contains] at apart inside
    omega

/-! ## Entry-based call setup (`CallSetup`) and controlled preparation helpers -/

/-- Ordinary RV32 call-entry setup at the actual call entry `entry`.
Purely a predicate on `entry` itself: places zero restrictions on caller
activity (registers or unrelated memory) prior to reaching `entry`. -/
structure CallSetup (image : ExecutableImage) (resume sp : BitVec 32) (stackBytes : Nat)
    (argValues : List (BitVec 32)) (entry : Machine) : Prop where
  pc : entry.regs.get? Register.PC = some image.entry
  nextPC : entry.regs.get? Register.nextPC = some image.entry
  ra : entry.regs.get? Register.x1 = some resume
  spReg : entry.regs.get? Register.x2 = some sp
  args : Passes entry argValues
  registers : IntegerRegistersPresent entry
  stackSlot : StackSlot image.allLoadRanges sp stackBytes entry
  returnSite : ReturnSite image resume

namespace CallSetup

theorem callEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {argValues : List (BitVec 32)} {entry : Machine}
    (setup : CallSetup image resume sp stackBytes argValues entry)
    (wellFormed : ImageWellFormed image)
    (loaded : ProgramLoaded image entry)
    (ready : MachineReady entry) :
    CallEntry image.program image.entry resume sp stackBytes entry :=
  callEntryOf wellFormed loaded ready setup.stackSlot setup.returnSite
    setup.pc setup.nextPC setup.ra setup.spReg setup.registers

theorem ofCallEntry {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {argValues : List (BitVec 32)} {entry : Machine}
    (ce : CallEntry image.program image.entry resume sp stackBytes entry)
    (stack : StackSlot image.allLoadRanges sp stackBytes entry)
    (ret : ReturnSite image resume)
    (args : Passes entry argValues) :
    CallSetup image resume sp stackBytes argValues entry where
  pc := ce.pc
  nextPC := ce.nextPC
  ra := readReg_succ.mp ce.mode.ra
  spReg := ce.sp
  args := args
  registers := ce.registers
  stackSlot := stack
  returnSite := ret

theorem ofPrepareRegisters {image : ExecutableImage} {resume sp : BitVec 32} {stackBytes : Nat}
    {argValues : List (BitVec 32)} {before : Machine}
    (beforeReady : MachineReady before)
    (stack : StackSlot image.allLoadRanges sp stackBytes before)
    (ret : ReturnSite image resume) (supported : argValues.length ≤ 8) :
    CallSetup image resume sp stackBytes argValues
      (prepareRegisters before image.entry resume sp argValues) where
  pc := prepareRegisters_pc before image.entry resume sp argValues
  nextPC := prepareRegisters_nextPC before image.entry resume sp argValues
  ra := prepareRegisters_ra before image.entry resume sp argValues
  spReg := prepareRegisters_sp before image.entry resume sp argValues
  args := prepareRegisters_passes before image.entry resume sp argValues supported
  registers := prepareRegisters_registersPresent before image.entry resume sp argValues beforeReady
  stackSlot := stack.ofPma (prepareRegisters_samePma before image.entry resume sp argValues)
  returnSite := ret

end CallSetup

end Riscfree.RV32.Compose
