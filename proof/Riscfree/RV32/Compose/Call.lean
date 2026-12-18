import Riscfree.RV32.Compose.Contract

/-!
# From a routine's specification to a contract about any valid state

A routine's `Behavior` describes one call by its arguments, its binding and its
caller regions. `CallShape` restates those as argument registers, owned
allocations and one precondition about the entry. With it:

* `CallShape.returns`: an ordinary entry, with the allocations available and the
  precondition met, is admissible, so the call returns as specified.
* `CallShape.ofAdmissible`: every admissible entry is such an entry, so a
  contract stated this way excludes no admissible call.

`Keeps` and `CallSupplies` serve a caller that makes many calls: what it has for a
call before the first one, it still has for the same call later.

Nothing here mentions a data structure.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- The call takes `arguments` in `a0`, `a1` and so on, owns exactly `areas`, and
requires `pre` of the entry. -/
structure CallShape (call : Invocation) (arguments : List (BitVec 32)) (areas : List ByteRange)
    (pre : Machine → Prop) : Prop where
  enters : ∀ machine, (call.behavior.domain call.input ∧ call.behavior.bind machine call.args call.input) ↔
    Passes machine arguments ∧ pre machine
  layout : call.behavior.domain call.input → OwnedLayout (call.behavior.regions call.args call.input) areas

/-- The allocations that a call owns: available, apart from its stack and from
each other. -/
structure AreasReady (guarded : List ByteRange) (sp : BitVec 32) (stackBytes : Nat)
    (areas : List ByteRange) (machine : Machine) : Prop where
  slots : ∀ area ∈ areas, AllocSlot guarded area machine
  stackApart : ∀ area ∈ areas, area.disjoint (StackSlot.byteRange sp stackBytes)
  separate : areas.Pairwise ByteRange.disjoint

namespace CallShape

variable {call : Invocation} {arguments : List (BitVec 32)} {areas : List ByteRange}
  {pre : Machine → Prop} {image : ExecutableImage} {stackBytes : Nat} {resume sp : BitVec 32}
  {entry : Machine}

theorem admissible (shape : CallShape call arguments areas pre) (wellFormed : ImageWellFormed image)
    (loaded : ProgramLoaded image entry) (ready : MachineReady entry)
    (setup : CallSetup image resume sp stackBytes arguments entry)
    (available : AreasReady image.reserved sp stackBytes areas entry) (holds : pre entry) :
    call.Admissible image stackBytes resume sp entry := by
  obtain ⟨domain, bind⟩ := (shape.enters entry).mpr ⟨setup.args, holds⟩
  exact ⟨domain, bind, machineEntryOf (shape.layout domain) (setup.callEntry wellFormed loaded ready)
    ready.multiply loaded.2 setup.stackSlot.outsideLoads
    (fun area member => ⟨available.slots area member, available.stackApart area member⟩)
    available.separate (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil)⟩

theorem returns (shape : CallShape call arguments areas pre) (wellFormed : ImageWellFormed image)
    (correct : CorrectCall call.behavior image stackBytes)
    (loaded : ProgramLoaded image entry) (ready : MachineReady entry)
    (setup : CallSetup image resume sp stackBytes arguments entry)
    (available : AreasReady image.reserved sp stackBytes areas entry) (holds : pre entry) :
    ∃ count returned, call.Certified image stackBytes resume sp count entry returned :=
  Invocation.returns correct (shape.admissible wellFormed loaded ready setup available holds)

theorem ofAdmissible (shape : CallShape call arguments areas pre)
    (admissible : call.Admissible image stackBytes resume sp entry) :
    ProgramLoaded image entry ∧ MachineReady entry ∧
      CallSetup image resume sp stackBytes arguments entry ∧
      AreasReady image.reserved sp stackBytes areas entry ∧ pre entry := by
  obtain ⟨domain, bind, machineEntry⟩ := admissible
  obtain ⟨passes, holds⟩ := (shape.enters entry).mp ⟨domain, bind⟩
  obtain ⟨slots, separate⟩ := ownedSlotsOfEntry (shape.layout domain) machineEntry
  exact ⟨ProgramLoaded.ofEntry machineEntry, MachineReady.ofEntry machineEntry,
    CallSetup.ofCallEntry machineEntry.call (StackSlot.ofEntry machineEntry)
      (ReturnSite.ofEntry machineEntry) passes,
    ⟨fun area member => (slots area member).1, fun area member => (slots area member).2, separate⟩, holds⟩

/-- A certified call writes only its stack and the allocations it owns. -/
theorem unchanged {count : Nat} {returned : Machine} (shape : CallShape call arguments areas pre)
    (certified : call.Certified image stackBytes resume sp count entry returned) {byte : Nat}
    (notStack : ¬ (StackRange.below sp stackBytes).contains byte 1)
    (notArea : ∀ area ∈ areas, ¬ area.contains byte 1) :
    returned.mem[byte]? = entry.mem[byte]? :=
  callUnchanged (shape.layout certified.admissible.1) certified notStack notArea
    (fun _ member => absurd member List.not_mem_nil)

end CallShape

/-! ## Supplies that last -/

/-- The memory attributes and every byte of the guarded ranges are the same. -/
def Keeps (guarded : List ByteRange) (first second : Machine) : Prop :=
  SamePma first second ∧
    ∀ byte, (∃ range ∈ guarded, range.contains byte 1) → second.mem[byte]? = first.mem[byte]?

theorem Keeps.refl (guarded : List ByteRange) (machine : Machine) : Keeps guarded machine machine :=
  ⟨SamePma.refl _, fun _ _ => rfl⟩

theorem Keeps.trans {guarded : List ByteRange} {first second third : Machine}
    (left : Keeps guarded first second) (right : Keeps guarded second third) :
    Keeps guarded first third :=
  ⟨left.1.trans right.1, fun byte inside => (right.2 byte inside).trans (left.2 byte inside)⟩

/-- Every program in the guarded ranges stays loaded. -/
theorem Keeps.loaded {guarded : List ByteRange} {first second : Machine} (keeps : Keeps guarded first second)
    {image : ExecutableImage} (wellFormed : ImageWellFormed image)
    (covered : RangesCovered image.reserved guarded) (loaded : ProgramLoaded image first) :
    ProgramLoaded image second :=
  loaded.transfer wellFormed keeps.1 fun byte inside => keeps.2 byte (covered byte inside)

theorem outsideOf {first second : ByteRange} (apart : first.disjoint second) {byte : Nat}
    (inside : first.contains byte 1) : ¬ second.contains byte 1 := by
  simp only [ByteRange.disjoint, ByteRange.contains] at *
  omega

/-- What a caller needs for a call, apart from the data structure: the routine's
code, a stack and a return address. -/
structure CallSupplies (guarded : List ByteRange) (routine : Routine) (resume sp : BitVec 32)
    (areas : List ByteRange) (machine : Machine) : Prop where
  loaded : ProgramLoaded routine.image machine
  wellFormed : ImageWellFormed routine.image
  covered : RangesCovered routine.image.reserved guarded
  stack : StackSlot routine.image.allLoadRanges sp routine.stack machine
  stackApart : ∀ area ∈ areas, area.disjoint (StackSlot.byteRange sp routine.stack)
  stackOutside : ∀ range ∈ guarded, range.disjoint (StackSlot.byteRange sp routine.stack)
  returnSite : ReturnSite routine.image resume

namespace CallSupplies

variable {guarded : List ByteRange} {routine : Routine} {resume sp : BitVec 32} {areas : List ByteRange}
  {first second : Machine}

theorem kept (supplies : CallSupplies guarded routine resume sp areas first)
    (keeps : Keeps guarded first second) : CallSupplies guarded routine resume sp areas second :=
  { supplies with
    loaded := keeps.loaded supplies.wellFormed supplies.covered supplies.loaded
    stack := supplies.stack.ofPma keeps.1 }

/-- Setting the registers gives an ordinary entry. -/
theorem ready (supplies : CallSupplies guarded routine resume sp areas first)
    (ready : MachineReady first) (arguments : List (BitVec 32)) (supported : arguments.length ≤ 8) :
    CallReady guarded routine resume sp arguments areas
      (prepareRegisters first routine.image.entry resume sp arguments) :=
  ⟨supplies.loaded.transfer supplies.wellFormed (prepareRegisters_samePma _ _ _ _ _) fun _ _ => rfl,
    supplies.covered, CallSetup.ofPrepareRegisters ready supplies.stack supplies.returnSite supported,
    supplies.stackApart⟩

/-- The stack overlaps no guarded range. -/
theorem stackUnguarded (supplies : CallSupplies guarded routine resume sp areas first) {byte : Nat}
    (reserved : ∃ range ∈ guarded, range.contains byte 1) :
    ¬ (StackRange.below sp routine.stack).contains byte 1 := by
  obtain ⟨range, member, inside⟩ := reserved
  have apart := supplies.stackOutside range member
  have fits := supplies.stack.fits
  simp only [ByteRange.disjoint, ByteRange.contains, StackSlot.byteRange, StackRange.contains,
    StackRange.below] at *
  omega

end CallSupplies

theorem prepareRegisters_keeps (guarded : List ByteRange) (machine : Machine) (entry resume sp : BitVec 32)
    (arguments : List (BitVec 32)) :
    Keeps guarded machine (prepareRegisters machine entry resume sp arguments) :=
  ⟨prepareRegisters_samePma _ _ _ _ _, fun _ _ => rfl⟩

end Riscfree.RV32.Compose
