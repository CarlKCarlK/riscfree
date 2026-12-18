import Riscfree.RV32.Compose.Prepare

/-!
# The parts of a contract that every data structure shares

A contract says that an operation accepts any valid state and returns a valid
state:

    Valid state entry ∧ CallReady guarded routine resume sp arguments areas entry →
      Returns call routine resume sp entry (Valid newState)

`Valid` belongs to the data structure. The rest is defined here: the linked
`Routine`, an ordinary entry to it, and its return.

A contract with premises that nobody can meet would say nothing. Two further
obligations are therefore part of what is registered, and their proofs are checked
with it:

* `AdmitsAll`: the contract accepts every call that the routine's own specification
  admits.
* `CoversLinked`: for every abstract state in the intended domain there is a machine
  that holds the linked code of all the operations and that state, and from which
  each operation can be called.

Only the obligations are stated here. The machines that meet them are in the proofs.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-! ## One call -/

/-- A routine's linked code, and the stack that its certificate needs. -/
structure Routine where
  image : ExecutableImage
  stack : Nat

/-- The routine's code is well formed and meets the specification `behavior`. -/
structure Routine.Meets {Arguments Input : Type} (routine : Routine)
    (behavior : Behavior Arguments Input) : Prop where
  wellFormed : ImageWellFormed routine.image
  correct : CorrectCall behavior routine.image routine.stack
  budget : routine.stack ≤ behavior.stackBudget

/-- `entry` is an ordinary entry to `routine`, with `arguments` in `a0`, `a1`,
and so on. The routine's code is loaded and guarded, and its stack is apart from
the `areas` that the call is about. How the caller reached `entry`, and what is
in its own registers and memory, is its own business. -/
structure CallReady (guarded : List ByteRange) (routine : Routine) (resume sp : BitVec 32)
    (arguments : List (BitVec 32)) (areas : List ByteRange) (entry : Machine) : Prop where
  loaded : ProgramLoaded routine.image entry
  covered : RangesCovered routine.image.reserved guarded
  setup : CallSetup routine.image resume sp routine.stack arguments entry
  stackApart : ∀ area ∈ areas, area.disjoint (StackSlot.byteRange sp routine.stack)

/-- From `entry` the call returns, as its specification and the shared machine
contract say, and the state it returns to satisfies `after`. -/
def Returns (call : Invocation) (routine : Routine) (resume sp : BitVec 32) (entry : Machine)
    (after : Machine → Prop) : Prop :=
  ∃ count returned,
    call.Certified routine.image routine.stack resume sp count entry returned ∧ after returned

/-! ## What a contract accepts -/

/-- A contract's condition on an entry, given the guarded ranges, the return address
and the stack pointer. -/
abbrev EntryCondition := List ByteRange → BitVec 32 → BitVec 32 → Machine → Prop

/-- The condition excludes no admissible call. -/
def AdmitsAll (call : Invocation) (routine : Routine) (accepts : EntryCondition) : Prop :=
  ∀ {resume sp entry}, call.Admissible routine.image routine.stack resume sp entry →
    accepts routine.image.reserved resume sp entry

/-- The contract of one call: from every accepted entry it returns as specified, in a
state that satisfies `after`, and no admissible call is left out. -/
structure CallContract (call : Invocation) (routine : Routine) (accepts : EntryCondition)
    (after : List ByteRange → Machine → Prop) : Prop where
  returns : ∀ {guarded resume sp entry}, accepts guarded resume sp entry →
    Returns call routine resume sp entry (after guarded)
  admitsAll : AdmitsAll call routine accepts

/-! ## The linked routines together -/

/-- A caller can prepare the entry by changing only the call registers.
Memory, PMAs and CSRs remain fixed. -/
def Enterable (guarded : List ByteRange) (machine : Machine) (accepts : EntryCondition) : Prop :=
  ∃ resume sp registers, accepts guarded resume sp { machine with regs := registers } ∧
    ∀ reg ∉ PreparedRegisters, registers.get? reg = machine.regs.get? reg

/-- For every abstract state in the domain, one machine holds the code of all the
routines and has the state `available`, with whatever the operations need. -/
def CoversLinked {State : Type} (domain : State → Prop) (routines : List Routine)
    (available : List ByteRange → State → Machine → Prop) : Prop :=
  ∃ guarded, (∀ routine ∈ routines, RangesCovered routine.image.reserved guarded) ∧
    ∀ state, domain state → ∃ machine,
      (∀ routine ∈ routines, ProgramLoaded routine.image machine) ∧ available guarded state machine

end Riscfree.RV32.Compose
