# Proof guide

This guide explains the proof infrastructure and the shape of the four Lean
files that verify a routine. The starter's proof of `popcount128`, in
`proof/Routines/Popcount128/` and `proof/Routines/Popcount128.lean`, is a
complete example of each (until `just reset-proof popcount128` removes it).
Names in angle brackets, such as `<Name>`, are placeholders.

## The model

The proofs use the Sail RISC-V model, translated to Lean. A `Machine` is a
Sail state: registers, byte memory, and bookkeeping. `Riscfree.RV32.step`
fetches, decodes, and executes one instruction; `Riscfree.RV32.run n` takes
`n` steps and returns `none` if any step fails. A theorem that ends with
`run n machine = some final` therefore states that `n` instructions run
without a fault and describes `final`.

Import `Riscfree.RV32.Instructions` for the reusable step lemmas. They connect
Sail execution to register, PC, and memory updates, using Pico FV equivalence
theorems where their premises fit. See [Supported instructions](supported-instructions.md)
for all 45 mnemonics, their step lemmas, and the execution assumptions.

## `Code.lean`: the table

`just draft-table <symbol>` prints the linked words, each with the Sail AST
it decodes to. Paste it into a file of this shape:

```lean
import Riscfree.RV32.Decode

namespace Routines.<Name>

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

def instructions : List (BitVec 32 × instruction) :=
  [ ... ]  -- from `just draft-table`

theorem linkedWordsDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ∀ entry ∈ instructions, ext_decode entry.1 state = .ok entry.2 state := by
  decode_table instructions [privilege, landingPad]

end Routines.<Name>
```

`decode_table` runs Sail's decoder in Lean's kernel, so a wrong entry fails
to build. `just prove` separately checks that the words are exactly the linked
bytes, so neither check trusts the drafting script or a disassembler. Sail
decodes `mul`, `div`, and `rem` only when `misa.M` is set: add the premises
`(misaRead : Sail.readReg Register.misa state = .ok misa state)` and
`(multiply : _get_Misa_M misa = 1#1)`, and pass both to `decode_table`.

If the table contains the `unimp` trap placeholder, import `Riscfree.RV32.Trap`,
add `entry.1 ≠ trapWord →` before the decoding equality, and use
`decode_table_without_traps`. Use `Platform.fetchAndDecodeOrdinary` and prove
that each reached entry is ordinary. `trapStops` describes what happens if
execution reaches the trap word.

## `Spec.lean`: the statement

This file is what a person reviews and approves. Its shape:

```lean
import Routines.<Name>.Code
import Riscfree.RV32.Fetch

namespace Routines.<Name>

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

-- A call of the routine at `base`.
structure Premises (base returnAddress <arguments> : BitVec 32) (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  -- one field per argument register, memory word, and machine feature
  mode : MachineMode machine returnAddress
  image : CodeImage instructions base machine

-- What the call guarantees.
def Conclusion (returnAddress <arguments> : BitVec 32) (machine : Machine) : Prop :=
  ∃ final, run <count> machine = some final ∧
    final.regs.get? Register.PC = some returnAddress ∧
    -- the result registers, memory, and the registers that keep their values
    ...

def Spec : Prop :=
  ∀ (base returnAddress <arguments> : BitVec 32) (machine : Machine),
    Premises base returnAddress <arguments> machine →
      Conclusion returnAddress <arguments> machine

end Routines.<Name>
```

The definitions it builds on:

- `MachineMode` (in `Fetch.lean`) states machine mode, `MPRV` clear, landing
  pads and the host interface disabled, readable `misa` and `mseccfg`, and a
  word-aligned return address in `ra`.
- `CodeImage instructions base machine` states that the words lie at `base`,
  word-aligned, and that the PMA lets Sail fetch them. Instruction fetch is
  then derived from Sail's semantics, not assumed.
- `nextPC = base` is Sail bookkeeping: Sail sets `PC := nextPC` whenever an
  instruction retires, so the two agree at every instruction boundary.
- Memory a routine reads needs a premise that each word is readable and
  holds its value. Use the form of the `ram` field of `Platform` (in
  `Platform.lean`): for each address, the PMA region is readable, the
  address is aligned, and the four bytes hold the word, little-endian.
  `Platform.ofCodeImage` takes such premises directly.
- Memory a routine writes needs a writable premise; see `Step.sw` and
  `MachineState.storeWord` in `Store.lean` and `Fetch.lean`, and `WordAt`
  for the stored words.
- State only what the routine needs, and cover every legitimate input.

`just statement Routines.<Name>.Spec` prints the elaborated statement for
review. `just approve-statement Routines.<Name>.Spec` records its digest,
which covers the statement and every definition of this project it reaches,
including the instruction table. `just prove` fails if any of them changes
afterwards.

## `<Name>.lean`: the proof

1. A **snapshot** structure holds the relative PC and the registers the
   routine writes; its `RegisterView` instance names them. `sync base frame
   state` writes a snapshot over a Sail frame. Registers the routine only
   reads stay in the frame and are read with `syncReadFrame`.
2. **`Platform`** packages the premises the step lemmas use.
   `Platform.ofCodeImage mode image ram` builds it from the statement's
   premises; `ram` lists the data words the routine reads.
3. **One lemma per instruction**: `platform.fetchAndDecode` selects the word
   and its decoding, and a step lemma (`Step.add`, `Step.addi`,
   `platform.lw`, `platform.bne`, `platform.ret`, ...) gives the next
   snapshot. The `advance [viewPc, atPC]` tactic discharges the snapshot
   bookkeeping.
4. **Loops**: state an invariant indexed by the remaining iterations and use
   `RV32.runCountdown`; `RV32.runAdd` splits a run into phases.
5. **The final theorem**, `theorem <name>SailCorrect : Spec`, turns the
   statement's entry state into a snapshot with `syncSelf` (in `Entry.lean`),
   chains the steps, and reads the result registers with `syncRead` and
   `syncReadPC`. The frame conclusion uses `syncFrame`.

## `Nonvacuity.lean`

A conditional theorem is vacuous if no machine satisfies its premises. This
file proves that some do:

```lean
import Routines.<Name>
import Riscfree.RV32.Witness

namespace Routines.<Name>.Nonvacuity

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness

-- The bundle invokes the theorem.
theorem Premises.conclusion ... (premises : Premises ...) : Conclusion ... :=
  <name>SailCorrect ... premises

-- Concrete machines that satisfy the bundle, one family per execution path.
def witness ... : Machine := machine instructions <data words> <argument registers>
theorem satisfiable ... : Premises codeBase returnTo ... (witness ...) where ...
theorem nonvacuous ... : Conclusion returnTo ... (witness ...) :=
  Premises.conclusion (satisfiable ...)

end Routines.<Name>.Nonvacuity
```

`Witness.machine code data arguments` builds a machine with the code at
`Witness.codeBase`, the return address `Witness.returnTo`, the given data
words, and the given argument registers. `pcRead`, `nextPCRead`,
`argumentRead`, `mode`, `image`, `dataWord`, and `ramWord` (the `ram`
premise's form) prove the premises about it. Give a witness for each
execution path.

## The registry

`proof/Routines.lean` imports each routine's proof and nonvacuity modules and
lists the routine:

```lean
def registry : List Routine :=
  [ { symbol := "<symbol>"
      instructions := <Name>.instructions
      correctness := ``<Name>.<name>SailCorrect
      statement := ``<Name>.Spec
      nonvacuity := [``<Name>.Nonvacuity.nonvacuous] } ]
```

`just prove` checks that the correctness theorem states exactly `Spec`, that
`Spec` mentions the listed table, that the nonvacuity theorems use the
correctness theorem, and that the `routines` object exports exactly the
registered symbols.

## Pitfalls

- `read_xreg 10` and `Sail.readReg Register.x10` are the same read, but the
  first has a type cast. Convert with a type ascription:
  `(readReg_succ.mpr stored : Sail.readReg Register.x10 machine = .ok value machine)`.
- Structure literals for snapshots often need a type ascription:
  `({ pc := 4, a0 := value } : Snapshot)`.
- `simp` does not see through a `let`; state intermediate snapshots with
  `have ... : step ... = some (sync base machine (...))` instead.
- A `MachineMode` machine has a `misa`, but not necessarily with M set; a
  routine that uses `mul` needs a statement premise for it.
- Use the step lemmas listed in [Supported instructions](supported-instructions.md).
  Check the operand and platform premises before adding a new lemma.
- Long tables need `set_option maxRecDepth` and `maxHeartbeats` on the
  decoding theorem; the decoding of 64 words takes about three minutes.
- A routine that the test cases never call is removed by the linker, and
  `just prove` then reports that its symbol is missing.

## Compiler settings

`routines/Cargo.toml` compiles at `opt-level = "s"`, which optimizes for size.
Cargo's release default, `opt-level = 3`, can unroll loops into much longer
straight-line code, and `"z"` can move code into outlined helper functions
reached by tail calls. Each setting is a different program with a different
proof. Choose it before the statement is approved.
