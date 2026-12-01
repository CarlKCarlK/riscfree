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
import Riscfree.RV32.FirstReturn

namespace Routines.<Name>

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

def instructions : Code :=
  [ ... ]  -- from `just draft-table`

theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table instructions [privilege, landingPad, misaRead, multiply]

end Routines.<Name>
```

`decode_table` checks Sail's decoder in Lean's kernel. `just prove` checks
this theorem's type and compares the table's words to the linked bytes.

If the table contains the `unimp` trap placeholder, import `Riscfree.RV32.Trap`,
add `entry.1 ≠ trapWord →` before the decoding equality, and use
`decode_table_without_traps`. Use `Platform.fetchAndDecodeOrdinary` and prove
that each reached entry is ordinary. `trapStops` describes what happens if
execution reaches the trap word.

## `Spec.lean`: the statement

Read [the popcount128 specification](../proof/Routines/Popcount128/Spec.lean)
for a working example. This module imports the shared machine definitions.
It takes a `Code` parameter in place of importing the implementation table.

- `Premises code` describes the ABI entry state, the logical inputs, their
  memory requirements, the platform, and the loaded code image.
- `Spec code` says what a valid call guarantees. For a leaf routine,
  `FirstReturn` describes a positive, finite trace through the code that
  ends at the caller address. Specify the result, memory effects, and
  preserved registers.
- `Coverage code` states which logical inputs must have witnesses for the
  premises with this image. For `popcount128`, one placement must admit
  every 128-bit pattern.

`MachineMode` includes the aligned return address in `ra`, with Sail's
privilege and configuration requirements. `CodeImage` describes aligned,
fetchable code words. The `ram` field of `Platform` gives a form for
readable data words, including the PMA permissions, alignment, and contents.
For stores, see `Step.sw` and `MachineState.storeWord` for writable memory
requirements, and `WordAt` for the stored bytes.

`just statement Routines.<Name>.Spec` prints the elaborated predicates for
review. The reviewer runs `just approve-statement <symbol> Routines.<Name>.Spec`
to record the digest described in [Assurance](assurance.md#the-statement-approval).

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
4. **Loops**: state an invariant for the remaining iterations. Compose
   bounded traces with `CodeTrace.append`. An exact count or bound can
   be a separate theorem, as `popcount128Steps` demonstrates.
5. **The final theorem**, `theorem <name>SailCorrect : Spec instructions`, turns the
   statement's entry state into a snapshot with `syncSelf` (in `Entry.lean`),
   chains the steps, and reads the result registers with `syncRead` and
   `syncReadPC`. The frame conclusion uses `syncFrame`.

## `Nonvacuity.lean`

Supply concrete premises for each execution path and invoke correctness
on those witnesses. Prove the reviewed coverage predicate for the linked
table as well. In [the popcount128 witness proof](../proof/Routines/Popcount128/Nonvacuity.lean),
`coversEveryInput` splits an arbitrary 128-bit input into four words and
installs them in the witness machine. `nonvacuous` applies the correctness
theorem to these machines.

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
      nonvacuity := [``<Name>.Nonvacuity.coversInputs,
        ``<Name>.Nonvacuity.nonvacuous] } ]
```

`just prove` checks that correctness, decoding, and coverage name the
registered table. It also checks that a nonvacuity theorem for that table
uses correctness, and that the compiled library exports the registered
symbols.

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

`Cargo.toml` compiles at `opt-level = "s"`, which optimizes for size.
Cargo's release default, `opt-level = 3`, can unroll loops into much longer
straight-line code, and `"z"` can move code into outlined helper functions
reached by tail calls. Keep the compiler profile pinned to reproduce the
linked bytes. A profile change needs a table and proof for its new bytes.
