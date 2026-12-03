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
import Riscfree.RV32.CallContract

namespace Routines.<Name>

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

def instructions : Code :=
  [ ... ]  -- from `just draft-table`

theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table instructions [privilege, landingPad, misaRead, multiply]

def program : Program := ⟨instructions, []⟩

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

def linkedImage : ExecutableImage :=
  ⟨entryAddress, program, constantPool, reservedLoadRanges⟩

end Routines.<Name>
```

`decode_table` checks Sail's decoder in Lean's kernel. `just prove` checks
this theorem's type and compares the table's words to the linked bytes.
Use `nm -S` and `readelf -lWS` on the ELF produced by
`infrastructure/scripts/build_harness.py infrastructure/emulator` to find the
absolute entry, helper and constant addresses and the physical load ranges.
A helper has a symbol and an offset from the checked entry. The fixed image
includes the whole eligible constant section when present.

If the table contains the `unimp` trap placeholder, import `Riscfree.RV32.Trap`,
add `entry.1 ≠ trapWord →` before the decoding equality, and use
`decode_table_without_traps`. Use `Platform.fetchAndDecodeOrdinary` and prove
that each reached entry is ordinary. `trapStops` describes what happens if
execution reaches the trap word.

## `Spec.lean`: the statement

Read [the popcount128 specification](../proof/Routines/Popcount128/Spec.lean)
for a working example. Define `Spec : Behavior Arguments Input` independently
of the machine image. Its fields describe the reviewed stack budget, the
admissible abstract inputs, argument memory regions, the interpretation of
ABI arguments and initialized memory, and the postcondition.

The shared `MachineEntry` checks the ABI entry, loaded constants, stack and
separation from image-owned regions. `CorrectCall` quantifies over every
admissible caller, including input and stack locations. `CallResult` requires
a finite first return, preserved registers, a bounded stack pointer, and
authorization for each data access.

For loads, `StepAccess.load` needs the base register's value and the bytes'
permission; `traceLoad` in the `popcount128` proof shows the pattern. For
stores, see `Step.sw` and `MachineState.storeWord` for writable memory
requirements, and `WordAt` for the stored bytes. `LinkedTrace.frame` derives
preservation outside the authorized write regions. An unchanged memory value alone cannot
establish that the instruction had no write.

`just statement Routines.<Name>.Spec` prints, for review, the specification
and every riscfree definition the approval digest covers, such as
`MachineEntry`, `CallResult`, `MachineMode` and `CodeImage`. The Sail model
and Lean's library are digested but not printed. The reviewer runs `just approve-statement <symbol> Routines.<Name>.Spec`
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
   bounded traces with `LinkedTrace.append`. An exact count or bound can
   be a separate theorem, as `popcount128Steps` demonstrates.
5. **The final theorem**, `theorem <name>SailCorrect : VerifiedCall Spec linkedImage stackBytes`, turns the
   statement's entry state into a snapshot with `syncSelf` (in `Entry.lean`),
   chains the steps, and reads the result registers with `syncRead` and
   `syncReadPC`. Use `syncFrame` for preserved registers. Provide the stack
   size along with correctness and coverage.

## `Nonvacuity.lean`

Prove `CoversDomain Spec linkedImage stackBytes` for the same input domain,
entry predicate, image and bound as correctness. Also exhibit a value in the
domain. In [the popcount128 witness proof](../proof/Routines/Popcount128/Nonvacuity.lean),
`coversEveryInput` splits each 128-bit value into four words and realizes it in
a concrete machine at the checked entry. Show that each intended semantic
outcome and important boundary case can occur.

`Witness.machine code data arguments linkedImage.entry` builds a machine
with the linked code, the supplied data and argument registers, and return
address `Witness.returnTo`. The witness lemmas establish the relevant ABI
and memory facts.

## The registry

`proof/Routines.lean` imports and registers each routine's certificate.

```lean
def registry : List FixedRoutine :=
  [ { symbol := "<symbol>"
      image := <Name>.linkedImage
      theoremName := ``<Name>.<name>SailCorrect
      statement := ``<Name>.Spec
      decoding := ``<Name>.programDecodes } ]
```

The checker requires those exact names in the typed certificate and verifies
the image against the ELF. List helper symbols in the same order as the
image's helper tables.

## Register a counterexample

Import `Riscfree.RV32.ConcreteContract`. Build a `Witness.machine` loaded with
the linked instructions, any linked constants, and concrete caller data.
Prove `Admissible Spec linkedImage Spec.stackBudget …` for that starting
machine. Use `concrete_run` and the checked decoding table to prove a
`Concrete.Prefix`. Choose the endpoint for the violation you observed.

- At the first return, use `trace.rejectVerifiedReturn` with the return PC
  and a proof that the postcondition fails.
- At an out-of-budget stack state, use `trace.rejectVerifiedStack` with a proof
  that the stack pointer is outside the range for the full reviewed budget.
- Immediately before a forbidden data access, use `trace.rejectVerifiedLoad`
  or `trace.rejectVerifiedStore` with the Sail fetch, decode, and address
  register facts and a proof that the full-budget policy forbids the access.

State the theorem as `IncorrectCall Spec linkedImage`. It rules out
`VerifiedCall Spec linkedImage stackBytes` for every `stackBytes`.
In the routine's existing registry entry, set `theoremName` to the new theorem
and use the linked image, helper symbols, and decoding theorem for the
counterexample executable. Keep the approved `Spec`.

Run `just check-counterexamples`. It checks every registered certificate,
the approvals, the linked ELF, and the axiom audits, and succeeds when at
least one refutation passes. `just prove` and `just verify` report proven
incorrectness and fail after those checks pass.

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
