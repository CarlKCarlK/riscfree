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
import Riscfree.RV32.ABI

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
It takes a `Program` parameter in place of importing the implementation table.

- `CallEntry` fixes the routine's entry `PC` and `nextPC`, machine mode,
  aligned return address, integer registers, and fetchable program images.
  It gives the callee readable and writable bytes in the interval immediately below the
  16-byte-aligned entry stack pointer. The interval fits without wrapping
  and is disjoint from the code.
- `Premises` adds the argument register, input alignment, permissions and
  values, the M extension, and disjointness of the input words and the stack.
  The input address is nonzero and its one-past-the-end address fits in 32 bits.
- `Correct program stackBytes` specifies a first return, the result, the memory
  frame outside the stack, and preserved registers, including the stack
  pointer. Every retired step has an allowed data access (`StepAccess`). A
  store's every byte, at the effective address in the pre-step state, lies on
  the stack, even if the bytes already hold the stored value or a later store
  restores them. The routine's `AccessPolicy` allows each byte of a data load
  to come from the stack or the four input words.
  Instruction fetches are separate: only listed instructions retire. After
  every step, `sp` lies within the stack requirement below its entry value,
  inclusive (`StackRange.spWithin`). The entry pointer satisfies this bound
  by `StackRange.spAtTop`. Each
  step supplies the machine-mode facts that identify the effective address
  with the physical address.
- `Coverage program stackBytes` uses the same stack size as correctness. For
  `popcount128`, one placement must admit every 128-bit input.
- `Spec program` is `WithinStackBudget stackBudget (Correct program) (Coverage program)`:
  the reviewed `stackBudget` (64 bytes for `popcount128`) is at most
  `maxStackBudget`, and the proof chooses a stack size within it that
  satisfies `Correct` and `Coverage`. A leaf routine can choose zero. Every
  existential that feeds a premise of `Correct` must be bounded by a reviewed
  constant like this one; see `Riscfree/RV32/StackBudget.lean` for why.

For loads, `StepAccess.load` needs the base register's value and the bytes'
permission; `traceLoad` in the `popcount128` proof shows the pattern. For
stores, see `Step.sw` and `MachineState.storeWord` for writable memory
requirements, and `WordAt` for the stored bytes. `LinkedTrace.frame` derives
preservation outside the stack. An unchanged memory value alone cannot
establish that the instruction had no write.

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
   bounded traces with `LinkedTrace.append`. An exact count or bound can
   be a separate theorem, as `popcount128Steps` demonstrates.
5. **The final theorem**, `theorem <name>SailCorrect : Spec program`, turns the
   statement's entry state into a snapshot with `syncSelf` (in `Entry.lean`),
   chains the steps, and reads the result registers with `syncRead` and
   `syncReadPC`. Use `syncFrame` for preserved registers. Provide the stack
   size along with correctness and coverage.

## `Nonvacuity.lean`

Supply concrete premises for each execution path and invoke correctness
on those witnesses. Prove coverage for the linked table and the stack size
chosen by the correctness proof. In [the popcount128 witness proof](../proof/Routines/Popcount128/Nonvacuity.lean),
`coversEveryInput` splits an arbitrary 128-bit input into four words and
installs them in the witness machine. In the routine proof, `nonvacuousSteps`
applies the exact-count theorem to those machines and `nonvacuous` uses
the approved theorem to get witnesses and apply correctness.

`Witness.machine code data arguments` builds a machine with the code at
`Witness.codeBase`, the return address `Witness.returnTo`, the given data
words, and the given argument registers. `pcRead`, `nextPCRead`,
`argumentRead`, `mode`, `image`, `dataWord`, and `ramWord` (the `ram`
premise's form) prove the premises about it. Give a witness for each
execution path.

## The registry

`proof/Routines.lean` imports each routine's proof and lists the routine.

```lean
def registry : List Routine :=
  [ { symbol := "<symbol>"
      instructions := <Name>.instructions
      correctness := ``<Name>.<name>SailCorrect
      statement := ``<Name>.Spec
      nonvacuity := [``<Name>.nonvacuous] } ]
```

`just prove` checks that the correctness and decoding theorems name the
registered table. It also checks that a registered nonvacuity theorem for
that table uses correctness, and that the compiled library exports the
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

`Cargo.toml` compiles at `opt-level = "s"`, which optimizes for size.
Cargo's release default, `opt-level = 3`, can unroll loops into much longer
straight-line code, and `"z"` can move code into outlined helper functions
reached by tail calls. Keep the compiler profile pinned to reproduce the
linked bytes. A profile change needs a table and proof for its new bytes.
