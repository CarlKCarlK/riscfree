# Proof guide

This guide explains the proof infrastructure and the shape of the four Lean
files that verify a routine. In the default starter, the proof of
`popcount128` in `proof/Routines/Popcount128/` and
`proof/Routines/Popcount128.lean` is a complete example of each. An
experiment workspace may hold other routines, and a proof-free workspace
holds approved specifications without proofs; its `README.md` says which.
Examples below that name `popcount128` proof files refer to the default
starter and may be absent here.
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
import Riscfree.RV32.DecodeFast
import Riscfree.RV32.CallContract

namespace Routines.<Name>

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

def instructions : Code :=
  [ ... ]  -- from `just draft-table`

theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast instructions [privilege, landingPad, misaRead, multiply]

def program : Program := ⟨instructions, []⟩

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

def linkedImage : ExecutableImage :=
  ⟨entryAddress, program, constantPool, protectedLoadRanges, writableStaticLoadRanges⟩

end Routines.<Name>
```

Use `just draft-table <symbol> decode` to draft the table and its decoding
proof together. `decode_table_fast` applies reusable Sail decoding theorems
and uses the existing checked decoder if the theorem does not apply. The
proof checks the exact Sail AST, including decoder precedence for prefetch
and non-temporal locality hints. The multiplication, division, and
remainder theorems require a readable `misa` with M enabled. `just prove`
checks this theorem's type and compares the table's words to the linked bytes.
Use `nm -S` and `readelf -lWS` on the ELF produced by
`infrastructure/scripts/build_harness.py infrastructure/emulator` to find the
absolute entry, helper and constant addresses and the physical load ranges.
A helper has a symbol and an offset from the checked entry. The fixed image
includes the whole eligible constant section when present.

If the table contains the `unimp` trap placeholder, import `Riscfree.RV32.Trap`,
add `entry.1 ≠ trapWord →` before the decoding equality, and use
`decode_table_fast_without_traps`. Use `Platform.fetchAndDecodeOrdinary` and prove
that each reached entry is ordinary. `trapStops` describes what happens if
execution reaches the trap word.

## `Spec.lean`: the statement

To develop a new specification interactively, give
[docs/specification-metaprompter.md](specification-metaprompter.md) to a
conversational AI; it will interview you on intended behavior, guide you
through English and Lean specification development, and generate prompts for
your coding agents.

Read an approved `Spec.lean` under `proof/Routines/`, such as the default
starter's `proof/Routines/Popcount128/Spec.lean`, for a working example.
Define `Spec : Behavior Placement Input` independently of the machine image.
Its fields describe the reviewed stack budget, the admissible abstract
inputs, argument memory regions, the interpretation of ABI arguments and
initialized memory, and the postcondition.

The shared `MachineEntry` checks the ABI entry, loaded constants, stack and
separation from image-owned regions. `CorrectCall` quantifies over every
admissible caller, including input and stack locations. `CallResult` requires
a finite first return, preserved registers, a bounded stack pointer, and
authorization for each data access.

For loads, `StepAccess.load` needs the base register's value and the bytes'
permission; `traceLoad` in the default starter's `popcount128` proof shows
the pattern. For
stores, see `Step.sw` and `MachineState.storeWord` for writable memory
requirements, and `WordAt` for the stored bytes. `LinkedTrace.frame` derives
preservation outside the authorized write regions. An unchanged memory value alone cannot
establish that the instruction had no write.

### Shared specification definitions (`proof/Riscfree/Spec/`)

When multiple routines share abstract types, memory-layout predicates, or
representation invariants, place those shared definitions under
`proof/Riscfree/Spec/<Topic>.lean` (namespace `Riscfree.Spec.<Topic>`).

- **Permitted imports:** `Riscfree.Spec.*` modules may import Lean/Mathlib/Sail
  libraries, `Riscfree.RV32.*`, `Riscfree.Memory.Model`, and other
  `Riscfree.Spec.*` modules. `StatementDigest` rejects any import of
  `Routines.*`, `Memory.*`, or `Helpers.*` anywhere in a specification's
  transitive closure.
- **Digests and re-approval:** Every definition in `Riscfree.Spec.*` that a
  routine's `Spec` depends on enters that routine's SHA-256 approval digest and
  review snapshot. `just statement` and `just review-statement` print the
  routine's `Spec` first, then `Riscfree.Spec.*`, then the shared machine
  contract (`Riscfree.RV32.*`). Editing a shared definition invalidates the
  approval of every routine that uses it and requires human re-approval.
- **Reset behavior:** `just reset-proof <symbol>` removes only that single
  routine's files, registry entry, and approval, leaving `proof/Riscfree/Spec/`
  intact so sibling routines are not broken. Remove an obsolete shared
  specification file explicitly (or restore the baseline with
  `just reset-experiment`).

### Specification review

Review the routine's specification together with the shared machine contract.

- **Argument aliasing.** State the required disjointness or allowed overlap
  between arguments in the routine's binding. The shared entry checks
  separation from the stack, restricts writable caller regions against
  reserved image ranges, and keeps owned allocations apart from each other.
  Other argument regions can still overlap each other.
- **Object and allocation ownership.** Account for the full extents of
  objects and their backing allocations, including unused capacity and bytes
  with neither read nor write permission. List each allocation the caller
  holds exclusively as one region with `owned := true`, and list the routine's
  grants as further regions that may overlap it. `owned` describes exclusively
  held, valid mutable memory under the supported machine model: the shared
  entry separates the allocation from the stack, every protected (executable or
  read-only) ELF load range (`ExecutableImage.reserved`), and every other owned
  allocation, and requires every naturally aligned access of width 1, 2 or 4
  within it to be readable and writable memory (`ByteRange.Accessible`). Owned
  and writable caller allocations **may** reside in writable static ELF
  segments (`.data` and `.bss`, `ExecutableImage.writableStatic`), including
  storage whose contents have changed since program initialization; unrelated
  static bytes outside write grants stay protected by `MemoryFrame`, and the
  stack remains disjoint from every ELF load segment (`allLoadRanges`).
  Ownership grants no access. Keep `read` and `write` as narrow as the routine
  needs on each input, including failure inputs, so ownership never widens what
  a routine may touch. A zero-size allocation needs no mapping. Do not mark
  read-only views owned: they may point into protected read-only image memory.
- **Address arithmetic.** Bound scaled indexes and sums in natural numbers
  before using machine addresses. A mathematical range may end at
  `2 ^ 32`. A one-past-end pointer that the RV32 code constructs or returns
  must be representable, so its address must be strictly below `2 ^ 32`.
- **Permissions by input and outcome.** Derive caller permissions from the
  bound input and cover what each path accesses. A failure path needs
  permission for any reads and writes before it fails. An input that must
  return an error still belongs in the domain.
- **Implicit permissions.** The shared policy already permits reads and
  writes within the call's stack range and reads within the checked constant
  pool. Include those permissions when reviewing any access restriction.
  Prove initialization separately for each read that requires it.
- **Constructor postconditions.** Establish the representation invariants
  subsequent operations require, including valid metadata, backing
  storage, and the initialized portion of the object. Check that each
  successful constructor outcome satisfies the next operation's premises.

### Specification composition (`proof/Routines/Composition/`)

Check concrete placement separately from typed coverage. A witness for every
abstract input can still choose one fixed address. Inspect `bind` for literal
addresses and unnecessary inequalities. Use ordinary RAM and writable static
witnesses where both matter. State a theorem over arbitrary placements when
the application relies on it.

Use the abstract input directly in `Behavior.regions` to size allocations and
access grants. In a vector, capacity determines the backing allocation and
the abstract contents determine the initialized prefix. A placement records
concrete locations such as metadata, backing storage, or an indirect result
slot. The abstract input supplies the actual operand values. For ordinary
RV32 register arguments, share the word encoding between `Behavior.bind`
and caller preparation using `Passes`, which requires the whole list to
fit in the eight argument registers. Keep `bind` as a predicate on the
machine so it can also describe stack arguments and other conventions.
Reuse target-specific Rust/RV32 layout primitives for alignment and option
returns. Give argument and result allocations names that identify their roles.
Read grants for `MaybeUninit` storage must stop at the initialized prefix.
Use the shared frame for final-state preservation outside writable regions
and the stack. State additional preservation inside writable regions when
a transition requires it. A shared stack frame grants access to its bytes
without recording which locals were initialized.

For a data structure, specify each operation from *any* valid state, and derive
results about sequences. [Structuring larger proofs](proof-architecture.md#composing-across-abstraction-boundaries)
gives the principle and the reasons. Keep four layers distinct:

1. **Shared representation invariants** (`proof/Riscfree/Spec/<Topic>.lean`):
   definitions shared across multiple `Spec.lean` files; part of each routine's
   approval digest.
2. **Composition obligations** (`proof/Routines/Composition/<Topic>.lean`):
   joint linked coverage and transition closure over the routine specifications.
   Use `Invocation.Admissible` as the entry condition. From each abstract
   input, one common machine must load the linked images and support the
   operations through ordinary register setup. For every certified return,
   prove the resulting representation and that each next operation can accept
   it with the call resources that its caller supplies. Register both
   obligations. Keep compatibility views, witnesses, and sequence proofs
   outside the reviewed declarations.
3. **Machine-code correctness** (`proof/Routines/<Name>.lean`): `VerifiedCall`
   proofs binding each routine's `Spec` to its exact linked ELF bytes.
4. **Consequences** (elsewhere under `proof/Routines/`): theorems about
   sequences, arbitrary callers, edits, relocation, reuse and lifecycles, derived
   from the contracts. They need no registration or approval.

Place composition statements in `proof/Routines/Composition/<Topic>.lean`, and
their proofs in another module under `proof/Routines/`. The checker rejects a
theorem in a composition module. Both stay outside
`proof/Riscfree/Spec/` and outside any individual routine's `Spec.lean` (so they
do not alter either routine's approval digest and are not deleted by
`just reset-proof <symbol>`).

State each guarantee as a `Prop` definition and register it in
`Routines.compositions`. Helpers may take parameters; a registered statement
must use them.

Compare the union of the review closures against the approved baseline.
Deduplicate by declaration name and digest, then subtract matching approved
declarations. Separate generated declarations from human-written ones.
Count nonblank source lines excluding comments, and explain changes by
purpose. Check for repeated facts across routine boundaries. A short front
page can still depend on several versions of a layout or transition.

Reviewers should inspect the contracts alongside `just review-statement` before
approving the routine specifications. Check that:

- **Any valid state is accepted.** The premise is the invariant, not a history.
  The invariant is strong enough for every operation and no stronger than
  callers can establish.
- **The result is valid, with its resources.** Each outcome, failures included,
  leaves the state and the resources that further operations need. These are
  conclusions, never premises.
- **Caller obligations are explicit and few:** arguments, stack, return address
  and loaded code for this call. What the caller did before is not restricted.
- **Nothing admissible is excluded.** Use `Invocation.Admissible` directly.
  Check that the coverage domain follows from the source types and the documented
  machine assumptions. The witness must supply the layout.

Then check that the theorems derived from them give the agreed guarantees:

- **Coverage:** continuous executions exist for every valid state and every
  sequence, finite or infinite. Consecutive machine states are connected by
  permitted caller steps, and concrete resources exist. Unconnected examples do
  not show this.
- **Correctness for every caller:** every execution whose calls start in valid
  states gives the specified results, from the routines' `VerifiedCall`
  certificates. `Riscfree.RV32.FirstReturn` (`FirstReturn`, `FirstReturn.unique`,
  `CorrectCall.observed`) connects a certificate to the machine's unique first
  return from an admissible entry state.

For a zero-stack operation, derive memory preservation from the write grants
and the stack bound carried by `Routine.Meets`. Review initialized read
regions independently of write grants and allocation ownership. Keep details
such as word-sized arithmetic normal forms in the proofs.

Run `just check-specs` to typecheck, source-audit, axiom-audit, and
closure-check `proof/Riscfree/Spec/`, `proof/Routines/*/Spec.lean`, and
`proof/Routines/Composition/` (including the dependencies of every statement
there, registered or not) **independently of machine-code proofs**,
`proof/Routines.lean`, approvals, Cargo, and QEMU (including right after
replacing Rust code, before reconciling obsolete registrations or approvals).

From the starter root, review and approve an existing routine with these
commands.

```sh
just review-statement popcount128
just approve-statement popcount128
```

The first command compares your working files with the copies saved at
approval time. It shows changes to the checked definitions first, then to the
sources and Lean dependency pins, including edits you have yet to commit.
If there is no saved snapshot, or it holds no saved review and the digest
changed, it prints the complete current review. You approve the explicit form.
The readable form and the quoted source are aids. If the command fails because
it cannot explain a changed digest, do not approve until the cause is known.

Start with the Rust function's intended behavior. For `popcount128`, check
that the domain accepts every 128-bit value, the argument points to four
read-only words, the returned count covers all four words, and the stack
budget is 64 bytes. In the shared contract, look at what the caller must
provide (`MachineEntry`) and what a successful call guarantees
(`CallResult`), especially the return, preserved registers, and permitted
memory accesses.

For a new specification or while its proof prevents the registry from
building, pass the file explicitly.

```sh
just review-statement popcount128 proof/Routines/Popcount128/Spec.lean
just statement proof/Routines/Popcount128/Spec.lean
just approve-statement popcount128 proof/Routines/Popcount128/Spec.lean
```

Each of these explicit forms also accepts `Routines.Popcount128.Spec` in
place of the file path. `just statement` prints the full review display
on demand. The approval command prints that display and asks the reviewer
to type the Rust symbol. It saves the exact working sources in
`proof/Routines/approval-snapshots/`, including any uncommitted edits.
Commit the snapshot with `proof/Routines/approved-statements.txt` so other
reviewers can use the same baseline. See [statement approval](assurance.md#the-statement-approval)
for what the digest covers. A registered
[composition statement](assurance.md#composition-statements) is reviewed and
approved by name with `just review-statement <name>` and
`just approve-statement <name>`. Approval requires registration. The reviewer can
[retire an obsolete approval](reader-workflow.md#retire-an-obsolete-statement-approval)
when removing or replacing an example. To share material for feedback,
see [Ask an outside agent for advice](reader-workflow.md#ask-an-outside-agent-for-advice).

## `<Name>.lean`: the proof

For routines that call a compiler helper such as `memmove`, see
[docs/compiler-helpers.md](compiler-helpers.md) for `just helper-bindings`,
`Helpers.Memmove.callAtSite`, and the non-leaf `WordContext` helpers.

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
   be a separate theorem, as `popcount128Steps` in the default starter
   demonstrates.
5. **The final theorem**, `theorem <name>SailCorrect : VerifiedCall Spec linkedImage stackBytes`, turns the
   statement's entry state into a snapshot with `syncSelf` (in `Entry.lean`),
   chains the steps, and reads the result registers with `syncRead` and
   `syncReadPC`. Use `syncFrame` for preserved registers. Provide the stack
   size along with correctness and coverage.

## Input coverage and domain satisfiability

Prove **input coverage** with `CoversDomain Spec linkedImage stackBytes`.
Use the same input domain, entry predicate, image, and stack bound as
correctness. Coverage requires an
admissible machine call for every approved abstract input. Domain
satisfiability requires at least one input in that domain. In the default
starter's witness proof,
`proof/Routines/Popcount128/Nonvacuity.lean`, `coversEveryInput` splits each
128-bit value into four words and realizes it in a concrete machine at the
checked entry. Show that each intended semantic outcome and important
boundary case can occur.

`Witness.machine code data arguments linkedImage.entry` builds a machine
with the linked code, the supplied data and argument registers, and return
address `Witness.returnTo`. Synchronizing a `Concrete.Snapshot` over a witness
frame (as `proof/Routines/Popcount128/Nonvacuity.lean` does) lets
`Concrete.System.callEntry` discharge `IntegerRegistersPresent` at once instead
of proving each register individually.

### Coverage helpers for `Concrete.Initial`

For routines with symbolic-length caller buffers, owned allocations, or helper
images, build entry states with `Concrete.Initial` (`Riscfree.RV32.Concrete`
and `Riscfree.RV32.ConcreteWitness`):

- **Entry registers (`Initial.readRegister` and `initial_register`).**
  In `initial.machine`, `x0` reads `0` (`Initial.readZero`), `ra` (`x1`) reads
  `initial.resume` (`Initial.valueRa`, `@[simp]`), `sp` (`x2`) reads
  `initial.stackTop` (`Initial.valueSp`, `@[simp]`), a listed register
  `(index, value) ∈ initial.registers` (with `index ≥ 3` and `initial.valid = true`)
  reads `value` (`Initial.valueListed`), and any other register with `index ≥ 3`
  reads `0` (`Initial.valueUnlisted`). For a `Spec.bind` goal
  `initial.machine.regs.get? Register.xN = some v` (`N ≥ 1`), use
  `by initial_register` inline:

  ```lean
  def initial (n : Nat) : Initial where
    image := linkedImage
    registers := [(10, bufAddr), (11, BitVec.ofNat 32 n)]

  example (n : Nat) : (initial n).machine.regs.get? Register.x10 = some bufAddr := by
    initial_register
  ```

- **Symbolic byte-map consistency (`Initial.validOfSegments` and `ImageSegmentsValid`).**
  When `initial.memory` is concrete and small (or empty), `concrete_layout` or
  `decide +kernel` is shortest. When `initial.memory` has symbolic-length
  buffers or large multi-image text, decide the image segments once (covering
  all `Program.images` as `Segment.words` and any constant pool, including
  non-word-multiple byte blocks, as `Segment.bytes`) and separate caller
  segments (`Segment.words` / `Segment.bytes`) from `linkedImage.reserved`
  with `omega`:

  ```lean
  theorem imageSegmentsCheck : ImageSegmentsValid linkedImage linkedImage.reserved := by
    image_segments_valid

  theorem valid (elems : List (BitVec 32)) (small : elems.length ≤ 2 ^ 29 - 1) :
      (initial elems).valid = true := by
    refine (initial elems).validOfSegments
      [Segment.words 0x80004000 (headerWords elems), Segment.words 4 elems]
      linkedImage.reserved (by simp [initial, Segment.words]) rfl imageSegmentsCheck
      ?_ ?_ ?_ ?_
    · -- dataValid: `Segment.wordsValid` / `Segment.bytesValid`
      ...
    · -- dataFits, dataApart, outside: `simp` and `omega`
      ...
  ```

  Unlike `decide` on `Initial.valid`, `Initial.validOfSegments` requires
  pairwise-disjoint segments and does not accept overlapping blocks that carry
  equal bytes.

- **Two-part layout (`ImageLayout` and `RegionLayout`).**
  When caller regions have symbolic sizes, avoid peeling `Bool` checks from
  `Initial.Layout`. Decide the input-independent image, return-address, and
  stack checks once with `image_layout`, prove `RegionLayout` directly in
  `Prop` form (`fits`, `stackApart`, `writesApart`, `allocations`,
  `allocationsSeparate`) with `omega`, and combine them with
  `Initial.Layout.ofParts` (`Initial.layout_iff` proves equivalence in both
  directions, and existing `concrete_layout` callers keep working):

  ```lean
  theorem imageChecks : ImageLayout linkedImage 0x80020000 0x80010000 Spec.stackBudget := by
    image_layout

  theorem layout (input : Input) (domain : Spec.domain input) :
      (initial input).Layout Spec.stackBudget (Spec.regions (arguments input) input) := by
    refine .ofParts (valid input domain) imageChecks ⟨?_, ?_, ?_, ?_, ?_⟩
    ...
  ```

For longer routines and helper calls, see [Structuring larger proofs](proof-architecture.md).
It explains generated instruction facts, block summaries, and layered
witness memory. The original popcount proof already establishes input coverage.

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

Use stable, unmangled names for intended library exports. The checker requires
their registration even if the harness's linker discards one. It skips an
unregistered global with valid Rust mangling only when the final executable
has no definition for it. Checked routines and their helpers still have
every linked control transfer checked.

## Register a counterexample

Start from the exact linked image and its `ProgramDecodes` proof. An
`Initial` witness loads the main routine, helpers, and constant pool from
that image. Set the argument registers and initialize the caller data and
any stack bytes the routine reads before writing them. Use `MemoryBlock.word`
for one little-endian word, `MemoryBlock.words` for consecutive words, or
a byte list for a non-word-sized block.

For popcount, import `Routines.Popcount128.ConcreteWitness`. Its
`initial` function sets the pointer and places the four input words in
memory. Its `admissible` theorem connects those words to the approved
`Spec`. For other routines, use `Initial.admissible` with their concrete
arguments, input, and proofs of `Behavior.domain` and `Behavior.bind`.
Use `by concrete_layout` for the layout argument when the image, registers,
memory, and caller regions are concrete.

Choose the endpoint that demonstrates the failure.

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

## Symbolic blocks

Use `symbolic_run` to compose checked edges when you know the length of
a block. In this example, AND masks x13 with x17, then SUB subtracts that
updated x13 from x15. The `WordContext` supplies the table's linked
fetch and decode facts. Both instructions leave x2 unchanged, so the
same stack bounds apply at every edge.

```lean
import Riscfree.RV32.SymbolicContinuation

open Riscfree.RV32 Riscfree.RV32.Symbolic
open LeanRV32D LeanRV32D.Functions RV32IM
open Concrete (Snapshot)

private def maskSubtract (base : BitVec 32) : LinkedImage :=
  ⟨base, [(0x0116f6b3, .RTYPE (reg 17, reg 13, reg 13, .AND)),
    (0x40d787b3, .RTYPE (reg 13, reg 15, reg 15, .SUB))]⟩

private def result (start : Snapshot) : Snapshot :=
  let masked := start.value 13 &&& start.value 17
  (start.write 4 13 masked).write 8 15 (start.value 15 - masked)

example {base stop : BitVec 32} {frame : Machine} {policy : AccessPolicy}
    {range : StackRange}
    (context : WordContext (maskSubtract base) policy stop frame)
    (registers : Fin 32 → BitVec 32)
    (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high) :
    LinkedTrace [maskSubtract base] range policy stop 2
      (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base frame (result ⟨0, registers⟩)) := by
  symbolic_run from 0 for 2 via index =>
    symbolic_pure context at index
    all_goals exact spWithinSync low high

example (start : Snapshot) :
    (result start).value 2 = start.value 2 ∧
    (result start).value 15 = start.value 15 - (start.value 13 &&& start.value 17) := by
  unfold result
  constructor <;> symbolic_regs
```

If your proof already uses a custom snapshot, keep its existing
`RegisterView`. On an individual Sail step, pass your checked fetch and
decode facts and the snapshot's `Writes` proof to
`symbolic_alu fetched, decoded with update`. See
[Symbolic block proofs](symbolic-execution.md) for memory edges,
continuations, and diagnostics.

## Address arithmetic and layout

Use [`Riscfree.RV32.Address`](../proof/Riscfree/RV32/Address.lean) when a
bitvector calculation represents an address in a natural-number layout.
Start with the bound from the buffer, stack, or memory premise.

- `Address.addOffsetToNat` converts a base plus a natural byte offset when
  the sum is strictly below the address limit.
- `Address.indexedOffsetToNat` derives that bound from the array extent, a
  valid index, and an offset inside the slot. `Address.slotEnd_le` and
  `Address.offset_lt` let you compose the bounds in separate steps.
- `Address.frameOffsetToNat` handles a bounded subtraction from the stack
  pointer followed by an offset. If the instruction uses addition of a
  two's-complement constant, rewrite it to subtraction first.
- Address representability and access permission are separate. An array's
  one-past-end address may equal `2 ^ 32`. A stack frame's upper endpoint
  can be an admissible stack pointer. For a load or store, also prove
  alignment, the full access width, and the appropriate permission.

These examples use the same imports as the layout and call proofs:

```lean
import Riscfree.RV32.Address
import Riscfree.RV32.CallContract

open Riscfree.RV32

example (base : BitVec 32) {count index : Nat}
    (fits : base.toNat + 8 * count ≤ 2 ^ 32) (inBounds : index < count) :
    (base + BitVec.ofNat 32 (8 * index + 4)).toNat = base.toNat + 8 * index + 4 :=
  Address.indexedOffsetToNat fits inBounds (by decide)

example (sp : BitVec 32) (fits : 16 ≤ sp.toNat) :
    (sp + 0xfffffff0#32 + 12#32).toNat = sp.toNat - 16 + 12 := by
  have lowered : sp + 0xfffffff0#32 = sp - 16#32 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [lowered]
  exact Address.frameOffsetToNat fits (by decide)
```

### Arithmetic side conditions

Expose the relevant definition with `simp only` or `rw`, then try
`omega` on the resulting natural-number inequalities. Name the facts
you need from structures. For example, bring `header.fits` into scope
explicitly if the arithmetic needs the header's extent.

```lean
example (range : StackRange) {address : Nat}
    (low : range.low ≤ address) (high : address + 4 ≤ range.high) :
    range.contains (address + 1) 2 := by
  simp only [StackRange.contains]
  omega
```

For a closed decidable proposition, use `decide`. In a counterexample
proof, combine it with the layout lemma that identifies the violated
bound:

```lean
example : ¬ (StackRange.below 0x5000 64).contains 0 4 :=
  StackRange.notContainsOfBelow (by decide)
```

### Discover a `grind` proof and record its dependencies

The pinned Lean provides `lia`, the standalone linear integer
arithmetic solver used by `grind`. Try it on exposed linear arithmetic.
Use `grind` when the goal also needs to combine equalities, propositions,
or instantiated lemmas. Supply the relevant definitions and facts by name.

Use `grind?` to see which lemmas a successful run used. For example:

```lean
example {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (apart : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩ := by
  grind? [ByteRange.disjoint]
```

On the pin this yields an explicit proof:

```lean
example {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (apart : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩ := by
  grind only [ByteRange.disjoint]
```

In routine proofs, a named result such as `ByteRange.disjointBelow le
fits apart` states the intent directly. When keeping an automation proof,
prefer the named lemma list if a suggestion also includes case anchors.
`grind only` limits the E-matching theorem set. The tactic still depends
on its normalization and solvers, and the explicit lemmas must keep their
statements. Use `simp only` for a similar reason when unfolding layout
definitions. Prefer local lemma lists over global `[simp]` or `[grind]`
registrations added to solve one proof. Rebuild the explicit proof and
run kernel replay before relying on it.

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
- **One tactic proof per independent fact.** Do not combine several independent
  concrete cases (such as reading four separate input words from memory) inside
  one `rcases … <;>` tactic block; Lean's kernel can suffer severe
  definitional-equality blowups during elaboration and independent replay. Put
  each case in its own small theorem with an explicit type signature (as `word0`
  through `word3` in `proof/Routines/Popcount128/Nonvacuity.lean` do) and let
  the dispatching theorem call them.
- **Warnings are errors.** Unused `simp` arguments, `tac1 <;> tac2` when only
  one goal remains, and tactics run on zero remaining goals fail the build
  under `-DwarningAsError=true`; trim `simp` lists and use `;` or `try` only
  where multiple goals genuinely remain.
- **`decide +kernel` and free variables.** `decide +kernel` rejects any goal
  whose type mentions a free variable (such as `(initial input).image`), even
  if it reduces to a constant. Prove input-independent image facts once as
  top-level theorems (with `image_layout` or `image_segments_valid`) or use
  `show ... by decide +kernel` over the concrete `linkedImage`.
- A routine that the test cases never call is removed by the linker, and
  `just prove` then reports that its symbol is missing.

## Compiler settings

`just test` and the QEMU harness use the same Rust library and test cases.
The harness builds the library as a Cargo path dependency and uses the
workspace's pinned release profile without LTO. Verification extracts the
routine object from the archive reported by Cargo and checks the final ELF.
`just verify` runs that checked ELF directly under QEMU.

Use a stable symbol such as `#[unsafe(export_name = "counter_add")]` to
register an ordinary Rust method for verification. The test cases can call
the method through its normal Rust API. Set `PANIC_USES_TRAP` in the test
cases to choose the machine trap for intentional-panic examples. Ordinary
examples use `false` to print an assertion or panic message.

`Cargo.toml` compiles at `opt-level = "s"`, which optimizes for size.
Cargo's release default, `opt-level = 3`, can unroll loops into much longer
straight-line code, and `"z"` can move code into outlined helper functions
reached by tail calls. Keep the compiler profile pinned to reproduce the
linked bytes. A profile change needs a table and proof for its new bytes.
