<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Stack budget: closing the CANARY loophole

Status: proposal for owner review. Nothing here is implemented or approved.
The current approved statement (`Routines.Popcount128.Spec`, digest
`f08c29f3…8e52`) must not be published as the final starter specification.

## 1. The loophole, confirmed

Chat 3 added a volatile write of 42 to an unrelated `static mut CANARY` at
`0x80001f58` and proved the unchanged approved statement with
`stackBytes = 0x80002000`. Reproduced independently on the u8 baseline: the
linked code ends with `lui a2, 0x80002; zext.b a0, a1; li a1, 42;
sw a1, -0xa8(a2); ret`, and `just verify` passes every stage against the
approved digest. The implementation, its proof, and its modified nonvacuity
witness are preserved as `scripts/fixtures/starter-popcount128-canary-loophole.patch`.

### Root cause

The statement is `Spec code := ∃ stackBytes, Correct code stackBytes ∧
Coverage code stackBytes`. The prover chooses `stackBytes`, and the only
constraint on it is `CallEntry.stackFits : stackBytes ≤ sp`. Two weaknesses
follow from that one existential.

- **W1, a fixed address inside every stack.** For a stack of `S` bytes, the
  admissible regions are `[sp − S, sp)` with `S ≤ sp ≤ 2^32 − 16` and `sp`
  16-aligned. Every one of them contains `[2^32 − 16 − S, S)`, which is
  nonempty once `S > 2^31 − 8`. With `S = 0x80002000`, it contains
  `0x80001f58`, so the store is "inside the stack" for every caller the
  theorem covers, and the frame clause allows it.
- **W2, callers excluded through a prover-chosen premise.** The same choice
  restricts `Correct` to callers whose `sp` is at least 2 GiB and who supply
  2 GiB of writable memory. Every realistic caller is excluded, so the
  theorem says nothing about them. `Coverage` does not notice: it needs only
  one placement. This violates the rule "do not strengthen preconditions
  merely to simplify proofs", through a parameter the reviewer never sees.

The per-step write rule worked as designed: it checked the store's footprint
and found it inside the region that the statement itself declared private.

## 2. Does a maximum stack size alone close it?

It closes W1 for every kind of fixed or caller-relative address, provided the
bound is below about 2 GiB and the stack pointer stays universally
quantified:

- **Absolute address `A`.** If the budget `B ≤ 2^31 − 16`, some admissible
  caller has `A` outside its stack: take `sp = 2^32 − 16` when `A < 2^31`,
  or the smallest 16-aligned `sp ≥ B` (at most `2^31`) when `A ≥ 2^31`. A
  proof must cover that caller, so the store cannot be proved.
- **Address relative to the inputs, the code (`auipc`), or the return
  address.** These are quantified independently of `sp`, so the same
  argument applies.
- **Address at or above `sp` (the caller's frame).** It is outside the region
  by definition.

It does not close the following, and no bound can:

- **A small stack over real global data.** In a real system, the region
  `[sp − B, sp)` at a particular call can overlap `.bss`, `.data`, a heap, or
  even code when the stack is nearly exhausted or under-reserved. A routine
  that legitimately uses its whole budget then overwrites that data, and the
  statement allows it, because the statement promises only that memory
  outside the region is unchanged. This is an obligation on the integrator,
  not a loophole in the proof: reserve at least `B` free bytes below `sp` at
  every call. It must be stated as an assumption (section 5).
- **A reviewer approving a huge budget.** `B = 0x80002000` would reintroduce
  W1. The shared definition therefore carries a machine-checked bound
  (section 3).

## 3. Proposed statement

### Shared (proved once, used by every routine)

In `proof/Riscfree/RV32/StackBudget.lean`:

```lean
/-- The largest stack budget for which no address lies in every admissible
stack region. Above it, a fixed address can be "on the stack" for every caller. -/
def maxStackBudget : Nat := 2 ^ 31 - 16

/-- A reviewed behavioral statement: for some stack requirement within the
reviewed budget, the routine is correct for every caller that supplies that
much stack, and the coverage clause holds for it. -/
def WithinStackBudget (budget : Nat) (correct coverage : Nat → Prop) : Prop :=
  budget ≤ maxStackBudget ∧ ∃ stackBytes ≤ budget, correct stackBytes ∧ coverage stackBytes

/-- For every budget within `maxStackBudget`, no address lies in every admissible stack. -/
theorem noCommonStackAddress {budget : Nat} (bounded : budget ≤ maxStackBudget)
    (address : Nat) (inRange : address < 2 ^ 32) :
    ∃ stackPointer : BitVec 32, stackPointer.toNat % 16 = 0 ∧ budget ≤ stackPointer.toNat ∧
      ¬ StackContains stackPointer budget address 1

/-- The loophole, as a theorem: with the CANARY proof's stack size, every
admissible stack contains the CANARY address. -/
theorem canaryInEveryStack (stackPointer : BitVec 32) (aligned : stackPointer.toNat % 16 = 0)
    (fits : 0x80002000 ≤ stackPointer.toNat) :
    StackContains stackPointer 0x80002000 0x80001f58 1
```

Also in shared code: monotonicity lemmas showing that `CallEntry` and an
"outside the stack" premise for a larger stack imply the same for any smaller
one. With them, each routine proves a caller-facing corollary (below) without
new routine-specific reasoning.

### Per routine (`proof/Routines/Popcount128/Spec.lean`)

`Premises`, `ReturnsIn`, `Correct`, and `Coverage` are unchanged. The
statement becomes:

```lean
/-- Reviewed: the most stack, in bytes below the entry stack pointer, that any
caller must provide. Implementations may need less; none may need more. -/
def stackBudget : Nat := 64

def Spec (code : Code) : Prop :=
  WithinStackBudget stackBudget (Correct code) (Coverage code)
```

The reviewer reads and approves one number, `stackBudget`, as part of the
statement, so it is covered by the digest. The implementation's own requirement,
`stackBytes`, remains the prover's choice, but it can never exceed the
budget, and a smaller requirement only makes the guarantee stronger. The
current default needs 0 bytes and the stack-using fixture needs 16, so 64 leaves
room for variants. The owner chooses the value.

### What a caller gets (a corollary, not part of the approved text)

```lean
theorem popcount128ForBudget (spec : Spec code) :
    ∀ base returnAddress input stackPointer memory machine,
      Premises code base returnAddress input stackPointer stackBudget memory machine →
      ∃ count final, FirstReturn code base returnAddress stackPointer stackBudget count machine final ∧ …
```

Every caller that supplies `stackBudget` writable bytes below a 16-aligned
`sp`, with the other reviewed premises, gets the correct result, a preserved
register frame, and unchanged memory outside `[sp − stackBudget, sp)`.

## 4. Review of the shared stack and call contract

| Item | Finding | Proposal |
| --- | --- | --- |
| Prover-chosen `stackBytes` | W1 and W2 above | Bounded by a reviewed budget, with a shared cap |
| Other existentials (`count`, `final`, Coverage's placement and machines) | They appear only in conclusions or in coverage, never in a premise of the universally quantified `Correct`. Harmless | Rule: any existential that feeds a premise of `Correct` must be bounded by a reviewed constant. Add it to the starter's `AGENTS.md` and to `docs/assurance.md` |
| Per-step write rule (`StepWrites`) | Checks every store's footprint, so a volatile write of an unchanged value and a write later undone are both rejected | Keep. Add regression tests (section 6) |
| Coverage | Needs one placement. It cannot exclude callers by itself; exclusion happens only through premises | With the budget, the only exclusions are the reviewed shared premises (below). Optional strengthening: prove once, in shared code, that every layout meeting the stated layout conditions is realizable by some machine |
| Reviewed premises that exclude callers | Machine mode with MPRV clear; M extension; 16-aligned `sp` with a nonwrapping stack; inputs aligned, readable, and outside the stack; code outside the stack; return address outside the code | Intended. List them in the README's guarantee, as now |
| Reads | Unconstrained. Loads may touch any readable address, including memory-mapped I/O whose reads have side effects | Limitation for now. Option: a per-step read rule (loads only from the input words, the stack, and the linked image), which `popcount128` satisfies |
| Caller code, return address, globals inside `[sp − B, sp)` | Allowed to be overwritten, because the statement gives that region to the callee | Integrator assumption (section 5); stated as a corollary in the docs |
| Traps, CSRs, other harts, DMA, interrupts | Trap entry changes CSRs, which the register frame catches. Other agents are not modeled | Unchanged assumption |

### Should the stack be required to be disjoint from globals?

The model has no notion of global data: memory is bytes. A disjointness
premise would exclude callers without adding strength. The frame clause
already says that every byte outside the region keeps its value, so any
object outside the region is safe. The effective fix is to bound the region
and keep its position universally quantified, so the proof cannot depend on
any particular memory layout. I propose stating disjointness as the
integrator's obligation, with a documented corollary: "if a set of
addresses is disjoint from `[sp − stackBudget, sp)`, the call leaves it
unchanged."

## 5. Guarantees, limitations, and remaining assumptions

Guarantees, for every caller meeting the reviewed premises with at least
`stackBudget` writable bytes below `sp`:

- The call returns once, with `a0` equal to the popcount of the four words.
- Every register outside the ABI's caller-saved set keeps its value.
- No store, even one that leaves a value unchanged or is later undone, touches
  memory outside `[sp − stackBudget, sp)`.
- `stackBudget` is a reviewed number in the approved text, and it is at most
  `2^31 − 16`.

Limitations and assumptions:

- The integrator reserves `stackBudget` free bytes below `sp` at every call.
  Data inside that region may be overwritten.
- Reads are not constrained.
- Single hart, no DMA or interrupt handlers modifying memory during the call,
  and the pinned Sail model and the PMA configuration describe the hardware.
- The cap `2^31 − 16` prevents the "in every stack" trick, not unreasonable
  budgets. A reviewer should still question a budget much larger than the
  routine plausibly needs.

## 6. Regression tests

All are kernel-checked, and each test fails before the change and passes after:

1. **The CANARY fixture.** Under the old statement, its proof checks (kept as
   the documented weakness). Under the new statement, `just prove` rejects it,
   and a refutation `¬ Spec canaryInstructions` is proved: the Nonvacuity
   witness caller (stack at `0x4fc0..0x5000`) executes the store outside its
   stack.
2. **Shared-contract tests, independent of `popcount128`.** Each uses
   synthetic code with an admissible caller whose stack excludes the global:
   - a store of a constant to a fixed global;
   - a volatile store of the value the global already holds
     (`lw t0, G; sw t0, G`);
   - a store later undone (`lw t0, G; sw zero, G; sw t0, G`).

   For each, prove that no `CodeTrace` exists. As a positive control, prove
   that the same code storing to `sp − 4` has a trace.
3. **Budget enforcement.** A variant that needs more than `stackBudget` cannot
   be proved. Its refutation uses the caller with exactly `stackBudget` bytes.
4. **Legitimate stack use.** The stack-using fixture (16 bytes) still proves
   the unchanged reviewed statement.
5. **The bound.** `noCommonStackAddress`, and `canaryInEveryStack` showing why
   the bound is needed.

## 7. Implementation order, after the owner approves this design

1. Shared `StackBudget.lean` with its theorems and monotonicity lemmas.
2. The new `Spec`, the caller corollary, and updated nonvacuity (the
   existing witnesses already allow any stack up to 4096 bytes).
3. Update the default proof and both fixtures. Add the CANARY fixture's
   expected rejection and refutation, and the shared-contract regression
   tests.
4. Update the docs and the starter's `AGENTS.md` rule about existentials.
5. Compute the new digest and hand it to the owner for review and approval.
   Rerun the behavioral experiments, then CI and acceptance.

## 8. Status of sections 3–6 (implemented on `starter-export`)

- Shared: `proof/Riscfree/RV32/StackBudget.lean` (`maxStackBudget`,
  `WithinStackBudget`, `noCommonStackAddress`, `largeStackContainsAddress`,
  and the monotonicity lemmas). `FirstReturn.lean` replaces `StepWrites` with
  `StepAccess`: stores stay on the stack; loads read only the stack or bytes
  the statement declares `Readable`. Instruction fetches are governed
  separately, by the listed instruction addresses.
- `popcount128`: `stackBudget := 64`, `InputBytes` as the readable bytes, and
  the `forStackBudget` corollary with its nonvacuity. Candidate digest
  `f706d8c8…c7ee` (superseded once section 9 lands; not for approval).
- Regression tests: `proof/Riscfree/RV32/AccessTests.lean` (a store to a
  global, a volatile store of the value already there, a store later undone, a
  load from memory that is neither stack nor readable, a load of the routine's
  own code, and positive frame-slot and declared-byte cases). The experiments
  script applies `starter-popcount128-canary-ported.patch`, the CANARY
  implementation with its proof ported to the new contract, and requires two
  rejections: over budget (`stackBytes ≤ stackBudget` is false), and, with a
  64-byte stack, at the store (no `sp` puts `0x80001f58` inside the stack).
  Both alternative implementations, including the 16-byte stack one, prove
  the new statement.

## 9. Execution across helper images (proposed, not implemented)

At `opt-level = 0`, `popcount128` calls two ordinary Rust iterator helpers,
`into_iter` and `Iterator::next`, linked as separate functions just below it.
It uses 48 bytes of stack. Its tests pass under QEMU, but `CodeTrace` only
fetches from the routine's own table, so no proof can follow the calls; the
container's agent proved that obstruction in Lean. The other five levels (s,
z, 1, 2, 3; three distinct implementations) proved the earlier statement.

### Design

Separate what may execute from what may be read or written:

- **Execution:** a `Program` is the routine's image plus helper images, each
  a table at a byte offset from the routine's entry:

  ```lean
  structure Image where
    offset : Int          -- byte offset of its first instruction from the entry
    code : Code

  structure Program where
    routine : Code        -- entered at its first instruction
    helpers : List Image
  ```

  `CodeTrace` retires only listed instructions of these images, fetched at
  `base + offset + 4 * index`. `CallEntry` requires each image in memory as
  now (`CodeImage` at its address), the images to be pairwise disjoint, within
  the address space, and outside the stack, and the return address to be
  outside every image. So the first return is still the first time execution
  reaches the caller.
- **Data:** unchanged from section 3. Stores stay on the stack; loads read
  the stack or the declared readable bytes. Code images are not readable as
  data unless declared, and are never writable.
- **The reviewed statement** becomes `Spec : Program → Prop`. The helper
  tables, like the routine's table, are parameters, not reviewed text. One
  approved statement therefore covers every optimization level: each level
  supplies its own program, and the 48-byte level-0 stack fits the 64-byte
  budget.

### Checks outside the proof (not weakened)

- The registry gains each helper's linked symbol and table. The linked-byte
  check compares every image with its symbol's bytes, and checks that each
  helper's address minus the routine's address equals the offset the proof
  uses.
- The control-flow check (`transfers`) runs on every image. Branches stay
  within their image. Every call or `auipc`/`jalr` pair must land on the first
  instruction of a declared image. Every image must end with `ret`, a jump, or
  a tail call. The only remaining indirect jump, `ret`, returns either into a
  calling image (which the trace proves) or to the caller.
- The digest check accepts `Program → Prop` statements. The import rules
  (a specification may not import an implementation) are unchanged.
- Run `just draft-table <symbol>` for the routine and each linked helper.
  Declare each reachable helper image in the registry.

### Assumptions this adds

- Helpers are not separately specified. Their behavior is covered only as
  part of the routine's trace, under the same access rules and register frame.
- Each helper image is the exact linked code of a text symbol, checked
  byte for byte. Overlapping or self-modifying images are excluded by the
  premises and by the store rule.

### Order of work

1. Shared `Image`/`Program`, the multi-image `CodeImage`, `CodeTrace`, and
   `FirstReturn`. Witness machines that place several images.
2. Registry, `transfers`, `verifyRoutine`, the digest's statement-type
   check, and `draft-table`.
3. Port the default proof and the fixtures (single image, no helpers).
   Recover the container's three proved implementations and add level 0 as
   a fixture with helper images.
4. One candidate digest covering sections 3–9, for owner review and
   approval.

## 10. Three stack quantities

| Quantity | Source | Trusted? |
| --- | --- | --- |
| Local frame | The routine's prologue `addi sp, sp, -n` in the linked table, summed | No; reported for comparison |
| Proven requirement | A registered theorem `Correct <table> n` for a literal `n` | Yes; kernel-checked |
| Reviewed budget | `stackBudget` in the approved statement | Yes; approved by a person |

`Correct table n` bounds every stack byte the call reads or writes, across
the whole trace, including nested calls (once section 9 lands, also helper
frames). The registry entry's `stack` field names the theorem. `RoutineChecks`
requires its exact form, `n ≤ stackBudget`, and a registered nonvacuity
theorem that uses it, and `just verify` prints under the routine-checks stage:

```text
     popcount128: proven stack requirement 0 bytes, within the reviewed budget of 64 bytes (prologue frame 0 bytes, not proved)
```

A proven requirement of 0 means that no call touches the stack. Expected
values for the compiler experiments are 0 for "s", "z", 1, 2, and 3, and 48
for level 0. The local frame can differ from the requirement: it omits helper
frames and can include slots the routine never touches.

Rust's unstable `-Z emit-stack-sizes` with `llvm-readobj --stack-sizes`
needs a nightly compiler (or `RUSTC_BOOTSTRAP`), so the pinned stable
toolchain does not use it. An agent may use such output to choose a
candidate `n`, but only the theorem about the linked bytes counts.

## 11. Stack-pointer depth (implemented on `starter-export`)

The owner asked for the requirement to bound the stack pointer as well as
the bytes accessed, so that interrupt handlers sharing the stack and
embedded developers can rely on it. `CodeTrace.next` now requires
`StackDepth stackPointer stackBytes nextState`: after every step, `sp` lies
in `[sp_entry - stackBytes, sp_entry]`, inclusive. The entry state satisfies it
by `CallEntry.sp` (`StackDepth.atEntry`), and `CodeTrace.finalDepth` carries
it to every state a trace reaches. A proven requirement of 0 therefore means
that `sp` never moves and no stack byte is touched.

- Proofs whose snapshot leaves `sp` in the frame use `syncDepth`, from
  `syncFrame` and the entry premise. The stack-using fixture tracks `sp` and
  proves the bound at `addi sp, sp, -16` (exactly the bottom) and at the store.
- `AccessTests` adds `deepStackPointerRejected` (`sp` 32 bytes down against a
  16-byte requirement, with no memory touched), `raisedStackPointerRejected`,
  `bottomStackPointerAllowed` (the bound is inclusive), and
  `finalStateWithinDepth`.
- The CANARY fixture still fails only at the budget, and at the store with a
  64-byte stack, not at the depth evidence.

Minimality is not proved: the requirement is a sufficient bound (owner's
decision).

## 12. Candidate for human review

The candidate is [the Lean specification](../starter/proof/Routines/Popcount128/Spec.lean).
The same predicate accepts a single image or a routine with helper images
at fixed relative offsets. A code location is legal when its images fit in
the address space, are four-byte aligned and executable, and are pairwise
disjoint. The return address is aligned and outside all images. The program
text and the four input words are disjoint from the supplied stack.

- The shared machine layer defines `LinkedTrace`, per-instruction
  `StepAccess`, and stack ranges. An execution step fetches and decodes a
  listed word and carries the exact Sail retirement. A trace tracks the
  stack pointer in every state. A callee may have a private child range
  and permissions for named bytes in its caller's live frame.
- The RV32 integer ABI layer adds entry and return states, alignment rules,
  and the register frame. The call result is a positive, finite trace
  reaching the return address for the first time. It commits both
  `PC` and `nextPC` to that address and restores every modeled register
  outside the specified clobber set.
- The routine requires a nonzero, four-byte-aligned input pointer in
  `x10`, a representable `input + 16`, and readable, initialized
  little-endian words. The mode and M-extension premises apply to the
  pinned Sail model. A data load of 1, 2, or 4 bytes may read bytes from
  the stack or inputs. A store of those widths may write only within the
  proven stack range, even when its value is unchanged or later restored.
- Correctness returns the count in `x10`, restores the entry stack pointer,
  and preserves memory outside the stack. Coverage requires one fixed
  placement that realizes every 128-bit input at the same stack requirement.
  The 64-byte budget caps the requirement across the entire call, including
  helpers. The bound is sufficient for the linked program. It carries no
  minimality claim.
- The caller must supply memory it owns as stack. The model checks accessible
  stack bytes and separation from code and input, and has no independent
  inventory of a caller's other allocations. The contract proves behavior
  of the pinned Sail model under its platform assumptions.

The statement's dependency digest is independent of the implementation's
instruction tables and helper offsets. The registry binds each implementation
to that statement, its exact images and offsets, and its decoding,
correctness, stack, and nonvacuity theorems. Approval remains a human decision.

The fixtures cover the distinct `"z"`, unrolled, and level-0 binaries
alongside the default `"s"` binary. The pinned builds at levels 1, 2, and 3
share the unrolled table. The level-0 fixture keeps its compiler-generated
iterator symbols local to the linked routine and verifies both as helper
images. Its top-level frame is 32 bytes, and its proof bounds the cumulative
requirement by 48 bytes, including a helper's 16-byte private frame.
