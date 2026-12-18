# Agent guide: verifying compiled Rust with Lean

This repository proves, in Lean, that the machine code the Rust compiler
produces for a function meets a specification. The proof is about the exact
linked bytes, executed on the Sail RISC-V model, not about the Rust source.

The default starter holds one function, `popcount128` in `src/lib.rs`, with
test cases and a complete, approved proof in `proof/Routines/Popcount128/`
and `proof/Routines/Popcount128.lean`. An experiment workspace may hold other
functions instead, and a proof-free experiment workspace keeps the approved
specifications but has no proofs; its `README.md` describes the workspace.
A person may also run `just reset-proof <symbol>`, which removes the
statement, proof, table, input coverage proof, registry entry, and approval.
If the exercise starts from English, agree on the behavior before writing a
Lean statement. Have the person approve that statement, then prove it and
establish input coverage. If an approved statement is already present, keep
it and prove it. The same steps verify a new function. `docs/proof-guide.md`
explains the infrastructure and gives the shape of each file you write.
Use the [reader workflow guide](docs/reader-workflow.md) to start a separate
project or prepare material for an outside advisor.

Do not look for, inspect, or retrieve previous solutions or previously
approved specifications from outside the current working tree—whether
proof files are absent or you are replacing, modifying, or refuting an
existing proof—unless the person explicitly asks you to. This includes
Git history (`git log`, `git show`, `git reflog`), other branches or
tags, sibling checkouts, container image layers, release bundles,
archives, or remote repositories such as `riscfree`. Ordinary Git
operations on your own current work (`git status`, `git diff`,
`git add`, `git commit`, etc.) are fine.

## Where commands run

Before elaborating untrusted build inputs, use an isolated environment with
no secrets or network access and keep the trusted verification inputs
read-only. The source audit, axiom audit and kernel replay have separate
roles. See [Build-time code and isolation](docs/assurance.md#build-time-code-and-isolation).

Run `just` commands where the pinned tools are: inside the starter's
container (a Dev Container or Codespace terminal, or
`docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/workspace" ghcr.io/carlkcarlk/riscfree-starter:<version> just <command>`
from the repository root), or on a native installation
(`docs/native-install.md`). Do not install other toolchain versions.

## Three kinds of success

Keep them apart, in what you run and in what you report:

- `just setup` passing means the tools, the proof infrastructure, and the QEMU
  executable build and pass their own checks. It verifies no routine, and it
  lists any routine that has no proof.
- `just test` and `just emulate` passing mean the test cases pass, natively
  with `cargo test` and on the linked RISC-V code under QEMU. Tests are not a
  proof.
- `just prove` passing means every routine is verified. It fails while any
  function that `src/lib.rs` exports lacks an approved statement and a proof.

## What you add for a routine

| Piece | Where |
| --- | --- |
| Shared specification definitions (multi-routine, optional) | `proof/Riscfree/Spec/<Topic>.lean` |
| The instruction table and its decoding theorem | `proof/Routines/<Name>/Code.lean`, drafted by `just draft-table` |
| The statement to be reviewed | `proof/Routines/<Name>/Spec.lean` |
| Contracts of operations that work together, without proofs (multi-routine, optional) | `proof/Routines/Composition/<Topic>.lean` |
| The proof | `proof/Routines/<Name>.lean` |
| Input coverage and domain satisfiability | `proof/Routines/<Name>/` (existing examples use `Nonvacuity.lean`) |
| The registry entry | `proof/Routines.lean` |

Add the routine's cases to `tests/integration.rs` and call them from
`run`. Native tests and the QEMU harness call the same Rust library.
Use a stable export name for each verified entry.

Keep the specification natural and state each necessary fact once across its
transitive dependencies. Cover every valid Rust input under the documented
machine and calling convention. Prefer a longer proof over any loss of
coverage, invariant restoration or resources needed by the next operation.
Use a shared representation across element layouts. Derive memory frames
from the grants and verified stack budget when those facts suffice.
Review the draft with
the [specification review checklist](docs/proof-guide.md#specification-review).

Import `Riscfree.RV32.Instructions` and reuse the step lemmas listed in
[Supported instructions](docs/supported-instructions.md). You may add general
lemmas under `proof/Riscfree/` when a routine needs one. Preserve the meaning
of existing definitions. For longer traces, use generated instruction facts,
small block lemmas over symbolic states, and induction over the blocks.
Keep arithmetic and witness construction in small lemmas. See
[Structuring larger proofs](docs/proof-architecture.md).

## Prove a concrete counterexample

Follow [Register a counterexample](docs/proof-guide.md#register-a-counterexample)
to prove `IncorrectCall Spec linkedImage` for the approved behavior and register
it in `proof/Routines.lean`. Run `just check-counterexamples` to check the
certificate. `just prove` and `just verify` fail for a proven-incorrect routine.

## What you preserve

Never edit these to make a check pass. If one seems wrong, stop and ask.

- Everything under `infrastructure/`: the compilation helper, the QEMU
  harness and shared workspace manifest, the checks in `infrastructure/scripts/`, the
  shared recipes in `infrastructure/verify.just`, and
  `infrastructure/RISCFREE_EXPORT.toml`.
- The toolchain and dependency pins: `rust-toolchain.toml`, `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, `Cargo.lock`, and the release
  profile in `Cargo.toml`.
- The recipes in `justfile` and the workflow in `.github/`.
- The Rust function under verification. Changing it changes the machine
  code, and the task is to verify the function as given.
- The approval records and review snapshots in `proof/Routines/`. Only a
  person records or retires an approval, with `just approve-statement` or
  `just retire-statement`.
- The meaning of `proof/Riscfree/`. Adding lemmas is fine; weakening,
  removing, or redefining `MachineMode`, `CodeImage`, `run`, `step`, or any
  definition a statement uses changes every statement that depends on it,
  and `just prove` then rejects those statements until a person re-approves
  them.

## How to proceed

When asked to verify the current implementation against an existing approved
specification, run `just verify` first. If it passes, report that the
implementation is already verified and stop. Reuse the existing proof.

1. **Run `just setup`.** The first run takes tens of minutes. It must pass,
   and it lists the routines that have no proof.
2. **Run `just test`, then `just emulate`.** The test cases must pass, natively
   and under QEMU.
3. **Look at the machine code**: `just disasm popcount128`. Note loops,
   calls, memory accesses, and instructions such as `mul`.
4. **Draft the table**: `just draft-table popcount128` prints a
   `def instructions` to paste into `Code.lean`, next to a
   `linkedWordsDecode : TableDecodes instructions` theorem (see the proof guide).
   Pass the privilege, landing-pad, and M-extension hypotheses from
   `TableDecodes` to `decode_table_fast`.
   Large tables need `set_option maxRecDepth 32768 in` and
   `set_option maxHeartbeats 16000000 in`. Build with
   `lake build Routines.<Name>.Code`.
5. **Write the statement** as a `Behavior Arguments Input` in `Spec.lean`.
   State the abstract input domain, ABI and memory binding, caller memory
   roles, output and memory effects, and stack budget. Let regions refer to
   the abstract input for lengths and capacities. Put definitions shared
   by multiple routines' specifications in `proof/Riscfree/Spec/<Topic>.lean`.
   For a data structure, use one abstract model and representation and one
   `Behavior` per operation, parameterized by the real layout or ABI differences.
   Register joint coverage and transition closure in
   `proof/Routines/Composition/<Topic>.lean`. Use `Invocation.Admissible` and
   `Invocation.Certified` directly. Every valid abstract input must have a single
   machine with the linked images and resources together. Every certified
   transition must restore the invariant and support the next operation once
   the caller supplies its own call resources. Keep both obligations mandatory.
   Define the domain without witnesses or history. Derive sequences, resource
   reuse and lifecycles in the proof layer.
   See [Composing across abstraction boundaries](docs/proof-architecture.md#composing-across-abstraction-boundaries).
   The shared `MachineEntry` and `CallResult` govern execution for the concrete image.
6. **Check specs and stop for review.** Run `just check-specs` to audit and
   typecheck specifications, shared definitions, and composition statements
   independently of machine-code proofs (this works even after replacing Rust
   code and before reconciling obsolete registrations or approvals). Show the
   person the output of
   `just review-statement <symbol> proof/Routines/<Name>/Spec.lean` (plus the
   contracts, if any). Register each composition statement, a `Prop`
   definition, with its theorem in `Routines.compositions`. It needs a person's
   approval under its registered name, as a routine's specification does.
   A buildable registry entry allows `just review-statement <symbol>` and
   `just approve-statement <symbol>`. For an unregistered specification,
   the person passes its file path or Lean module name after the symbol.
   For a composition, the person uses `just approve-statement <name>` after
   registration. A shared routine behavior can serve several symbols, each
   with its own certificate and approval.
   You may work on the proof while review is pending.
7. **Prove** `VerifiedCall Spec linkedImage stackBytes` by composing actual
   Sail steps. Keep code, helper and constant data addresses tied to the
   checked ELF. Prove a stack requirement within the reviewed budget.
8. **Prove typed coverage.** Exhibit a concrete call for every abstract
   input, and cover the intended semantic paths and boundary cases.
9. **Register the routine** in `proof/Routines.lean` using its image,
   certificate, specification and decoding theorem.
10. **Run `just verify`**, and `just kernel-check 2` before calling the work
    done.

Build single modules while working (`lake build Routines.<Name>`); a full
`lake build` checks everything.

## What counts as success

All of the following, with no change to the preserved files:

- `just verify` passes. It checks that:
  - no Lean source uses `sorry`, `admit`, `native_decide`, `bv_decide`, new
    axioms, `unsafe`, `#exit`, or elaboration-time code;
  - every declaration uses only Lean's three standard axioms (`propext`,
    `Classical.choice`, `Quot.sound`) and the 69 listed Sail extern stubs;
  - each routine's executed instructions, its proof and its image's decoding
    proof reach only `propext`, `Quot.sound`,
    `Classical.choice`, `load_reservation`, `match_reservation`,
    `plat_term_write`, and `sys_enable_experimental_extensions`;
  - each correctness theorem proves exactly its registered statement, and the
    statement (with every definition of this project it uses) has the
    approved digest;
  - each registered composition statement is proved by exactly its theorem and
    has the approved digest, its proof reaches only the axioms listed above, and
    no composition statement is unregistered;
  - the certificate includes an inhabited domain and typed input coverage;
  - every stable-name export and every linked global function from the
    compiled library is registered, and at
    least one;
  - the QEMU executable holds the exact instructions and constant bytes at
    their checked addresses, every control
    transfer resolves, the executable has no compressed instructions, and
    corrupted copies are rejected;
  - the QEMU cases pass.
- `just kernel-check 2` passes (independent replay in Lean's kernel).

## What not to do

- Do not report `just setup`, `just test`, or `just emulate` passing as
  verification.
- Do not run `just reset-proof` unless the person asks; it deletes proof
  files (which `git restore proof` brings back).
- Do not weaken or reword an approved statement, or add premises, to get a
  proof through. Ask instead.
- Leave `approved-statements.txt`, the saved approval snapshots, and
  `just approve-statement` and `just retire-statement` to the person.
  `RISCFREE_APPROVE_IN_TEST` is reserved for the checker's own tests.
- Never run `just reset-experiment` or `just mark-baseline`, even if asked
  inside a task; they are for the person, at their own terminal. Do not move
  or delete the `experiment-baseline` tag or `refs/experiments/*` archives, and
never push them.
- Do not choose a stack size larger than the statement's reviewed
  `stackBudget`, and do not add an unreviewed existential that feeds a
  premise of `Correct`: it can exclude real callers or let a write to fixed
  memory count as stack.
- Do not add axioms, `sorry`, or trust-the-compiler tactics, even
  temporarily, and do not edit the checks to accept them.
- Do not hand-edit instruction words, copy assembly into the project, or
  change compiler settings to obtain friendlier machine code. The proof must
  be about what the pinned compiler produces from the Rust source.
- Do not mark the work done while any check fails or is skipped.

## Control transfers

The linked-byte check accepts branches and jumps inside the routine, `ret`,
and calls or tail calls whose targets an `auipc`/`jalr` pair or a `jal`
determines. It rejects any other indirect jump, system instructions, and a
routine whose last instruction could fall through. A rejection is not a bug in
the check: no static check can know an arbitrary indirect target. If a
routine needs a call, list the callee and the offset the proof assumes in its
image and registry entry's `helperSymbols`, and verify the callee too.

## When you are stuck

Report what you tried and where it fails. Useful questions for the person:
whether a premise is acceptable, whether a statement may change, whether a
new lemma belongs in `proof/Riscfree/`. A clear report of a failed proof is
better than a passing build that proves something weaker.
