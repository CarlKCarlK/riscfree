# Agent guide: verifying compiled Rust with Lean

This repository proves, in Lean, that the machine code the Rust compiler
produces for a function meets a specification. The proof is about the exact
linked bytes, executed on the Sail RISC-V model, not about the Rust source.

The starter holds one function, `popcount128` in `src/lib.rs`, with
test cases and a complete, approved proof in `proof/Routines/Popcount128/`
and `proof/Routines/Popcount128.lean`. A person may run
`just reset-proof popcount128`, which removes the statement, proof, table,
nonvacuity, registry entry, and approval; the usual task is then to rebuild
the proof: write the Lean statement of its specification, have the person
approve it, prove it, and prove that its premises can hold. The same steps
verify a new function. `docs/proof-guide.md` explains the infrastructure and
gives the shape of each file you write.

If the proof files are absent, do not look for the original proof elsewhere
(Git history, other clones, or the web) unless the person says so: the
exercise is to reconstruct it.

## Where commands run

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
| The instruction table and its decoding theorem | `proof/Routines/<Name>/Code.lean`, drafted by `just draft-table` |
| The statement to be reviewed | `proof/Routines/<Name>/Spec.lean` |
| The proof | `proof/Routines/<Name>.lean` |
| Nonvacuity | `proof/Routines/<Name>/Nonvacuity.lean` |
| The registry entry | `proof/Routines.lean` |

A new Rust function also needs test cases in `tests/integration.rs`: declare
it in the `extern "C"` block, add a function with its cases (following
`popcount128_cases`), and call that function from `run`. `cargo test` and the
QEMU harness both run them.

Import `Riscfree.RV32.Instructions` and reuse the step lemmas listed in
[Supported instructions](docs/supported-instructions.md). You may add general
lemmas under `proof/Riscfree/` when a routine needs one. Preserve the meaning
of existing definitions.

## Prove a concrete counterexample

Import `Riscfree.RV32.ConcreteContract`. Use the checked linked instruction
table and its `TableDecodes` proof. Set the initial PC and integer registers
with `Concrete.Snapshot` over a `Witness.machine` containing the linked words
and concrete data. Prove a `Concrete.Prefix` with
`concrete_run <steps> from <table byte address> using <table>, <decoding proof>`.
Choose the prefix that reaches the first return or the offending stack state.

Prove `Admissible` against the unchanged approved behavior for that same
starting machine. `Concrete.System.callEntry` supplies the ABI part from the
witness's register configuration and your loaded-image and stack facts.
Apply `trace.rejectReturn admissible returned badPost` for a wrong return,
or `trace.rejectStack admissible outside` for a stack violation. The resulting
theorem refutes `CorrectCall` for the stated stack requirement.

## What you preserve

Never edit these to make a check pass. If one seems wrong, stop and ask.

- Everything under `infrastructure/`: the compilation helper, the QEMU
  harness and its `Cargo.lock`, the checks in `infrastructure/scripts/`, the
  shared recipes in `infrastructure/verify.just`, and
  `infrastructure/RISCFREE_EXPORT.toml`.
- The toolchain and dependency pins: `rust-toolchain.toml`, `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, `Cargo.lock`, and the release
  profile in `Cargo.toml`.
- The recipes in `justfile` and the workflow in `.github/`.
- The Rust function under verification. Changing it changes the machine
  code, and the task is to verify the function as given.
- The reviewed statements: `proof/Routines/approved-statements.txt`. Only a
  person records an approval, with `just approve-statement`. Never edit this
  file or run that recipe yourself.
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
   `TableDecodes` to `decode_table`.
   Large tables need `set_option maxRecDepth 32768 in` and
   `set_option maxHeartbeats 16000000 in`. Build with
   `lake build Routines.<Name>.Code`.
5. **Write the statement** as a `Behavior Arguments Input` in `Spec.lean`.
   State the abstract input domain, ABI and memory binding, caller memory
   roles, output and memory effects, and stack budget. The shared
   `MachineEntry` and `CallResult` govern execution for the concrete image.
6. **Stop for review.** Show the person `Spec.lean` and
   `just statement Routines.<Name>.Spec`. Ask them to record any new approval
   with `just approve-statement <symbol> Routines.<Name>.Spec`. You may work
   on the proof while review is pending.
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
  - each routine's executed instructions reach only `propext`, `Quot.sound`,
    `Classical.choice`, `load_reservation`, `match_reservation`,
    `plat_term_write`, and `sys_enable_experimental_extensions`;
  - each correctness theorem proves exactly its registered statement, and the
    statement (with every definition of this project it uses) has the
    approved digest;
  - the certificate includes an inhabited domain and typed input coverage;
  - the compiled library exports exactly the registered functions, and at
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
- Do not edit `approved-statements.txt` or run `just approve-statement`, and
  never set `RISCFREE_APPROVE_IN_TEST`, which exists only for the checker's
  own tests.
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
