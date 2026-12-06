# Assignment: symbolic execution and proof automation

<!-- TODO0 consider deleting this assignment once the work below is reviewed and integrated or abandoned. -->

Baseline: `624ff1c` on `starter-cargo-linking` (current shared
infrastructure, including allocation ownership). Branch
`symbolic-automation`, worktree `../worktrees/riscfree-symbolic-automation`.

## Goal

Reduce the mechanical work in routine proofs: per-instruction lemmas,
snapshot bookkeeping, address and bitvector arithmetic, and full-domain
coverage boilerplate. Canonical checklist items to read first:

- "Prioritize kernel-checked symbolic instruction execution automation"
  and "Review the continuation milestone" under "Kernel-checked symbolic
  execution research";
- the `grind` versus rewrite-and-`omega` item and the nine-goal pilot
  under "Arithmetic and memory-layout automation";
- "Full-domain coverage boilerplate";
- "Consider generalizing the instruction-lemma generator" and "Split step
  lemmas" under "Proof tooling and build time".

Two items (routine-specific step helpers, coverage boilerplate) need the
finished BoundedVec reader proof. Do not start them; they are assigned
separately once the experiment ends.

## Investigate existing infrastructure first

- `proof/Riscfree/RV32/Symbolic.lean`, `SymbolicContinuation.lean`,
  `Snapshot.lean`, `Steps.lean`, `Address.lean`, `WitnessOverlay.lean`,
  `ConcreteWitness.lean`, and how published routines use them.
- `experiments/symbolic-execution/` (including `continuations/`) and
  `experiments/lean-automation/` (pilot harness, timing and replay).
- The branch `symbolic-execution-research` (worktree
  `../riscfree-symbolic-execution-research`, read only) and
  `starter/docs/proof-guide.md`.

## Questions

- What per-instruction and per-block work could the shared layer absorb
  (basic-block summaries, register-update simplification, exposure of
  address, alignment, and unchanged-register facts to arithmetic tactics)?
- `grind` against explicit rewriting plus `omega` for bitvector-to-`Nat`
  conversions, address arithmetic, and symbolic register updates; and
  whether a small curated `@[grind]` set or `grind only` lists help
  without fragility. Measure proof length, elaboration time, and kernel
  replay time.
- Whether layout, separation, and register-initialization helpers for
  coverage witnesses can be generalized from published routines.

Benchmark on published routines in this repository (popcount, RawVec,
sorted map, RangeInsert) and synthetic goals.

## Rules

- Work only in this worktree, on this branch. Commit freely here; push the
  branch when useful. Do not merge, rebase onto, or push to `main`,
  `starter-cargo-linking`, release branches, or tags. Integration into the
  canonical candidate happens only after the owner and the maintainer
  (Chat 1) review a proposal.
- Do not modify any other worktree, including
  `../riscfree-starter-cargo-linking` and the primary checkout.
- Do not inspect or access the independent reader (CChat) workspace, its
  containers or volumes, or any BoundedVec solution, including the archived
  fixture under `starter-experiments/bounded-vec/`. Use
  separate benchmarks: published routines in this repository or synthetic
  goals.
- Do not change approved specifications (`Spec.lean` files,
  `approved-statements.txt`, approval snapshots) or the shared call
  contract, and never run `approve-statement`.
- Never grow the trusted base: no new axioms, `native_decide`, unchecked
  tables, or `sorry`. Report elaboration time and independent kernel
  replay time separately.
- Follow `AGENTS.md` and `~/.codex/AGENTS.md`. Read the canonical
  checklist with `git show origin/main:specs/todo.md`; this branch's copy
  is stale.

## Computational resources

The desktop (32 CPUs, 62 GB) is shared with the independent reader
experiment, the maintainer's approval and alpha work, and another research
agent. Do not use the laptop or its build queue.

- Run every Lean build, replay, and benchmark at low priority on your CPU
  slice: `nice -n 19 ionice -c3 taskset -c 24-31 <command>`. Use `-j 8` or
  fewer for `just kernel-check`.
- Build only the modules you need (`lake build <Module>`); avoid full
  `just prove` runs unless a result depends on it, and never run two heavy
  builds at once.
- This worktree has its own `.lake`, copied from `main` with the same Lake
  manifest and toolchain (Lean 4.28.0-rc1). Packages are prebuilt; Lake
  rebuilds only changed project modules. Do not share `.lake` with another
  worktree.
- Keep logs and scratch results under `~/deldir/riscfree-symbolic-automation/` and large outputs
  under `~/.cache/riscfree-symbolic-automation/`.

## Deliverables

1. A findings report in `experiments/riscfree-symbolic-automation/README.md`: what exists, what
   was measured (with exact commands and revisions), and options with costs.
2. A proposal for review before any substantial implementation. Prototypes
   are fine on this branch when they answer a measurement question.
3. Stop and report status, remaining work, and the recommended next step.

