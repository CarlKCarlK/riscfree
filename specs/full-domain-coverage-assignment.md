# Assignment: full-domain coverage and symbolic boilerplate

<!-- TODO0 consider deleting this assignment once the work below is reviewed and integrated or abandoned. -->

Baseline: `98191b4` on `starter-cargo-linking` (the combined alpha: Cargo
linking, allocation ownership, symbolic automation, and fast decoding).
Branch `full-domain-coverage`, worktree
`../worktrees/riscfree-full-domain-coverage` (the maintainer creates both
and copies a compatible `.lake`).

## Goal

Reduce the routine-specific Lean that readers write for two kinds of
mostly mechanical work. The canonical checklist item is Priority 5 in
`git show origin/main:specs/todo.md`.

1. **Full-domain coverage** (`CoversDomain` and the `Nonvacuity`
   witnesses). Even the four-instruction BoundedVec constructor needed
   substantial proof in three areas: concrete layout construction (placing
   the image, stack, and caller regions, with bounds and disjointness),
   allocation separation (the `MachineEntry` clauses for owned
   allocations), and register initialization (the entry register file,
   `CallEntry`, `misa`, and argument registers).
2. **Symbolic boilerplate.** Readers still wrote routine-specific pure-step
   helpers and per-instruction lemmas despite the shared symbolic layer.
   Determine for each whether the shared layer lacked an operation, was
   hard to find, or was documented too thinly.

## Investigate existing infrastructure and finished proofs first

- `proof/Riscfree/RV32/` coverage and witness infrastructure
  (`ConcreteWitness`, `Nonvacuity`, `CoversDomain`, the allocation
  ownership clauses and `MachineEntry.allocations_of_unowned`), and the
  symbolic layer (`Symbolic.lean`, `SymbolicContinuation.lean`,
  `symbolic_alu`, `symbolic_regs`).
- Finished, exported proofs only:
  - CChat's second-trial proofs and report (read-only):
    `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r2-62be015/`;
  - the archived maintainer fixture `starter-experiments/bounded-vec/solved`;
  - the `popcount128` coverage proofs in the starter and the experiment
    variants; `proof/RawVec/Nonvacuity.lean`.
- `starter/docs/proof-guide.md`, `starter/docs/symbolic-execution.md`,
  `docs/rawvec-assurance.md`, and the "Conditional theorems" rules in
  `AGENTS.md`.

## Questions

- Which reusable abstractions would remove most coverage lines: layout
  constructors that carry their separation proofs, register-file builders,
  `ConcreteWitness` extensions, allocation-separation lemmas?
- For each routine-specific symbolic helper or per-instruction lemma in
  the finished proofs: which shared operation or guide section would have
  made it unnecessary?
- Measure line counts before and after on the BoundedVec and `popcount128`
  coverage proofs, with elaboration and kernel replay times, on a
  prototype that rewrites published (maintainer) proofs.

## Rules

- Work only in this worktree, on this branch. Commit freely here, but do
  not push the branch while the third independent BoundedVec trial runs:
  its reader container can reach GitHub. Push only after the maintainer
  says the trial has ended. Do not merge, rebase onto, or push to `main`,
  `starter-cargo-linking`, release branches, or tags. Integration happens
  only after the owner and the maintainer (Chat 1) review a proposal.
- Do not modify any other worktree, including
  `../riscfree-starter-cargo-linking` and the primary checkout.
- Nothing from this work may reach a reader-visible artifact (starter
  export, experiment bundles, alpha images, reader guides) until the third
  independent BoundedVec trial has finished. That trial measures the
  combined alpha alone. Do not access its container, volumes, or workspace.
- Keep CChat's archive read-only and outside this branch: cite it, do not
  copy its proofs.
- Keep the trusted base and every approval closure unchanged. Do not change
  approved specifications (`Spec.lean` files, `approved-statements.txt`,
  approval snapshots) or the shared call contract, and never run
  `approve-statement`. Coverage abstractions must keep proving the same
  coverage statements; never weaken a witness or a premise.
- Never grow the trusted base: no new axioms, `native_decide`, unchecked
  tables, or `sorry`. Report elaboration and independent kernel replay
  times separately. Make every benchmark script stop on a failed build
  before replay or audit (see the stale-artifact TODO0).
- Follow `AGENTS.md` and `~/.codex/AGENTS.md`.

## Computational resources

The desktop (32 CPUs, 62 GB) is shared with the third reader trial, the
maintainer's alpha and acceptance work, and the compiler-helper
investigation. Do not use the laptop or its build queue.

- Run every Lean build, replay, and benchmark at low priority on your CPU
  slice: `nice -n 19 ionice -c3 taskset -c 24-31 <command>`. Use `-j 8` or
  fewer for `just kernel-check`.
- Build only the modules you need (`lake build <Module>`), and never run two
  heavy builds at once.
- Use this worktree's own `.lake`; do not share it.
- Keep logs and scratch results under
  `~/deldir/riscfree-full-domain-coverage/` and large outputs under
  `~/.cache/riscfree-full-domain-coverage/`.

## Deliverables

1. A findings report in `experiments/riscfree-full-domain-coverage/README.md`:
   the line-by-line classification of coverage and symbolic boilerplate,
   what was measured (exact commands and revisions), and proposed
   abstractions with costs.
2. A proposal for review before substantial implementation. Prototypes are
   fine on this branch when they answer a measurement question.
3. Stop and report status, remaining work, and the recommended next step.
