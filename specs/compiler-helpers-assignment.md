# Assignment: reusable verified compiler helpers (`memmove` first)

<!-- TODO0 consider deleting this assignment once the work below is reviewed and integrated or abandoned. -->

Baseline: `98191b4` on `starter-cargo-linking` (the combined alpha: Cargo
linking, allocation ownership, symbolic automation, and fast decoding).
Branch `compiler-helpers`, worktree `../worktrees/riscfree-compiler-helpers`
(the maintainer creates both and copies a compatible `.lake`).

## Goal

Let a routine that calls a compiler helper such as `memmove` cite a
certificate for the helper, proved once outside the routine, instead of
re-proving the helper inside every routine proof. In the second independent
BoundedVec trial, about 2,300 of 4,492 routine Lean lines concerned
`memmove` and its trampoline: tables, step lemmas, loop invariants, three
copy paths, and cross-image rebasing. The canonical checklist item is
Priority 4 in `git show origin/main:specs/todo.md`.

## Investigate existing infrastructure first

- The call contract and nested calls: `proof/Riscfree/RV32/` (in
  particular `VerifiedCall`, `CallerRegion`, `MachineEntry`,
  allocations, `CodeImage`, and fetch), and how the linked-call checker
  (`scripts/check-starter-linked-call.sh`, `scripts/StarterLinkedCall.lean`)
  checks helper calls and cumulative stack depth.
- Linked-byte verification (`scripts/LinkedBytes.lean`) and how it binds
  instruction tables to the exact ELF.
- The archived maintainer fixture `starter-experiments/bounded-vec/solved`
  (Chat A's 0.1.9 certificate: `Memmove/*`, `CallerContext`,
  `OutcomeTrace`). It is maintainer material and may be read here.
- CChat's second-trial report and proofs at
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r2-62be015/`
  (read-only). Its statement findings matter: the no-overflow premise
  needed `S + N + 8 ≤ 2^32`, and storage separation needed a
  `capacity = 0` case.
- `starter/docs/proof-guide.md`, `starter/docs/symbolic-execution.md`,
  `docs/supported-instructions.md`.

## Questions

- What exactly does a helper certificate state? Its behavior over
  arbitrary inputs, its premises (alignment, overlap and direction,
  no-wrap bounds, stack budget), and its memory effects (the frame and the
  written range), as a theorem about the helper's own code image.
- How does a routine proof cite it at each call site, and how does the
  checker confirm that this executable's linked bytes for the helper
  match the certified bytes (address-independent, or rebased)? Consider
  cross-image call composition with rebase and frame lemmas.
- What stays in the trusted base and in the approval closure? A helper
  certificate must not change any approved statement's meaning, and
  approval digests must not depend on helper proofs.
- Measure on a published routine or a synthetic caller: routine Lean lines,
  elaboration, and kernel replay with and without the certificate, and the
  one-time cost of the certificate.
- Which other helpers (`memcpy`, `memset`, `memcmp`, multiplication or
  division routines) would follow the same pattern?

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
  copy its proofs. Build the helper certificate independently.
- Do not change approved specifications (`Spec.lean` files,
  `approved-statements.txt`, approval snapshots) or the shared call
  contract without a reviewed proposal, and never run `approve-statement`.
- Never grow the trusted base: no new axioms, `native_decide`, unchecked
  tables, or `sorry`. Report elaboration and independent kernel replay
  times separately. Make every benchmark script stop on a failed build
  before replay or audit (see the stale-artifact TODO0).
- Follow `AGENTS.md` and `~/.codex/AGENTS.md`.

## Computational resources

The desktop (32 CPUs, 62 GB) is shared with the third reader trial, the
maintainer's alpha and acceptance work, and the full-domain coverage
investigation. Do not use the laptop or its build queue.

- Run every Lean build, replay, and benchmark at low priority on your CPU
  slice: `nice -n 19 ionice -c3 taskset -c 16-23 <command>`. Use `-j 8` or
  fewer for `just kernel-check`.
- Build only the modules you need (`lake build <Module>`), and never run two
  heavy builds at once.
- Use this worktree's own `.lake`; do not share it.
- Keep logs and scratch results under `~/deldir/riscfree-compiler-helpers/`
  and large outputs under `~/.cache/riscfree-compiler-helpers/`.

## Deliverables

1. A findings report in `experiments/riscfree-compiler-helpers/README.md`:
   what exists, what was measured (exact commands and revisions), and
   options with costs.
2. A proposal for review before substantial implementation. Prototypes are
   fine on this branch when they answer a measurement question.
3. Stop and report status, remaining work, and the recommended next step.
