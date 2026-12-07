# Assignment: stale-artifact verification safeguards

<!-- TODO0 consider deleting this assignment once the work below is reviewed and integrated or abandoned. -->

Baseline: `98191b4` on `starter-cargo-linking`. Branch `stale-artifacts`,
worktree `../worktrees/riscfree-stale-artifacts` (the maintainer creates both
and copies a compatible `.lake`).

Maintainer guidance during the work is in
`~/deldir/riscfree-stale-artifacts/maintainer-notes.md`. Read it before
starting and recheck it for new dated entries. Report through local commits
and the findings report below.

## Goal

Never let replay or audit of a stale build artifact pass as verification of
the current source. Every verification and benchmark script must stop on a
failed build before kernel replay or axiom audit, and must audit and replay
only artifacts built from the current source. The canonical checklist item
is the Priority 3 TODO0 in `git show origin/main:specs/todo.md`.

The observed failure: Chat 2's decoding benchmark script `mixed.sh checks`
audited `MixedFast` without rebuilding it, so an earlier `.olean` could
satisfy the audit after the source changed. Chat 2's scripts now delete a
module's `.olean` before rebuilding it, but downstream artifacts remain a
gap. Lean's `lean --run scripts/KernelCheck.lean <module>` and
`scripts/AxiomAudit.lean` read whatever `.olean` files exist; neither
rebuilds.

## Audit

Inventory every path that runs `KernelCheck.lean`, `AxiomAudit.lean`,
`AxiomPaths.lean`, `LinkedBytes.lean`, or another checker over built
artifacts, and determine for each whether a failed or skipped build can
still let it pass:

- the root `justfile` and `verify.just` (`prove`, `axiom-audit`,
  `kernel-check`, `axiom-paths`, `full-acceptance-decode`);
- `scripts/ci/local.py`, `scripts/ci/remote.py`, and
  `.github/workflows/verification.yml`, including steps that restore cached
  builds (`restore-verification-build`);
- the starter's `just verify`, `just prove`, `just kernel-check`, and
  `infrastructure/scripts/verify_starter.sh`, and the experiment package
  checks (`scripts/check-experiment-packages.sh`);
- the experiment benchmarks under `experiments/` (for example
  `experiments/riscfree-decoding-scalability/`);
- pipelines that can hide a failed build's status (`| tail`, `| tee`,
  `| grep` without `pipefail`).

Note: `lake build` is incremental and rebuilds a module whose inputs
changed, so the main hazard is a build that fails (or is skipped) followed
by a checker that still finds an older `.olean`, and checkers that name a
module the build target does not cover.

## Fixes and regression

- Make each path fail when its build fails, and make checkers run only on
  modules the immediately preceding successful build covers. Prefer one
  shared mechanism (for example, a check that a module's `.olean` trace
  matches its current source hash, or a recipe structure where the checker
  depends on the build target) over per-script workarounds.
- Add a regression test that edits a proof, breaks the build, and confirms
  that replay, audit, and `just verify` all fail, for both the root
  repository and the exported starter; also a case where a checker names a
  module outside the build target.
- Keep CI's existing flags and checks; do not weaken any check to make the
  regression pass.

## Rules

- Work only in this worktree, on this branch. Commit freely here, but do
  not push the branch while the third independent BoundedVec trial runs:
  its reader container can reach GitHub. Push only after the maintainer
  says the trial has ended. Do not merge, rebase onto, or push to `main`,
  `starter-cargo-linking`, release branches, or tags. Integration happens
  only after the owner and the maintainer (Chat 1) review the change.
- Do not modify any other worktree. Do not access the third independent
  BoundedVec trial's container, volumes, or workspace, and do not change
  anything a running reader uses.
- Do not change approved specifications or approvals, and never run
  `approve-statement`. Never grow the trusted base.
- Follow `AGENTS.md` and `~/.codex/AGENTS.md`, including the shell
  reliability rules (`set -euo pipefail`, preserved exit statuses).

## Computational resources

The desktop is shared with the third reader trial and two research agents.
Do not use the laptop or its build queue.

- Run Lean builds and replays at low priority on your CPU slice:
  `nice -n 19 ionice -c3 taskset -c 8-15 <command>`, with `-j 4` or fewer for
  `just kernel-check`. Build only the modules you need.
- Use this worktree's own `.lake`; do not share it.
- Keep logs under `~/deldir/riscfree-stale-artifacts/` and large outputs
  under `~/.cache/riscfree-stale-artifacts/`.

## Deliverables

1. A findings report in `experiments/riscfree-stale-artifacts/README.md`:
   each path audited, whether it was vulnerable, and how it was fixed.
2. The fixes and the regression test on this branch, with their checks
   passing.
3. Stop and report status, remaining work, and the recommended next step.
