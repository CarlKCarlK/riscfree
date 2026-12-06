# Agent Guidance for riscfree

These rules add to the shared preferences in `~/.codex/AGENTS.md` and win where
they are more specific.

## Starting a task

- Fetch `origin/main` and read the canonical checklist with
  `git show origin/main:specs/todo.md`. Do not use a stale branch copy as
  the project-wide checklist.
- For starter development, release engineering, or reader infrastructure,
  also read [starter workflow](docs/starter-workflow.md) and
  [local starter CI](docs/starter-local-ci.md). In older worktrees, read
  these from `origin/main`. Read the current maintenance record from
  `origin/starter-export:docs/starter-maintenance.md` for release work.
- Check the assigned scope, existing worktrees, exact revisions, active
  jobs, and relevant handoff records before changing anything. Do not
  repeat completed work or interfere with another agent's job.
- Record significant results, limitations, and next steps in durable
  files. Coordinate updates to the canonical checklist on `main`.

## Branches

- Work on `main`. Create or switch to another branch only when given
  permission. An explicit assignment to an existing branch or worktree
  grants permission to use it for that task.
- This is a fast-moving preliminary project: commit and push to `main` without
  asking once a change is complete and its self-review and checks pass.
- Do not merge unrelated development branches, overwrite another agent's
  work, or advance shared starter release refs outside the assigned scope.

## Alpha-first development

Minimizing the time until a usable desktop alpha exists is a primary
development objective. These rules apply to starter, reader, and
infrastructure work; the [starter workflow](docs/starter-workflow.md)
gives the procedures.

- Identify the critical path to the next alpha and work it first. Full
  production acceptance is not on that path.
- Start expensive laptop and hosted acceptance in parallel with alpha
  preparation, on the same pinned revision, rather than as a prerequisite.
- Reuse compatible build caches, images, and completed verification
  results. Rebuild or recheck only what a change can affect.
- Prefer a small, tested update to an active reader's shared
  infrastructure over rebuilding its image or restarting its experiment.
- Leave running acceptance jobs alone unless there is a concrete reason
  to cancel them.
- When a human approval blocks one activity, continue independent work.
- Keep alpha readiness, full acceptance, and publication distinct. Deliver
  each alpha with its outstanding checks and known limitations, including
  any check that fails only because an approval is pending. Never bypass
  specification approval or a release gate.

## Starter releases: laptop, hosted CI, and publication

- Run expensive builds, full verification, production image builds, and
  regression matrices on the laptop. Use the desktop for editing, lightweight
  smoke tests, and a cache-reusing local alpha. Reuse `just laptop-ci` from a
  worktree with the existing CI launcher, such as
  `../worktrees/riscfree-experiment-packages`. The
  [local starter CI runbook](docs/starter-local-ci.md) lists the `verify`,
  `image`, `fresh`, and `all --full` modes.
- Before starting expensive work, check the laptop handoff and use the
  launcher's existing Windows SSH connection at `10.0.0.38` to WSL host
  `carlk128`. The laptop has 32 logical CPUs and about 86 GiB of WSL RAM,
  with CPU boost disabled on AC power. Keep the pinned identity and host key
  under `~/.ssh/rsb-amd/`,
  the thermal watchdog, and the shared build lock. Keep the SSH session
  attached so the launcher cancels the run on connection loss. Reuse the
  laptop's caches in `~/.cache/riscfree-starter-local-ci/` and keep logs in
  `~/deldir/riscfree-starter-local-ci/`.
- After basic smoke tests pass, pin the candidate revision and build a
  locally tagged desktop alpha from compatible cached artifacts, as
  described under alpha-first development. Continue monitoring the
  parallel acceptance runs and report failures.
- Once a production candidate is committed, start local CI and hosted
  GitHub Actions CI concurrently. Start eligible hosted checks on the
  candidate while respecting active release reservations on shared refs.
  Keep optional benchmarks off the critical path.
- Local CI uses the laptop image build and fresh-volume acceptance
  (`scripts/ci/remote.py ... image --tag <tag>`), under the shared laptop
  build lock and thermal guard. Give the owner usable desktop artifacts
  and commands as soon as they are ready.
- Hosted CI covers normal and full source verification, fresh-starter
  acceptance, reproducible export, standalone verification, and both
  architecture image builds. Coordinate shared refs with the active
  release owner; never displace an in-flight release. See the workflow
  document and the maintenance record for dispatch and publication steps.
- Push the version tag only after every required local and hosted gate
  passes and the owner has authorized that release. Then verify the tag,
  published image index, provenance, and attestation.
- Start preparing subsequent versions without waiting for public
  publication, while preserving distinct revisions, images and baselines.

## Disk storage

The desktop SSD is nearly full. Large Windows HDDs supplement it:

- Keep active Lean builds, `.lake` directories, and other caches in current
  use on the SSD (the WSL filesystem). The HDDs are too slow for them.
- Archive unique research artifacts, logs, and historical results that
  should be kept permanently in `/mnt/d/` (backed up to Backblaze).
- Put large temporary artifacts that might be useful again, and recoverable
  caches, in `/mnt/e/`.
- Delete readily regenerable caches, such as the `.lake` and `target`
  directories of clean, merged worktrees, when keeping them has little
  benefit. Before deleting, confirm that no process, symlink, or other
  worktree depends on them. Keep the worktree, branch, and sources unless
  the owner approves removing them.

## README credits

- Keep the Credits section of `README.md` up to date. When the project starts
  using a library, tool, model, or another project's technique or design,
  credit it there with a link and a short note on what riscfree uses it for.
  Remove a credit only when the project stops using it.

## Conditional theorems

- Every conditional correctness theorem needs machine-checked witnesses
  for its intended paths. Bundle the premises, prove that the bundle
  invokes the theorem, and exhibit concrete states that satisfy it.
  **Input coverage** means that every intended abstract input has an
  admissible starting state. Prove domain satisfiability separately when
  the certificate requires it. Check both with the kernel. See
  `proof/RawVec/Nonvacuity.lean` and `docs/rawvec-assurance.md`.
- Update affected coverage and witness proofs with a change to the theorem.

## Proof development and maintenance

- Preserve approved behavior and successful certificates when changing
  infrastructure. Track statement approval, Lean elaboration and kernel
  replay, linked-byte verification, and QEMU as distinct results. A change
  to the approval closure requires human review. A change to the executable
  requires checking the new exact ELF and updating affected image facts.
- For longer proofs, generate checked instruction facts and summarize basic
  blocks over typed symbolic snapshots. Compose summaries and place loop
  induction above them. State only the intermediate facts the next block
  needs. Prove address, alignment, and frame facts in small lemmas. Split
  a declaration at a block boundary when kernel recursion grows too deep.
- Verify ordinary Rust methods by stable exported symbol where practical.
  Check the actual ABI, representation, helper calls, stack use, and
  implicit constant-data permissions for the pinned build.
- Treat the original example and its approval as a reproducible checkpoint.
  For a blind reader trial, start with a fresh checkout, workspace and home
  volumes, and keep the reference solution and its build artifacts outside
  that environment.

## Compressed instructions

- Prefer uncompressed RISC-V instructions (`riscv32im` rather than
  `riscv32imc`) throughout the verified code and, where practical, its callers.
  The pinned Sail model needs four-byte-aligned return addresses, which
  uncompressed callers always provide. The verified routines and the QEMU
  harness in `emulator/` are built this way.
- Investigate whether compressed instructions can be disabled before
  introducing additional calling shims.
- Document any exceptions and their effect on the formal guarantees, as
  `docs/rawvec-assurance.md` does for the ESP32-C3 shims.

## Verification rules

- **Legitimate states.** Cover all legitimate inputs and states.
  Do not strengthen preconditions merely to simplify proofs.

- **Resource exhaustion.** Cover all valid collection and scratch
  capacities, including zero. Succeed when sufficient resources exist;
  otherwise, return the specified error. Do not permit spurious OOM.

- **Memory safety.** Prove the validity of all reads and writes,
  not just preservation of unrelated memory. Cover failure paths
  as well as successful paths.

- **Repeated calls.** Successful operations must reestablish all
  invariants needed for subsequent calls, including allocation metadata.
  Prove that operation theorems compose.

- **Failure states.** Specify which invariants and operations remain
  valid after failure. If the caller must discard an object, prove
  that discarding it is safe.

- **Stack space.** Prefer statically proved, compositional stack-space
  bounds over runtime stack-overflow checks.

- **Specification review.** Review what each theorem states, not merely
  whether Lean accepts its proof. Look for unnecessarily restrictive
  premises, missing postconditions, and vacuous guarantees. Use the
  [specification review checklist](docs/proof-guide.md#specification-review)
  to check aliasing, ownership, address bounds, memory permissions, and
  constructor invariants.

- **Pin the toolchain; verify the bytes.** Pin compiler versions
  and compilation settings to make machine code reproducible.
  Independently check that the linked machine code matches the proof.
