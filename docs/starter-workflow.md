# Starter development and research workflow

## Goal and sources of truth

Improve independent AI agents' ability to prove compiled Rust correct or
produce mechanically checked counterexamples. Optimize time to first local
reader experiment, not time to public publication. Do not trade away the
approved specification, trust model, or reproducibility for speed.

- [Canonical checklist](../specs/todo.md): project status, priorities,
  experiments, findings, and backlog. The copy on riscfree `main` wins.
- [Local starter CI](starter-local-ci.md): machine setup, runner, locks,
  caches, thermal monitoring, and artifact transfer.
- [Starter maintenance record](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md):
  exact release revisions, approval history, CI gates, and publication.
- `AGENTS.md`: standing project rules. In a development worktree, read
  the current workflow documents from `origin/main` after fetching it.

Do not put current release status, chat assignments, or transient build
progress in standing instructions. Keep them in the checklist, release
record, and per-task handoffs.

## Agent coordination

Start with the assigned scope, not a review of all previous conversations.
Fetch the relevant refs without changing another checkout. Inspect `git
worktree list`, the assigned worktree's status, recent commits, and the
relevant handoff records. Verify which jobs are running before starting
another one. Use separate worktrees for concurrent assignments as authorized
by the owner. Preserve other agents' uncommitted changes, caches, reader
volumes, and logs.

For a starter change, work from the appropriate integrated starter source
revision in riscfree. Use `starter-export` as the shared release source
branch. The public riscfree-starter repository is a generated export.
Make changes in riscfree and export them from a committed revision. Set
the release version in `starter/VERSION` and use the existing exporter.
Keep version metadata out of shared Lean cache inputs.

Handoffs should record the exact commit, worktree, scope, checks completed,
remaining failures or uncertainty, log locations, any active job and its
owner, and the next action. A receiving agent must be able to resume work
without repeating successful builds. Update the canonical TODO when a
significant milestone changes. Preserve historical measurements and record
whether an item is implemented, locally accepted, or published.

## Three release milestones

### 1. Local alpha

Provide a desktop artifact suitable for independent reader experiments at
the earliest practical point. A full production image build is not a
prerequisite. Where supported, patch a copy of the previous image or seed
an isolated reader checkout with compatible Lean artifacts. Investigate
incremental methods if none is available; do not assume they already work.

Use committed source and an exact standalone export. Record the source
and export revisions, base image ID or digest, alpha tag, toolchain pins,
approved digest, and any patch or artifact-seeding recipe. Use a distinct
alpha tag and separate reader volumes; never modify the prior baseline.

Before handing over an alpha, check source/export provenance and cache
validity, run baseline `just verify` in a clean reader checkout, and run
focused regressions for changed trusted components. Preserve linked-byte,
approval, and axiom checks. An alpha may be delivered while a check fails
only because a human approval is pending; report that failure, and never
approve, weaken, or skip the check to make the alpha pass. Report exactly
which production acceptance checks have not run. A partially tested alpha is not a published release.
If cache validity is uncertain, rebuild the affected modules.

Give the owner the exact image name, export revision, startup commands,
and known limitations as soon as the alpha is usable. Do not wait for
optional benchmarks, the laptop production build, or hosted CI.

### 2. Locally accepted production candidate

Pin the exact candidate source and export commits. Start the production
local CI and hosted CI together as soon as the candidate is committed.
Prefer the existing laptop CI runner for heavy work, leaving the desktop
available for independent experiments. Respect the shared laptop lock.

Run full fresh-volume image acceptance using the production Dockerfile.
Check the baseline verification, private home and agent state, ownership,
offline tools, and negative regressions. Complete any additional native,
fixture, and kernel checks required by the release. Transfer the accepted
image to the desktop and verify its identity. Report acceptance separately
from transfer and desktop availability.

Give each desktop verification or launcher smoke check its own disposable
workspace and, when needed, home volume. Remove those test volumes once
validation succeeds and the logs are recorded. Keep failed checks available
for diagnosis when using the desktop test helper. Reader experiment
workspaces, home volumes, and archives persist across releases. See
[disposable desktop checks](starter-local-ci.md#disposable-desktop-checks).

Keep optional benchmarking outside the critical path. Measure real
elapsed time, and distinguish cold, warm, and incremental builds. Do not
attribute timing changes to an optimization if the comparison is confounded.

### 3. Public release

Follow the current maintenance record on `starter-export`. Hosted checks
include source normal verification, full verification with independent
kernel replay, fresh-starter acceptance, reproducible standalone export,
standalone Lean/QEMU verification, and AMD64/ARM64 image acceptance.
Run normal source verification on the candidate commit. Dispatch
`Verification` with `full=true` and dispatch again with
`fresh_starter=true`. Fresh-starter mode runs a separate job and skips the
normal and full source jobs. Use the committed source to reproduce the
reviewed standalone export byte for byte. Check standalone `Verify` on
the pushed export and run `Container image` against that same revision.

Coordinate with the active release owner before advancing `starter-export`,
public `main`, or shared image tags such as `:dev`. When a prior release is
still running, prepare the next version on an authorized branch and start
hosted checks on isolated refs where the workflows support them. Verify workflow
ref and publishing behavior before dispatching. If an existing workflow
requires a shared ref, defer that dispatch rather than displace the prior
release; explain the constraint. Do not treat public publication as a gate
on local alpha development or experiments.

Publish a version tag only after all required local and hosted gates pass
and the owner has authorized that version. Pin the tag to the reviewed
export even if another branch has advanced. Verify the resulting public
multi-architecture index, provenance, and attestation. Record the exact
source/export SHAs, image digest, CI links, and approval. A development
image or a GitHub tag alone is not a completed public release.

## Maintain approved examples across releases

Record four independent results for each example.

| Check | What it establishes |
| --- | --- |
| Statement approval | The reviewer accepted the behavioral statement, its input coverage obligation, and the shared definitions in its approval digest. |
| Proof elaboration and kernel replay | The existing Lean certificate builds and the kernel independently checks its declarations. |
| Linked-byte verification | The linked routine, helper targets, constant data, and image layout agree with the certificate. |
| Native and QEMU tests | The test inputs produce their expected results. When verification runs QEMU, it uses the ELF the checker just examined. |

Keep the approved examples and their certificates pinned independently of
the distribution. A change to the statement digest requires human review.
When compiler, linker, profile, or harness changes affect a linked image,
compare its entries, instructions, helper calls, reserved ranges, and
checked constant bytes. Regenerate the affected drafts and update the Lean
proofs where their inputs changed. The table drafter's `facts` mode prints
instruction facts that can be checked separately in Lean.

During development, prefer an affected Lean module check, native and QEMU
smoke, and a focused export or linked-image check. Reuse compatible Lean
builds. Record which gates ran and the exact artifacts they saw. Complete
the full pinned acceptance gates above before publishing. Preserve the
source and export revisions, approved statement digests, checked images,
bundle identities, and replay results so a later release can reproduce or
reuse the evidence.

## Independent reader experiments

Keep the researcher/developer role separate from the reader role. For
independent trials, use a fresh conversation and an isolated checkout or
reader volume. Do not provide previous solutions, witnesses, or developer
handoffs to reader agents. Use exactly the intended starter source and
matching image, whether alpha, accepted candidate, or published release.

Run each interactive reader container detached on the bridge network, so
the reader's AI coding agent can authenticate. Keep offline acceptance
tests and temporary preparation containers network-isolated. Follow the
[container network policy](starter-local-ci.md#container-network-policy);
a container's network cannot be changed after it starts.

1. Start a fresh container or restore a verified experimental baseline.
   Follow the starter README and verify the checkout against the intended
   export. For a regenerated local export, check the source manifest and
   file contents as described in the [local CI runbook](starter-local-ci.md).
   Open the project folder in VS Code.
2. Have the owner run `just mark-baseline` on the clean revision before
   modifying it. The command runs `just verify` before recording the
   baseline.
3. Introduce the chosen Rust implementation. Keep the approved
   specification and approval record unchanged. Record the source diff.
4. Start a fresh reader conversation. For comparative popcount trials,
   use this standard prompt without extra hints:

   > Compile the current `src/lib.rs` and construct a Lean proof that the
   > resulting machine code satisfies the approved specification, or a Lean
   > proof of a counterexample. Do not change the Rust code or the specification.

5. Record the initial result before requesting self-review or repairs.
   Have the owner use `just reset-experiment archive`, or follow another
   verified procedure to save the modified source and proof files. Save
   logs, ignored files needed to reproduce the trial, the experiment
   prompt, and the conversation separately as applicable. Never discard
   an unarchived result.
6. Restore or create the next isolated baseline; use a fresh conversation
   for independent comparisons. Reusing the same evolving checkout is
   appropriate only for a deliberately sequential experiment.

Record source/export commits, image ID, toolchains, model/agent, prompt,
start/end times, initial versus repair attempts, human interventions,
handwritten proof size, check times, and final outcome. Separate bug
finding from a kernel-checked modeled execution, universal certificate
refutation, and acceptance against the actual linked executable. A missing
proof, invalid registry entry, or failed `just verify` is not proof of
incorrectness. Where supported, a successful `just check-counterexamples`
requires the shared mechanical checks and a registered incorrectness
certificate. Preserve unsuccessful trials as well as successes.

Compare the same implementations and prompts across versions. Include
unfamiliar correct programs and held-out incorrect examples before claiming
that infrastructure generalizes. Use observed reader blockers to prioritize
new development. Keep optional optimization work off the experiment's
critical path.

## Reporting

Report the next usable local milestone, production local status, and public
status separately. Include actual completed timings and clearly labeled
estimates based on comparable runs. Report blockers and assumptions, not
merely whether a process is alive. Do not restart a successful or running
job without a reason. When switching agents because of a quota limit, leave
running jobs and their monitoring intact and use the durable handoff.
