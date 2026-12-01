<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Handoff: behavioral approval for `popcount128`

State on December 1, 2026. Read `AGENTS.md`, [the architecture decisions](../docs/architecture-decisions.md),
and [the approved plan](behavioral-approval-plan.md) first. The owner has
approved the plan, including the premise that the input words lie outside the
callee's stack region. This handoff also records the baseline before implementation.

## Rules that still hold

- Work on branch `starter-export` in the worktree below; commit and push it.
  Do not merge into riscfree `main`, push tags, or publish an image or the
  public starter without the owner's explicit go-ahead.
- Approvals are the owner's. Keep `approved-statements.txt` read-only in
  the experiments, the export, and the prepared container. Only the owner
  runs `just approve-statement`. The test bypass belongs to CI's existing
  negative tests.
- Leave the containers `riscfree-starter` and `riscfree-starter-next` running
  and the volumes intact. Delete nothing without asking.

## Repositories, branches, and commits

| What | Where | State |
| --- | --- | --- |
| riscfree primary | `~/programs/mcu/riscfree`, `main` at `209b3d9` | `specs/todo.md` has an unrelated uncommitted edit; leave it |
| Development worktree | `~/programs/mcu/worktrees/riscfree-starter-export`, `starter-export` | `91a8486` (decisions, plan), `910d215` (behavioral approval and chat 2's RV32IM work, merged) |
| Chat 2 branches | `rv32im-{alu,muldiv,subword,complete}` worktrees under `~/programs/mcu/worktrees/` | all ancestors of `starter-export`; nothing pending |
| Public starter | `https://github.com/CarlKCarlK/riscfree-starter`, publishing clone `~/.cache/riscfree-starter/publish` | `main` still has the previous statement; update only after approval |

The starter is generated: edit `starter/` in the worktree, then export with
`just export-starter <dir>` (`scripts/export_starter.py`).

## Containers, volumes, images, and cached libraries

- **`riscfree-starter-next`**: the prepared container for this work. Image
  `riscfree-starter-local:dev-next` (built locally from `910d215`, includes
  `bubblewrap`), volumes `riscfree-starter-next` (checkout at
  `/workspace/riscfree-starter`, prepared `.lake`, 8.9 GB) and
  `riscfree-starter-next-home`. Enter with
  `wslc exec -it riscfree-starter-next bash`.
- **`riscfree-starter`**: the owner's earlier container (image
  `ghcr.io/carlkcarlk/riscfree-starter:dev`, volumes `riscfree-starter` and
  `riscfree-starter-home`). Do not touch.
- **WSL dev copy** `~/.cache/riscfree-starter/local/dev`: a native-toolchain
  Git checkout of the export with a built `.lake`. Its top commit,
  `temporary test approval (dev copy only)`, holds a test-only approval line;
  never copy it anywhere.
- **Local export repository** `~/.cache/riscfree-starter/local/export`: the
  one-commit export the image and the container checkout came from.
- Old test volumes `riscfree-local-*` and older local images (about 40–50 GB
  together) can be removed, but only with the owner's permission.

## Getting worktree changes into the prepared container

Lean, Rust, and script changes never need a new image: the checkout in the
volume keeps its `.lake`, and Lake rebuilds only the modules that changed.

1. In WSL, create a one-commit export from the worktree at a fresh path under
   `~/.cache/riscfree-starter/local/` with `just export-starter-repository <path>`.
   Use the fresh path for the mount below. The one-commit history is unrelated
   to the container's checkout.
2. With a throwaway container on the same volume, check the new commit out in
   the container's checkout (it must have no uncommitted changes), then give the
   files back to `ubuntu`. The export appears root-owned through the mount,
   hence root and `safe.directory`. Set `export_path` to the fresh path from step 1.

   ```bash
   wslc.exe run --rm --user root --entrypoint sh \
     -v riscfree-starter-next:/workspace \
     -v "$(wslpath -w "$export_path"):/src:ro" \
     riscfree-starter-local:dev-next -c \
     "cd /workspace/riscfree-starter && git -c safe.directory='*' fetch -q /src main && git -c safe.directory='*' checkout -q -B main FETCH_HEAD && find . -path ./.lake -prune -o -exec chown 1000:1000 {} +"
   ```

   This is derived from the tested `starter-image-test` clone step but has not
   itself been run. It replaces the checkout's branch, so an approval commit
   the owner made in the container would be lost: sync before the owner
   approves, and approval is the last step.
3. In the container, `just verify`.

For quick iteration, the WSL dev copy is faster. Export into a fresh directory
and copy the source changes into the dev copy, skipping its approval file.
Keep the existing `.lake` and the old dev-only approval local to that copy.

## Test commands

- riscfree proofs: `just prove` in the worktree (about 200 s; 160 Lean files).
- Starter acceptance experiments in the dev copy:

  ```bash
  cd ~/programs/mcu/worktrees/riscfree-starter-export &&
  scripts/starter-behavioral-experiments.sh ~/.cache/riscfree-starter/local/dev \
    "$PWD/scripts/fixtures/starter-popcount128-seeded.patch" \
    "$PWD/scripts/fixtures/starter-popcount128-stack.patch"
  ```

  The runner checks the original and both variants for Lean correctness,
  matching linked bytes, axioms, QEMU behavior, and an identical candidate
  digest. It checks the expected approval rejection, runs the wrong-byte,
  edited-spec and decoy-table tests, and replays the kernel. Logs are in
  `~/deldir/riscfree-starter/logs/`.
- In a container: `just verify`, `just statement Routines.Popcount128.Spec`,
  `just statement-digest popcount128 Routines.Popcount128.Spec`.
- Image test after approval: `just starter-image-test dev-next`.
- CI: workflow `Verification` on pushes to `starter-export`.

## Current failures (expected)

- CI run 46588967015 on `910d215` fails at "Verify the exported starter":
  `approved-statements.txt` still has the previous-format line
  `Routines.Popcount128.Spec e3352af08585b946`. Every exported-starter
  `just verify` fails this way until the owner approves. Do not work around it.
- The pre-plan digest was `aa7ac1ce…bdfa38`. The owner reviews and approves
  the digest of the implemented statement after the experiments.

## Remaining work

1. Implement the [plan](behavioral-approval-plan.md), steps 1–6: call
   contract with the per-step write rule, `Spec := ∃ stackBytes, Correct ∧ Coverage`,
   proofs, third (stack-using) fixture, checker, docs.
2. Rerun the experiments (dev copy, then the prepared container) and hand the
   owner the new digest with the review and approval commands.
3. After approval: `starter-image-test`, CI green, export to the public
   starter, publish `:dev`, each when the owner says so.

## Pitfalls

- **Library-copy race.** A new container's entry point copies 8.9 GB of
  prebuilt libraries into `.lake`, marked by `.lake/.riscfree-copying`. Do
  not run `just` or `lake` in the container until that marker is gone (check
  `wslc logs <name>`); a concurrent Lake run created `.lake/packages/pico-fv`
  mid-copy and broke it once.
- **Unnecessary image rebuilds.** A cold `wslc build` takes about 33 minutes.
  Rebuild only when the Dockerfile, toolchain, or dependency pins change; use
  `just starter-image-patch` for final-stage-only changes. Never rebuild to
  test proof or script changes.
- `wslc run -d` can stop partway through a pull: `wslc pull` first.
- QEMU under `wslc exec -it` needs `timeout --foreground`.
- The image sets no default Lean or Rust toolchain; run tools inside a
  checkout, whose pins choose them.
- In bash, `set -e` is ignored inside a tested command; chain steps with `&&`.
- Stop containers by name only; never stop or remove all containers.
- `910d215`'s message lost its blank line, so its subject is two lines joined
  (cosmetic; not worth a force-push).
