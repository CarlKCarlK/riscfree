# Stale verification artifacts

Rebased onto `cb360cb` (`origin/main`, incorporating merged `080cb6a` / `v0.1.10`;
original baseline `98191b4` preserved at local ref
`refs/backups/stale-artifacts-fefbf7f`). This integration series is on the
local `stale-artifacts` branch for `v0.1.11`.

An older `.olean` can survive a failed Lean build. The regression saves and
restores an artifact and its Lake trace, then breaks the source without
advancing its timestamp. The raw kernel replay still succeeds on the old
artifact. The verification recipes fail at the new build. A separate test
puts a broken module in the full-acceptance library, outside the default
build. That default build succeeds and the raw axiom-path checker can read
the old module. The guarded axiom-path recipe selects the named module as a
build target and fails.

## Verification paths

| Path | Finding and change |
| --- | --- |
| Root `just prove`, `audit-proofs`, `axiom-audit`, and `kernel-check` | The combined recipes already stopped on a nonzero build. The declaration audit alone skipped the build. The default Lake target also did not explicitly cover the modules enumerated by the audit and replay. The shared build now includes the actual source paths and audited dependency module targets, and retains the default targets (`@`). `axiom-audit` remains `[private]` and now depends on `build-proofs`. The replay's slow-module order is checked against the same target list. No new public recipes were added; `proof-targets` and `axiom-paths-for` are `[private]` helpers. |
| Root `axiom-paths` and `instruction-axiom-paths` | Both could load cached modules directly. The shared `axiom-paths-for` recipe builds the modules named by the checker arguments before launching it. The executable-instruction roots, allowlists, and expected axioms are preserved. |
| Root `full-acceptance-decode` | The build already stopped the recipe on failure. It built the full-acceptance library but the declaration audit also walks the project proof tree. The build now covers both, including an explicit target for the module replayed. |
| Root `LinkedBytes.lean`, firmware and emulator | The Cargo and Lean steps already gate the linked checks, and the pipelines use `pipefail`. `build-raw-vec` calls `just build-proofs`, which covers `LinkedBytes.lean`'s proof imports via the shared `proof-targets` build before checking either set of ELFs. |
| Hosted `verification.yml` and `restore-verification-build` | The producer saves only after `just prove` succeeds. The same-run archive is checked against the checkout commit, and fallback caches key on source paths and configuration. Neither cache mechanism establishes freshness by itself. `verification.yml` itself required no workflow-level changes because every consuming step after `restore-verification-build` (`check-starter-linked-call.sh`, `build-concrete-fixtures.sh`, `just kernel-check 2`, `just full-acceptance-decode`, `check-experiment-packages.sh`, starter `just verify`, `check-starter-export-intent.sh`, and starter `just kernel-check`) now reaches a `--rehash` build gate before reading artifacts. The archive transfer and CI check flags are preserved. |
| `scripts/ci/local.py` and `scripts/ci/remote.py` | Local CI executes the workflow steps with Bash `errexit` and `pipefail` and checks subprocess status. The remote launcher propagates status from the pinned revision's local CI. Reused artifacts reach the same explicit builds. Neither launcher needed changes. |
| Exported starter `verify`, `prove`, `setup`, and `kernel-check` | The staged verifier already waits for the proof build and harness, and exits before the declaration audit and linked checks after a Lean build failure. It now explicitly builds the registry, uses the shared declaration audit gate, and rehashes the modules named by the executed-instruction audit. Setup and replay also require current artifacts. |
| `check-starter-linked-call.sh`, `build-concrete-fixtures.sh`, `check-concrete-fixtures.sh`, and `check-starter-export-intent.sh` | Restored or prebuilt modules were assumed at the direct checker or copy sites. Rehash the linked-call module, the concrete source modules before export seeding, and the registry before standalone checker evaluation. |
| `check-experiment-packages.sh`, statement review, and fixed-constants regression | Package checks use guarded starter entry points and propagate pipeline failures. Statement review already explicitly builds its registry or requested specification and checks Lake's exit status. The fixed-constants positive check uses starter `verify`. Its negative `grep` can match a byte mismatch from an old proof compared with a new ELF if the proof build is skipped. The guard now checks current inputs before that comparison, and the negative match criteria are preserved. |
| Decoding `mixed.sh` | The checks phase used to consume old `MixedBaseline` and `MixedFast` files. It now regenerates and builds both before replay or audit. The generators use the current table and statement with the selected benchmark tactic. The agreement extract no longer attempts to delete the exhaustive theorem that moved to the full-acceptance library. |
| Decoding `benchmark.sh` | The composition, edit, replay-only, and audit phases could consume surviving scratch artifacts. Each phase regenerates and builds every scratch input it replays, audits, or imports. The edit phase builds the unchanged chunks outside the timed edit. Both decoding scripts rehash their project imports. |
| `lean-automation/pilot.py`, symbolic automation, whole-routine and symbolic-execution benchmarks | Measured proofs already used checked compiler exits, while their imported Lake artifacts were assumed warm. The runners now build the imports before measuring. The archived symbolic-execution comparison builds the current symbolic layer against the same archive imports used for the paired proofs. Discovery passes in Python still allow expected proof failures and never replay their artifacts. |

The inspected build-to-check pipelines preserve exit status. In particular,
`lake build … 2>&1 | tail` can return the status of `tail` after Lake fails.
Use `set -euo pipefail` in Bash recipes. Keep the complete output in a log
and inspect the tail after recording or checking the build's exit status.

## Trusted checker review

The Lean kernel replay, declaration audit, axiom-path checker, linked-byte
checker, and starter routine and statement checkers are unchanged.

- **Rejection-only changes:** adding the `slowest-replays` membership check in
  `kernel-check`, passing explicit `proof/*.lean` paths to `lake build --rehash`
  (files outside every library glob fail the build), making `axiom-audit` depend
  on `build-proofs` (while `verify_starter.sh` passes `--no-deps` after its
  completed build stage to avoid concurrent builds), and gating `axiom-paths`,
  `instruction-axiom-paths`, and `full-acceptance-decode` on builds of the exact
  checked modules.
- **Changes that can also turn a prior rejection into a pass:** adding explicit
  `lake build --rehash` calls before standalone checkers, fixture scripts, and
  benchmark runners (`axiom-paths-for`, `check-starter-linked-call.sh`,
  `build-concrete-fixtures.sh`, `check-concrete-fixtures.sh`,
  `check-starter-export-intent.sh`, and the experiment benchmarks). When a
  module was previously missing from the cache or stale, building the current
  source can now succeed and allow the unchanged checker to pass. In
  particular, a module outside the default Lake target can pass when its
  explicit target builds. The regression also exercises the reverse case, where
  the old artifact passes the raw checker but the current build fails.

No public recipe names or visibilities changed (`axiom-audit` remains
`[private]`; `proof-targets` and `axiom-paths-for` are `[private]`).

Lake's input trace and the locked dependencies remain part of the existing
build assumptions. This addresses ordinary warm and restored caches with
their matching traces. It assumes source and artifact directories stay
stable during a verification invocation. Direct `lake env lean --run`
invocations remain low-level checker commands and can read old artifacts.

## Validation and cost

All validations ran on cores 8–15 (`nice -n 19 ionice -c3 taskset -c 8-15`,
`LEAN_NUM_THREADS=4`, `CARGO_BUILD_JOBS=4`, `-j 4` for `kernel-check`) with
logs under `~/deldir/riscfree-stale-artifacts/final/`:

- Root `just prove`: PASS (wall 209.54 s; includes `audit-proofs`,
  `instruction-agreement`, `axiom-paths`, `instruction-axiom-paths`, linked-byte
  checks, emulator, and negative linked checks).
- Root `just kernel-check 4`: PASS (wall 420.64 s, 193 modules replayed).
- Root `just full-acceptance-decode`: PASS (wall 96.28 s, 11,245 declarations
  audited, `FullAcceptance.SupportedDecode` replayed).
- Fresh starter `just verify`: PASS (total 159.9 s, wall 160.16 s; Lean proof
  build 127.8 s; comparable to the earlier 167.4 s run). In `audit-proofs`,
  `fetch-proof-deps` runs once directly and once as a dependency of
  `build-proofs`, which is a fast marker check once dependencies are present
  (3.3 s total in starter `verify`).
- Fixture and export checks: `scripts/check-starter-export-intent.sh`,
  `scripts/check-starter-linked-call.sh`, and
  `scripts/check-concrete-fixtures.sh` all PASS.
- Stale-artifact regression (`experiments/riscfree-stale-artifacts/regression.sh`
  with the rebased fixed-constants patch from `080cb6a`): PASS (wall 159.12 s;
  all 8 cases rejected at build: `root-kernel`, `root-audit`, `root-prove`,
  `starter-kernel`, `starter-audit`, `starter-verify`, `outside-axiom-paths`,
  and `starter-fixed-constants`).
- Benchmark smoke checks: `decoding/benchmark.sh aliases`,
  `decoding/mixed.sh fast`, `symbolic-automation/benchmark.py --trials 1`, and
  `whole-routine/benchmark.sh 1` all PASS; `pilot.py`, `benchmark.py`, and
  `symbolic-execution/benchmark.sh` pass syntax checks (`py_compile` / `bash -n`;
  `symbolic-execution/benchmark.sh` requires an external archive checkout at
  `f538f3a7617be33ff3d4462f225197260b5c97d4` not present in this repository).

## Reproduction

Start in the source checkout with a working warm Lake cache. Choose a new
directory in the investigation's cache and a new log directory. Export and
seed the starter from the revision under test, then run the regression.

```bash
nice -n 19 ionice -c3 taskset -c 8-15 just export-starter "$starter"
nice -n 19 ionice -c3 taskset -c 8-15 python3 scripts/seed_starter_artifacts.py "$starter"
nice -n 19 ionice -c3 taskset -c 8-15 bash \
  experiments/riscfree-stale-artifacts/regression.sh "$starter" "$logs"
```

The regression edits only the supplied disposable starter and temporary
proof fixtures in the source checkout. It restores their sources and
leaves the logs and test artifacts for inspection. Its fixed-constants
case runs a broken copy of the existing positive-stage patch and checks
that the declaration audit, linked-byte checks, and axiom-path audit never
start.

On the assignment baseline, the fixed-constants patch predates the migration
to the fast decoder. Use the already-rebased fixture from candidate
`080cb6a` as the optional third argument. Once integrated on that candidate
or a successor with the rebased fixture, the test reads the checked-in
fixture by default.

```bash
git show 080cb6a:scripts/fixtures/starter-popcount128-fixed-constants.patch > "$rebased_patch"
nice -n 19 ionice -c3 taskset -c 8-15 bash \
  experiments/riscfree-stale-artifacts/regression.sh "$starter" "$logs" "$rebased_patch"
```

## Integration

Local commits on `stale-artifacts` (rebased onto `cb360cb` / `v0.1.10`):

1. `780a337` — Guard proof audits, replays, and starter verify against stale artifacts
2. `04288e9` — Rehash Lean modules in starter fixture and export checks
3. `4de0bc0` — Rebuild benchmark imports and scratch modules before replay or audit
4. `f6788b7` — Add stale-artifact regression test and findings report
5. `1572517` — Wait for declaration audit before axiom-paths rehash in verify_starter.sh
6. (This commit) — Record `v0.1.10` rebase validation and integration commit list

Rebased validation on `1572517` (cores 8–15, `nice -n 19 ionice -c3`,
`LEAN_NUM_THREADS=4`, logs in `~/deldir/riscfree-stale-artifacts/rebase-080cb6a/`):

- Root `just prove`: PASS (170.54 s)
- Clean starter export (`just export-starter`) + `seed_starter_artifacts.py`: PASS
- Fresh starter `just verify`: PASS (total 201.75 s / wall 201.81 s; `Declaration axiom audit` 25.05 s completed before `Executed-instruction axiom audit` 12.65 s)
- `experiments/riscfree-stale-artifacts/regression.sh` (default checked-in fixed-constants patch): PASS (187.76 s; all 8 cases rejected at build)
- `scripts/starter-fixed-regressions.sh` (positive fixed-constants + negative four-222): PASS (318.56 s)
- `scripts/check-starter-export-intent.sh` and `scripts/check-starter-linked-call.sh`: PASS
- `scripts/build-concrete-fixtures.sh` (clean worktree end-to-end): PASS (429.06 s)

Ready for `v0.1.11` integration on `main` after maintainer review.
