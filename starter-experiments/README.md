# Starter experiments

Each directory here defines an experiment that readers can reproduce with
a riscfree-starter release, in two variants generated from a single source:

- **proof-free:** the Rust code, the approved specifications and approvals,
  the tests, and the infrastructure, with no proof. It starts an independent
  attempt.
- **solved:** the same workspace with the completed proof or incorrectness
  certificate.

The default starter keeps its verified `popcount128`. Experiments can opt
in to shipping a source-only patch with the default export.

## Layout

```text
starter-experiments/<name>/
  experiment.json   # what to remove, what counts as the solution, and the validated version
  README.md         # optional notes for maintainers; never exported
  solved/...        # files added to the default export (replacing any at the same path)
  proof-free/...    # files that replace or add to the proof-free variant only
```

`experiment.json` requires the first seven keys. `source_example` is optional.

| Key | Meaning |
| --- | --- |
| `title`, `description` | Short text for the experiment list; must not reveal the outcome |
| `starter_version` | The starter version the experiment was validated against |
| `verdict` | `correct` or `incorrect`: what the solved variant establishes |
| `publish` | `false` keeps a held-out experiment out of releases and images |
| `remove` | Default-export paths deleted before adding `solved/` (a trailing `/` selects a directory) |
| `solution` | Solved-variant paths deleted from the proof-free variant |
| `source_example` | Expose the source, tests, and emulator files as an offline `just example <name>` patch in the default starter |

The solved variant is the default export minus `remove`, plus `solved/`. The
proof-free variant is the solved variant minus `solution`, plus `proof-free/`.
The approvals file (`proof/Routines/approved-statements.txt`) can't be part
of the solution or a proof-free replacement, so both variants approve exactly
the same statements. Before writing a proof-free variant, the exporter refuses
any solution path, any copy of a solution file, and any name that only the
solution files declare (counting the replaced registry as solution).

## What readers see

The default export writes `infrastructure/experiments.json`, the catalog of
experiments published for its starter version (`publish` true and
`starter_version` equal to `starter/VERSION`). It lists only the `proof-free`
variant (never `solved`), recording its bundle name and the commit ID that
`just package-experiment` produces, so the starter's `just experiment` can
check a downloaded bundle. The catalog omits `verdict`, and titles and
descriptions must stay neutral, because readers see the list before an
independent attempt. Experiment variants do not include the catalog.

Keep complete worked examples out of shared documentation, so the starter
provides tools rather than answers to the article's exercises.

## Commands

```bash
just export-experiment popcount proof-free <dir>    # write the tree only
just package-experiment popcount proof-free <dir>   # one-commit repository and bundle
just package-release-experiments <empty-dir>        # published proof-free bundles and SHA256SUMS
just package-ci-experiments <empty-dir>             # all current-version proof-free + solved bundles (CI only)
just test-experiment-packages                       # generator regression tests
```

A package is a Git repository with one commit, tagged `experiment-baseline`,
and its bundle `<name>-<variant>-<version>.bundle`. The commit has a fixed
author, date, and message, so the same riscfree commit always yields the same
commit ID. The proof-free and solved repositories share no history.

## Published experiments are immutable

An experiment is validated against one starter version, named by
`starter_version`. The exporter generates it only while `starter/VERSION`
equals that version. The release for that version publishes its bundles as
GitHub release assets, and they are never regenerated or replaced. To
reproduce them, rerun `just package-experiment` at the riscfree commit that
the starter release was exported from; the commit IDs must match.

When the starter version changes, earlier experiments are neither rebuilt
nor reverified. Their directories stay here as the record of what was
published. Carrying an experiment forward is a deliberate decision: change
its `starter_version` and validate it again, as for a new experiment.
`popcount` follows the default starter and is carried forward with each
release.

Riscfree's branches are public, so never commit a held-out experiment
(`publish` false) here before its trials finish. Prepare it from a private
copy of this layout instead.

Only proof-free packages are cataloged, placed in the container image, or
published as release assets. Solved packages are built only for internal
regression checks (`just package-ci-experiments`).

Riscfree is public and contains the solutions. A proof-free workspace is
independent only when the agent also has no network access, as in the
controlled reader trials.
