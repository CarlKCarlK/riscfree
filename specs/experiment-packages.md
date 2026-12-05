<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Starter experiment packages

Approved by the owner on December 4, 2026, with the revisions below.
Development branch: `experiment-packages` in
`../worktrees/riscfree-experiment-packages`. The branch is based on the
export-check candidate `52c9513`, because BoundedVec and RawVec experiments
need its handling of discarded Rust helpers. Publication waits for 0.1.9.

## Goals

- Keep the default starter, with its verified `popcount128`, unchanged.
- Let readers select and reproduce other experiments, including an
  independent proof-free popcount, recursive popcount, and BoundedVec.
- Provide a proof-free and a solved variant of each experiment.
- Keep completed solutions out of a proof-free workspace and its Git history.
- Generate packages from a single source, without manually maintained copies
  or synchronized starter branches.
- Keep the VS Code container workflow simple.

## Architecture

1. **One source per experiment.** `starter-experiments/<name>/` in riscfree
   holds `experiment.json`, a `solved/` overlay on the default export, and a
   `proof-free/` overlay. The manifest names the paths to remove, the
   solution paths, the verdict (`correct` or `incorrect`), whether to
   publish, and the starter version the experiment was validated against.
   None of this reaches the default export.
2. **Two generated variants with no shared history.**
   `just package-experiment <name> proof-free|solved <dir>` writes a
   one-commit Git repository tagged `experiment-baseline` and its bundle
   `<name>-<variant>-<version>.bundle`. A fixed author, date, and message
   make commit IDs reproducible. Before writing a proof-free variant, the
   generator rejects solution paths, copies of solution files, and names
   declared only by the solution. Both variants keep the same approvals.
3. **Immutable, version-tied publication.** An experiment is generated only
   while `starter/VERSION` equals its `starter_version`. Its release
   publishes the bundles as GitHub release assets, and they are never
   regenerated or replaced. Later starter releases neither rebuild nor
   reverify earlier experiments. Carrying an experiment forward is a
   deliberate revalidation. The default-derived `popcount` experiment is
   carried forward with each release.
4. **Distribution.** Release assets hold both variants and `SHA256SUMS`.
   The container image may include the small proof-free bundles, but never
   solved packages beyond the default starter's own popcount proof. Held-out
   experiments (`publish = false`) never reach release assets, images, or
   public refs.
5. **Reader experience.** The default path does not change. In the
   container, a reader runs a command such as `just experiment <name>
   [solved]`, which checks the bundle against digests shipped with the
   starter and clones it into `/workspace/<name>`, then opens that folder in
   VS Code. An independent attempt uses a fresh container with its own
   volumes and no network.

## Paper 1 experiments

Paper 1 introduces direct machine-code verification, counterexamples, and
human-approved specifications through popcount variations, and culminates
in BoundedVec through insertion. Paper 2 verifies RangeSetBlaze's range
insertion through traits and bounded storage.

| Experiment | Routine and specification | Solved variant |
| --- | --- | --- |
| `popcount` | Stock `popcount128`, 64-byte budget | Correctness proof (the default starter's) |
| `popcount-four-222` | `popcount128` with an added input check, stock 64-byte budget | Counterexample certificate recovered from the 0.1.5 trial |
| `popcount-recursive-64` | Recursive `popcount128`, stock 64-byte budget | Stack-budget counterexample, from the December 3 trial |
| `popcount-recursive-4128` | Same Rust code, reviewed 4,128-byte budget | Correctness proof, from the December 4 trial (`51d2a53`) |
| `bounded-vec` | Generic construction and insertion specialized to `u32` and `Pair`, with four approved specs | Correctness certificates including both intentional traps and the reusable linked memmove proof, from `6a1321f` |

Catalog titles name the budget but not the outcome. The experiment sources
are on branch `candidate-0.1.9`. The original trial evidence is in
`/mnt/d/riscfree-archive/`.

## Source-only article walkthrough

`just example boundedvec` applies an offline patch shipped in the default
checkout. The patch is generated from the same BoundedVec Rust sources,
tests, and harness as the experiment packages. The starter's Lean
specifications, proofs, and approvals stay in place for the
specification-development walkthrough.

## Status

- [x] Generator, packaging, policy README, and the `popcount` experiment.
  The default export was byte-identical to that of `52c9513` before the
  catalog and documentation changes below.
- [x] Validate the first popcount packages in disposable laptop volumes on
  the accepted 0.1.8 image (`cfe2c9d8`): proof-free gave only the expected
  unused-approval rejection; solved passed `just verify`.
- [x] Variant-neutral `AGENTS.md` and proof guide. The worked four-222
  counterexample moved to `docs/worked-counterexample.md`, so an
  experiment can list it as solution.
- [x] Reader experience: `just experiment` and the image's
  `riscfree-experiment` use the catalog `infrastructure/experiments.json`
  (package commit IDs, no verdicts), refuse any other commit, warn when other
  checkouts share the volume, and fetch solved variants only from an
  interactive terminal. The image may carry proof-free bundles. Laptop
  end-to-end test on a patched 0.1.8 image: an offline fresh volume built,
  set up, and verified the proof-free workspace as expected.
- [x] Release machinery: `just package-release-experiments` (bundles whose
  commits match the catalog, and `SHA256SUMS`), `just check-release-experiments`
  (each bundle in disposable volumes against its verdict), and the same
  checks natively in the hosted proof job.
- [x] Define `popcount-recursive-64` and `popcount-recursive-4128` from the
  archived trials. Both variants reproduce the archived sources exactly.
- [x] Integrate `7aaff07` as `196110d` and add both four-222 variants.
  The eight-bundle laptop compatibility gate at `2f239ab` on the accepted
  0.1.8 image checked all verdicts, including the recursive correctness proof.
- [x] Package generic BoundedVec through insertion from Chat A's verified
  `6a1321f` handoff. The two variants preserve the same four approvals.
- [x] Pass the hosted and guarded laptop checks of integrated 0.1.9
  source `8bd3629` and export `7315dc3`, including all ten experiment
  verdicts and fresh-volume image acceptance. See the
  [canonical checklist](todo.md#019-experiment-packages).
- [x] Publish and independently check the [version-matched release assets](https://github.com/CarlKCarlK/riscfree-starter/releases/tag/v0.1.9)
  and the production AMD64 and ARM64 image after owner approval. The
  desktop alpha includes proof-free bundles for offline use. The production
  image reads bundles from the published release assets.
