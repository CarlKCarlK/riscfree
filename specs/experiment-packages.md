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

## Status

- [x] Generator, packaging, policy README, and the `popcount` experiment
  (`cca7184`, `6234992`, `6e73447`). The default export is byte-identical
  to that of `52c9513`. The popcount proof-free tree has the same file set
  as the hand-built recursive reader `36eaa9b` (apart from its `READER.md`)
  and a byte-identical registry. 15 focused regression tests run in hosted
  CI next to `just check-starter-export`.
- [x] Validate both popcount packages in disposable laptop volumes on the
  accepted 0.1.8 image (`cfe2c9d8`). Proof-free `5206b1d` (from `6e73447`):
  setup passed in 78 s, QEMU passed, the approval digest matched, and
  `just verify` gave only the expected unused-approval rejection. Solved
  `3bb1c3b` (from `6234992`; at `6e73447` only its marker changes):
  `just verify` passed in 72 s. Logs: `~/deldir/riscfree-experiment-packages/`.
- [ ] Make the default `AGENTS.md` and `docs/proof-guide.md` wording hold
  for proof-free variants. They currently describe and link to the stock
  proof (for example `traceLoad` and `popcount128Steps`), as in the
  `36eaa9b` reader.
- [ ] Reader command, digests shipped with the starter, proof-free bundles
  in the image, and release asset upload with verification of each
  variant's verdict.
- [ ] Recursive popcount: port the archived certificate to the 0.1.9
  infrastructure, then define the experiment.
- [ ] BoundedVec: define the experiment from ChatA's handoff.
