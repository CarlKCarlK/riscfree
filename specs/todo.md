# riscfree project checklist

Updated December 6, 2026.

[main:specs/todo.md](https://github.com/CarlKCarlK/riscfree/blob/main/specs/todo.md)
is the canonical list of **open** work, in priority order. Fetch `main` and
read `git show origin/main:specs/todo.md` from development branches; branch
copies are stale. Results, provenance, measurements, and past decisions are
in the [project history](history.md); record new results there or in the
linked technical documents and handoffs, and keep this file short. The
[starter maintenance record](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md)
tracks export provenance and public releases.

The research goal is to improve independent AI agents' ability to prove
compiled Rust correct or produce mechanically checked counterexamples. Time
to a usable local alpha matters more than time to publication. Never weaken
an approved specification or the trust model to speed up an experiment or a
release.

## Status terms

Use these terms, in this order, for every change and candidate:

- **Implemented**: on a development branch with its focused checks passing.
- **Integrated**: on the candidate branch (now `starter-cargo-linking`),
  reviewed, with focused checks passing, and delivered in a desktop alpha
  when it affects readers.
- **Accepted**: the exact candidate revision passed full laptop acceptance
  (`all --full`) and the hosted gates (normal, full, fresh starter,
  standalone export and verification, both image architectures).
- **Published**: the owner authorized the release, the version tag is
  pushed, and the public tag, image index, provenance, and attestation are
  verified.

Merging a development branch into `main` and pushing a tag always need the
owner's approval.

## Current state

| Work | Status | Where |
| --- | --- | --- |
| Starter 0.1.9 (experiment packages) | Published | [history](history.md#019-experiment-packages) |
| Common Cargo linking for the QEMU harness | Integrated; last full laptop acceptance was `66b5fdc` | `starter-cargo-linking` |
| Allocation ownership, six statements re-approved by the owner | Integrated | `bb47970`, `60c642f`; [spec](allocation-ownership-spec.md) |
| Approval snapshots kept out of proof-free bundles | Integrated | `2c97677` |
| Fixed-constants regression patch rebased | Integrated | `c5a37bf` |
| Chat 3 symbolic automation (`symbolic_alu`, `symbolic_regs`) | Integrated | `2fe3658`, `f647597` |
| Chat 2 decoding scalability (class theorems, `decode_table_fast`) | Integrated | `52fcd19`, `e0bb3fd`, `98191b4` |
| Combined desktop alpha (all of the above) | Delivered (smoke passed) | `riscfree-starter-local:alpha-cargo-98191b4` |
| Candidate `4b88712` (`98191b4` plus the recursive-64 counterexample fix) | Acceptance running | laptop `all --full`; hosted push 47727563786; full 47723432349 and fresh starter 47723298313 on `98191b4` |
| Third BoundedVec trial environment | Prepared, not started | `riscfree-starter-local:boundedvec-r3-98191b4` |

Known-good hosted checkpoint without allocation ownership: `3a04580`
(normal hosted run only). Keep the accepted `66b5fdc` checkpoint and the
published 0.1.9 release pinned.

## Priority 1: combined alpha, archival, and the third BoundedVec trial

- [x] Deliver the combined alpha `riscfree-starter-local:alpha-cargo-98191b4`
  (image `sha256:48c29d0cf2fb…`), from source `98191b4` and export
  `a505fe6`, a thin layer on `alpha-cargo-66b5fdc`. The fresh-volume smoke
  passed native tests, QEMU, `just verify` with statement approval
  (191 s, 162 s of it the Lean build), and all five offline bundle IDs.
  The proof-free bundles hold no approval snapshots and only `Spec.lean`
  and `ConcreteWitness.lean` routine files. Start a reader with
  `bash scripts/start-reader-alpha.sh ~/deldir/riscfree-starter-cargo-linking/alpha-98191b4.identity <prefix> <trial>`.
  Outstanding at delivery: full laptop and hosted acceptance; the solved
  experiment variants' migrated tables are checked only by CI's experiment
  package verdicts. Never use the `66b5fdc`, `6008d29`, or `60c642f` alpha
  images' `bounded-vec` bundles for a blind trial (snapshot leak; see
  history).
- [x] Archive the alpha's identity, export Git bundle, proof-free bundles,
  catalog, build, smoke, and focused-check logs with `SHA256SUMS`
  (verified) at `/mnt/d/riscfree-archive/alphas/alpha-cargo-98191b4/`.
  The image is not archived; it rebuilds from the base image and this
  layer. CChat's second trial is archived and verified at
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r2-62be015/`.
- [ ] Run the third independent BoundedVec trial on the combined alpha.
  The environment is prepared: image
  `riscfree-starter-local:boundedvec-r3-98191b4` (the alpha minus the old
  fixture's bundle), one-commit checkout `6a17abd`, identity
  `~/deldir/riscfree-boundedvec-r3/identity`, baseline archive and the
  recorded differences from the second trial at
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r3-baseline/`.
  - Baseline: CChat's second trial at `62be015` (2 h 06 min, about 340 k
    output and 51 M context tokens, 245 tool calls, 4,492 routine Lean
    lines, of which about 2,300 concern `memmove`; details in
    [history](history.md#independent-boundedvec-reader-experiment-december-5-2026)).
  - Same Rust source and tests and equivalent owner-approved statements.
    A fresh agent with no access to the CChat archive, its report or
    transcripts, the archived four-routine fixture, approval snapshots,
    or any other solution artifact.
  - Measure elapsed time, output tokens, cumulative context tokens, tool
    calls, routine-specific Lean lines, clean and cached verification
    times, and independent kernel replay time. Record the image, source
    revisions, prompt, failures, and interventions.
  - Do not add the Priority 4 or 5 investigations' results to this trial:
    it measures the decoding and symbolic-automation changes alone.
  - Archive both trials (environments, Git bundles, logs, reports) under
    `/mnt/d/`.

## Priority 2: production acceptance and Paper 1

- [ ] Accept candidate `4b88712`: laptop `all --full` (log
  `~/deldir/riscfree-starter-cargo-linking/laptop-4b88712.log`), hosted
  push (`47727563786`), and the `98191b4` full (`47723432349`) and
  fresh-starter (`47723298313`) runs (the only change since is one solved
  experiment proof, covered by the push run's experiment verdicts), then
  standalone export, standalone verification, and both image
  architectures. Confirm the [required migration regressions](history.md#required-migration-regressions)
  for Cargo linking: artifact selection, the checked constant pool
  (archive-member selector), the exact-ELF handoff, fresh and warm caches,
  and two identical exports with the experiment package matrix. Full mode
  now also runs `just full-acceptance-decode`, the exhaustive Sail decoding
  regression moved out of the ordinary build.
- [ ] Transfer the accepted production image to the desktop and verify its
  ID. Prepare release notes and exact publication commands; publish only
  with the owner's authorization.
- [ ] Paper 1 (technical Medium article). Scope claims to the evidence:
  - machine-code size and instruction counts from matching linked builds;
  - stack use only as proved (the starter's approved 64-byte budget; the
    112-byte range-insertion figure is inspected, not proved);
  - the completed 0.1.5 counterexamples instead of the partial 0.1.4
    accounts, distinguishing discovering a counterexample, proving a
    modeled execution, and an accepted certificate for the linked
    executable; the recursive trial was iterative;
  - functional correctness versus the full machine-level contract
    (four-222 returns the wrong value; recursive popcount exceeds its
    stack budget, with recursion bounded at 129 calls);
  - the BoundedVec trials (second and third) and proof reuse and
    development costs, including unsuccessful trials and interventions;
  - why riscfree verifies linked machine code, trusted assumptions and
    limits (collection state after `FULL`, single-call correctness, the
    ESP32-C3 shim boundary);
  - reproducible commands, timings, and links matched to the cited starter
    release and riscfree revisions.

## Priority 3: stale-artifact safeguards

- [ ] TODO0 Make every verification and benchmark script stop on a failed
  build before kernel replay or audit; never let replay of a stale artifact
  pass for verification of current source. Chat 2's decoding scripts delete
  a module's `.olean` before rebuilding it, but downstream stale artifacts
  remain a gap (for example, `mixed.sh checks` audited `MixedFast` without
  rebuilding it). Audit `verify.just`, `scripts/ci/`, the experiment
  benchmarks, `just full-acceptance-decode`, and the starter's `just
  verify` and `kernel-check`, and add a regression that edits a proof,
  breaks the build, and confirms replay and audit fail. Independent
  assignment: [stale-artifacts-assignment.md](stale-artifacts-assignment.md)
  (worktree not yet created).
- [ ] Document for agents that `lake build ... 2>&1 | tail` can report exit
  code zero after a failed build: use `set -o pipefail`, keep complete
  logs, and report success or failure explicitly.

## Priority 4: reusable verified compiler helpers (`memmove` first)

- [ ] Investigate reusable verified compiler-helper certificates, starting
  with `memmove`. In CChat's second trial about half of the routine's Lean
  (tables, step lemmas, loop invariants, three paths, cross-image
  rebasing) concerned `memmove` and its trampoline, and its 246-entry
  table dominated build and replay (since reduced by `decode_table_fast`).
  A routine should cite a certificate proved once, outside the routine,
  while the checker still verifies the helper's actual linked bytes in
  this executable, the premises at each call (alignment, overlap, no-wrap
  bounds, stack budget), and its memory effects (frame and written range).
  Independent assignment:
  [compiler-helpers-assignment.md](compiler-helpers-assignment.md);
  worktree `../worktrees/riscfree-compiler-helpers` (branch
  `compiler-helpers` at `98191b4`).
  Keep results out of reader-visible material until the third trial ends.

## Priority 5: full-domain coverage and symbolic boilerplate

- [ ] Analyze the finished BoundedVec proofs for reusable coverage
  abstractions (layout constructors with built-in separation proofs,
  register-file builders, `ConcreteWitness` extensions) and for why the
  reader wrote routine-specific pure-step helpers and per-instruction
  lemmas despite the shared symbolic layer (missing operation, hard to
  find, or thinly documented). Propose abstractions for review with line
  counts before and after on the BoundedVec and `popcount128` coverage
  proofs. Independent assignment:
  [full-domain-coverage-assignment.md](full-domain-coverage-assignment.md);
  worktree `../worktrees/riscfree-full-domain-coverage` (branch
  `full-domain-coverage` at `98191b4`).
- [ ] Measure fresh-reader construction effort for Chat 3's symbolic
  automation and the arithmetic and layout guide (the third trial supplies
  one measurement; do not claim reductions before then).
- [ ] Investigate `grind` against explicit rewriting followed by `omega`
  (bitvector-to-`Nat` conversions, address arithmetic, symbolic register
  updates), including a small curated `@[grind]` set against explicit
  `grind only` lists. Measure proof length, elaboration, replay, and
  robustness to removed default rules. Use published routines or
  synthetic goals.

## Priority 6: retire the archived four-routine BoundedVec fixture

- [ ] Retire `starter-experiments/bounded-vec` (u32 and Pair) once the new
  u32-only BoundedVec experiment is verified and ready to replace it.
  Started: the permanent archive is done and the coverage plan is in
  [bounded-vec-fixture-retirement.md](bounded-vec-fixture-retirement.md).
  - Archive first under `/mnt/d/` and in Git (tag the last revision that
    verifies it), with specifications, proofs, approvals, snapshots, and
    reproduction instructions (revision, image, commands).
  - Preserve its unique coverage as small separate regressions where the
    new experiment lacks it: trap-aware `OutcomeBehavior` statements and
    QEMU expected-trap tests; a linked compiler-builtin callee (`memmove`)
    with `CallerContext` nested calls; an indirect (pointer-returned)
    result ABI; one specification for two element types; 42 checker
    self-test rejections; and a large proof that exercises shared
    infrastructure at scale.
  - Then remove it from CI (`Experiment package verdicts`,
    `test-experiment-packages`, the laptop `proof-experiments` step),
    packaging, the catalog, and future approval migrations.
  - Retire the deferred `OutcomeBehavior` legacy-equivalence theorem (the
    trap-aware analogue of `Legacy.verifiedCall_of_unowned`) unless a
    remaining statement needs it; otherwise add it as a source-only test
    outside every approval closure.

## Later

Revisit when an observed reader blocker or the owner raises their priority.

Release and CI:

- [ ] Automate laptop-to-desktop image transfer with exit-status checks,
  image identity verification, timings, and cleanup only after
  confirmation (0.1.5 measured about 45 MB/s; the desktop `/mnt/c` write
  was the bottleneck).
- [ ] Preserve the desktop transient-service and SSH-heartbeat recovery
  procedure in the [local CI runbook](../docs/starter-local-ci.md),
  including that the build lock must be free before a retry.
- [ ] Measure warm reuse of the per-export image cache manifests.
- [ ] Record elapsed time from assignment to a usable desktop alpha for
  each alpha, with the Lean rebuild and reuse cost.
- [ ] Investigate seeding GitHub Actions with locally compiled Lean
  artifacts.
- [ ] Profile `just verify` latency on unchanged, Rust-only, proof-only,
  and specification edits before proposing speedups.
- [ ] Address custom-tactic I/O in the proof source audit (`elab` and
  `macro` definitions).
- [ ] Revisit the starter root layout under `infrastructure/`.
- [ ] Review the XIAO ESP32-C3 firmware separately
  ([pull request 1](https://github.com/CarlKCarlK/riscfree/pull/1)).
- [ ] Align the published walkthrough with the final Rust example in a
  later starter release.

Reader experiments:

- [ ] Keep the trial protocol: fresh agents, isolated volumes, the fixed
  initial prompt, clean-baseline and iterative trials recorded separately,
  full archives (sources, diffs, prompts, agent and model, timestamps,
  revision, image, compiler, verdict), and the effort measures listed in
  the [history](history.md#independent-reader-experiments).
- [ ] Test unfamiliar correct implementations (for example Kernighan's
  population count) and build a held-out suite of correct and
  deliberately incorrect implementations.
- [ ] For examples that use panic, investigate termination contracts that
  separate routine-level panic invocation from executable-specific
  handling.

Proof construction and tooling:

- [ ] Concrete execution for recursive traces: profile `whnf` and `isDefEq`
  costs, accept ordinary definitions in `concrete_run`, compose named
  intermediate states, and add recursive regressions. Do not raise
  heartbeat or recursion limits except as diagnostics.
- [ ] Document how to isolate a failing theorem before repeating expensive
  module builds, and profiling recipes for heartbeat exhaustion and
  expensive definitional equality (such as the 844-second recursive build
  failure).
- [ ] Investigate proof robustness under harmless changes to imports,
  lemma sets, and context; prefer explicit lemma sets.
- [ ] Speed up `DecoderNormalForm` elaboration and replay (about 145 s
  replay; now the only listed slow replay, and the fallback of
  `decode_table_fast`).
- [ ] Generalize the instruction-lemma generator, split step lemmas for
  parallel elaboration, and consider a fast `just check`.
- [ ] Remove `--reference` from `scripts/AxiomAudit.lean` once
  module-by-module selection has agreed through more proof additions.

RangeSetBlaze and machine-code proofs (beyond the article):

- [ ] Correctness over sequences of successful insertions; range removal;
  collection-trait contracts and backends.
- [ ] Compositional static stack bounds, including complete range
  insertion.
- [ ] Shims: the range-insertion firmware shim, the pair insertion and
  removal shims (ideally one generic proof), link-offset
  parameterization, and a halfword-aligned caller under Zca.
- [ ] Retire the trapping range-insertion proofs after moving shared
  definitions; share RawVec insert and remove definitions; modernize the
  original popcount proofs; prove the converse of
  `Environment.ofMachine`; consider a common 31-register snapshot.
- [ ] Revisit merging the mathematical repository's `python` branch.

## Obsolete or superseded proposals

Listed for the owner's confirmation; each remains in the
[history](history.md) with its original wording.

- Split `RangeInsert.DeleteTable` and `InsertTable` for parallel
  elaboration: `decode_table_fast` cut their builds from 162 s and 132 s
  to about 10 s each, and their replays to about 4 s.
- Chunked tables and reusable per-word decoding certificates: superseded by
  Chat 2's reusable per-mnemonic agreement theorems (integrated).
- A targeted alpha patching 0.1.6, and "establish a fast reproducible
  alpha procedure": done by `scripts/build-alpha-layer.sh`.
- Evaluate and record the 0.1.6 recursive reader result and compare it
  with the 0.1.5 proof: recorded (`f538f3a`, `636f9d7`).
- Repeat four-222 and recursive popcount on the 0.1.6 alpha: superseded by
  the BoundedVec trials; reinstate only for the held-out suite.
- Recover the four-222 proof sources: recovered with the 0.1.5 recursive
  archive.
- Review the export-check candidate (`52c9513`) and the continuation
  milestone before integration: both integrated in 0.1.9.
- The separate `CallerRegion` ownership finding: resolved by allocation
  ownership.
- Port the per-replay timing fix to `main`'s `kernel-check`: done on
  `starter-cargo-linking` (per-module time files); closes when it merges.
- Decoding-proof scalability and the general verified decoder: integrated
  (Chat 2); remaining cost is `DecoderNormalForm` (Later).
- The general "prioritize symbolic instruction execution automation" item:
  partly integrated (Chat 3) and otherwise subsumed by Priority 5.
- Document parallel local and hosted CI: now in `AGENTS.md` and the
  [starter workflow](../docs/starter-workflow.md).
- Public 0.1.6 publication (deferred by the owner): superseded by 0.1.9.
- Use the shared checklist in the second BoundedVec trial: done in that
  trial.
