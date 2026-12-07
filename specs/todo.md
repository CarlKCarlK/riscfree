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
| Starter `0.1.10` (`080cb6a` / export `77f0752`) | **Published & verified** | Merged to `main` (`6d25f25`); `bounded-vec-fixture-final` tagged at `080cb6a`; `v0.1.10` tag `Verify` (`47854253526`) and `Container image` (`47854253483`) passed; GHCR `sha256:b153562f...` SLSA provenance verified; desktop image `riscfree-starter-local:candidate-0110-080cb6a` (`sha256:75fa83a1...`) transferred & verified |
| Third BoundedVec trial | **Completed & archived** (CChat, `3dcc862`) | `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r3-3dcc862/` (4,904 new Lean lines, ~2 h 07 m active, `just verify` 189.8 s, 77 modules replayed) |
| Fourth BoundedVec trial (r4) | **Completed & archived** (CChat, `cb5ee80`, 46.1 min, `claude-opus-5-5`) | `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r4-cb5ee80/` (2,669 new Lean lines vs. 4,904 in r3; 0 `memmove` / 0 `Riscfree/` lines; 46.1 min vs. ~2 h 07 m; 185.6 k vs. 401.8 k output tokens; `Nonvacuity` replay 4.89 s / 7.28 GB vs. 81.5 s / 19.0 GB; 85 modules replayed in 4 m 44.2 s). **Proof-library development frozen for Article 1.** |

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
- [x] Run the third independent BoundedVec trial on the combined alpha.
  **Completed and archived** (`3dcc862`, branch `bounded-vec-reader-3`,
  proof commit `d32f8b4`, report `EXPERIMENT_REPORT.md`, verified
  `MANIFEST.sha256` at
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r3-3dcc862/`).
  - Both `bounded_vec_new` (0 B stack) and `bounded_vec_insert` (64 B stack)
    proved with `VerifiedCall` and full input coverage; `just verify` passed
    in 189.8 s (24 expected rejections, 72 axioms), `just kernel-check 2`
    replayed 77 modules (`Nonvacuity` 81.5 s, peak 19.0 GB); zero diff on
    Rust source, tests, `Spec.lean`s, approvals, pinned files, and
    infrastructure.
  - Measured effort: 4,904 new Lean lines (1,985 `memmove`, 2,046 routine,
    547 general `RV32/`, 326 coverage), ~2 h 07 m wall time excluding a
    3 h 07 m usage-limit pause (5 h 13 m total), 256 API requests, 401.8 k
    output tokens, 47.5 M cache-read tokens, 118 Lean build calls (slowest
    failed build: 1,153 s coverage timeout).
  - Baseline comparison: CChat's second trial at `62be015` (2 h 06 min,
    ~340 k output / 51 M context tokens, 245 tool calls, 4,492 routine Lean
    lines, ~2,300 `memmove`). `decode_table_fast` eliminated the decoding
    bottleneck, leaving `memmove` (1,985 lines), cross-image calls,
    `WordContext` gaps, and symbolic coverage (81.5 s / 19 GB) as the main
    remaining reader costs.

## Priority 2: production acceptance and Paper 1

- [x] Accept candidate `080cb6a`: laptop `all --full` **passed**
  (11,385.78 s; `build-image` 3,265.64 s, `image-acceptance` 932.14 s,
  fresh clone to `just verify` 152 s, warm 51 s; peak CPU 60.05 C; log
  `~/deldir/riscfree-starter-cargo-linking/laptop-080cb6a.log`), hosted
  push (`47733331994`), full (`47733454430`), and fresh starter
  (`47733457442`) **passed**, two identical standalone exports verified
  (`77f0752` on `candidate-0.1.10-080cb6a`), standalone Verify
  (`47753995638`: QEMU + Lean) **passed**, and both image architectures
  (`47753995012`: toolchains, `amd64`, `arm64`, publish skipped)
  **passed**. All [required migration regressions](history.md#required-migration-regressions)
  for Cargo linking and `just full-acceptance-decode` passed. Final merge,
  fixture archival tag, and release publication remain deferred for owner
  authorization.
- [x] Merged `starter-cargo-linking` (`080cb6a`) into `main` (`6d25f25`)
  with owner approval, tagged `bounded-vec-fixture-final` at `080cb6a`, and
  confirmed `main`'s `verify.just` `kernel-check` writes per-module `.time`
  files.
- [x] Complete `v0.1.10` publication and desktop image availability:
  `v0.1.10` tag on `CarlKCarlK/riscfree-starter` (`77f0752`) passed both
  `Verify` (`47854253526`) and `Container image` (`47854253483`, `amd64` +
  `arm64` + multi-arch publish). GHCR index
  `sha256:b153562f920fcf6713705bcc3e7d12bafb76ab880c95db91203f5cab0186fe79`
  passed `gh attestation verify`. Accepted laptop image transferred to
  desktop with matching SHA-256 (`aeb94345...`) and verified as
  `riscfree-starter-local:candidate-0110-080cb6a` (`sha256:75fa83a1...`).
- [x] Run the fourth independent BoundedVec trial (r4) on the `v0.1.11`
  local alpha. **Completed and archived** (2026-12-07 08:49–09:35 PST,
  46.1 min total / active, `claude-opus-5-5`, 0 human interventions,
  container `791d56f1ea55` preserved unmodified; verified `MANIFEST.sha256`
  and `COMPARISON-r3-vs-r4.md` at
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r4-cb5ee80/`).
  - Both routines proved with `VerifiedCall` and full coverage; `just verify`
    passed (~44.3 s warm; Lean build 5.13 s, 72 axioms), `just kernel-check 2`
    replayed all 85 modules in 4 m 44.2 s (slowest new module 6.52 s;
    `BoundedVecInsert.Nonvacuity` 4.89 s / 7.28 GB vs. 81.5 s / 19.0 GB in
    r3); zero diff on protected paths and unchanged digests (`8fbf3b31…`,
    `81a56265…`).
  - Measured r3 → r4 gains: new Lean lines **4,904 → 2,669 (−45.6%)**
    (0 `memmove` lines vs. 1,985; 0 `proof/Riscfree/` lines vs. 547;
    coverage 326 → 259), active time **~2 h 07 m → 46.1 min (−63.7%)**,
    API requests **256 → 142 (−44.5%)**, output tokens **401.8 k → 185.6 k
    (−53.8%)**, cache-read tokens **47.5 M → 25.3 M (−46.9%)**, Lean build
    commands **118 → 41 (−65.3%)**, Lean error tool results **59 → 20
    (−66.1%)**.
  - **Proof-library development is now frozen for Article 1.**
- [ ] Accept and publish `v0.1.11` (`main` tip; release-only difference from
  the r4 alpha `e66b844`: `starter-experiments/*/experiment.json`
  `"starter_version"` and `bounded-vec/solved/docs/{vscode,experiments}.md`
  bumped from `0.1.10` to `0.1.11`; proof library and default starter
  contents unchanged): run laptop `all --full` in parallel with hosted
  `Verification` (normal, `full=true`, `fresh_starter=true`), verify two
  identical standalone exports on `candidate-0.1.11-<sha>`, run standalone
  `Verify` and `Container image` (`amd64` + `arm64`, no-publish), transfer
  accepted laptop image to desktop, and with owner authorization push
  `v0.1.11`, verify GHCR index + SLSA attestation, and update
  `origin/starter-export:docs/starter-maintenance.md`.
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
  Worktree `../worktrees/riscfree-stale-artifacts` (branch
  `stale-artifacts` at `98191b4`).
  - **Implemented (local commits `b0f7196..fefbf7f`, awaiting owner review):**
    AG 4 completed the audit, shared `verify.just` `--rehash` build gates
    (`proof-targets`, `axiom-audit: build-proofs`, `axiom-paths-for`,
    `slowest-replays` membership check), fixture/export/benchmark `--rehash`
    fixes, and 8-case `experiments/riscfree-stale-artifacts/regression.sh`.
    Report: `~/deldir/riscfree-stale-artifacts/stale-artifacts-report.md`.
    All validations passed on cores 8–15 (`just prove` 209.54 s, `kernel-check 4`
    420.64 s, `full-acceptance-decode` 96.28 s, fresh starter `just verify`
    160.16 s, `regression.sh` 159.12 s). Local only; hold integration/push
    until owner review and CChat completion.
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
  Status (local commits only):
  - The owner chose the three-layer design, starting with an aligned
    `memmove` certificate. Maintainer review:
    `~/deldir/riscfree-compiler-helpers/maintainer-review-9343118.md`.
  - Step 1 (models), step 2 (boundary counterexample), and step 3 are
    done (`65f77d4`, `60c3a1a`, `5ec7620`, `080a289`). Step 3 is the
    version-1 certificate, with six witnesses and input coverage.
  - Coverage is limited to ranges at or above `0x10000`. Some aligned
    inputs leave no free frame, so they have no admissible state at all.
    Both points are to be documented as limitations.
  - Step 4 (`7926b86..c57b891`) and Step 5 Part 1 (`29fb6a3`) are done and
    reviewed (`~/deldir/riscfree-compiler-helpers/maintainer-review-29fb6a3.md`).
    Step 4 adds approval-closure exclusion (`StatementDigest`, 3 end-to-end
    rejections), the standalone `Helpers.Resolve` checker (6 negative tests,
    not yet wired into `RoutineChecks`), and local unexported starter wiring.
    Step 5 Part 1 proves `CallResult` for a 7-instruction synthetic caller
    `move_words` over three linked images (1,080 lines total: 517
    routine-specific, 358 generic caller glue, 205 `Helpers.Memmove.call`
    adaptation; 0 lines of `memmove` proof; 28.06 s elab / 14.75 s replay,
    caller-only 20.03 s / 10.07 s).
  - Step 5 Part 1b (`c39ce70`, `Helpers.Memmove.Compose`, 291 lines, one-time
    11.03 s elab / 5.44 s replay) is done and measured against `29fb6a3`:
    certificate adaptation in `MoveWords/Call.lean` dropped from 205 to 72
    lines (-133, -64.9%; `callAtSite` itself is 20 lines, `InProgram`/policy/
    `CallSite` setup 52 lines), caller total (`Code` + `Call`) dropped from
    777 to 633 lines (-144, -18.5%), and 48 lines of `subprogramCallEntry`
    are no longer needed; per-caller elab/replay stayed flat (22.34 s /
    10.35 s). All checks passed (72 axioms, 3 closure-exclusion rejections,
    6 helper-resolver rejections).
  - Stage 1 Layer B (`c51fcdf`, strictly additive +301 lines across
    `proof/Riscfree/RV32/{Snapshot,Fetch,LinkedTrace,ABI,WordCalls}.lean`,
    report `~/deldir/riscfree-compiler-helpers/layer-b-report.md`) is done
    and accepted locally: `WordContext.retTracked`, `WordContext.afterCall`,
    `syncWithRa`, and all 8 active generic caller lemmas promoted with zero
    client regressions and unchanged `popcount128` digest (72 axioms, all 8
    replayed modules passed). Recurring `HelperExperiments/` burden dropped
    from **1,080 → 532 lines (-50.7%)** (`Code` 44 + `Call` 488, `CallerGlue`
    deleted; elab 18.94 s, replay 9.22 s) against a +592-line one-time
    library cost (+301 `RV32/` + 291 `Compose`).
  - Stage 2 / Step 5 Part 2 (`4cd7094`, `9b4bf61`, report
    `~/deldir/riscfree-compiler-helpers/step5-part2-report.md`) is done and
    accepted locally: imported AG 3's C2–C4 (`e5b44fb`, preserving `bgeu`/`bltu`
    from `9546ef0`) cleanly with zero architectural or semantic conflicts and
    proved full `VerifiedCall` + `CoversDomain` (`MoveWords/Verified.lean`,
    360 lines: 75 header/spec, 147 `CorrectCall`, 110 `CoversDomain` via
    C2–C4, 28 `VerifiedCall`/witness; 9.83 s elab / 5.77 s replay). Total
    measured recurring end-to-end burden for the 3-image `move_words` caller:
    **892 lines** (`Code` 44 + `Call` 488 + `Verified` 360), **29.82 s** clean
    elab, **15.36 s** independent kernel replay (0 lines of `memmove` proof
    vs. ~2,300 in CChat r2), against one-time library additions of +436 lines
    Layer A (`RV32/Concrete*.lean`) + 301 lines Layer B (`RV32/`) + 291 lines
    `Helpers.Memmove.Compose`. All checks passed (8,283-job build, 72 axioms,
    7 independent kernel replays, `popcount128` digest unchanged, 3
    closure-exclusion rejections, 6 helper-resolver rejections). AG 2 idle at
    `9b4bf61`; Step 6 (`RoutineChecks` wiring), additional compiler helpers,
    and pushing remain held for owner review and CChat completion.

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
  Findings reported in local commit `8683424`. The owner approved the
  direction of C1–C4, subject to the maintainer's technical review
  (`~/deldir/riscfree-full-domain-coverage/maintainer-review-8683424.md`).
  - [x] Chat 3 / AG 3: prototyped C2 (`Initial.readRegister` +
    `initial_register`), C3 (`Initial.validOfSegments` covering text,
    non-word constant pools, caller data, stack), and C4 (`ImageLayout`,
    `image_layout`, `RegionLayout`, `Initial.Layout.ofParts` compatibility)
    in local commit `fabe2b1` (+562 / -3 lines; report
    `~/deldir/riscfree-full-domain-coverage/c2-c4-report.md`; maintainer
    review `~/deldir/riscfree-full-domain-coverage/maintainer-review-fabe2b1.md`).
    Measured on the outside-repo BoundedVec coverage re-derivation (cores
    24–31): combined coverage dropped from **380 → 231 lines (-39.2%)** —
    `BoundedVecNew.Coverage` 93 → 85 lines (-8.6%, elab 9.8 → 9.6 s, replay
    5.41 → 4.88 s) and `BoundedVecInsert.Coverage` 287 → 146 lines (-49.1%,
    elab 13.1 → 11.3 s, replay 5.42 → 4.91 s; byte-map consistency 134 → 26
    lines, layout 74 → 55, register helpers 14 → 0). All compatibility checks
    (`InstructionTests`, starter `Popcount128`, `popcount-four-222`), axiom
  - [x] Stage 1 polish & reader guide draft (`e5b44fb`, report
    `~/deldir/riscfree-full-domain-coverage/c2-c4-polish-report.md`): added
    general `ImageSegmentsValid` + `image_segments_valid` (+13 net lines in
    `Concrete.lean`; total one-time shared library cost +436 lines, 25.8 s
    elab / 9.79 s replay) and unexported `experiments/riscfree-full-domain-coverage/reader-guide-draft.md`
    (165 lines). Combined outside-repo BoundedVec coverage dropped further
    from **380 → 231 → 223 lines (-41.3%)** (`BoundedVecNew` 93 → 81,
    `BoundedVecInsert` 287 → 142; elab 22.9 → 19.3 s, replay 10.83 → 9.49 s),
    with all compatibility, axiom (72), and kernel replay checks passing.
    AG 3 paused locally; handed off to AG 2 for Stage 2 (`Step 5 Part 2`).
    Local only, no push during the trial.
  - [ ] After the third trial ends, adopt P0/C1 as the starter's
    `popcount128` coverage example (186 lines, 12.6 s elaboration and 7.6 s
    replay, down from 239 lines and 130 s / 80 s), and add the "one tactic
    proof per independent fact" pitfall to the guide.
  - Deferred until the owner reviews the C2–C4 results: C5, C6, and
    S1–S5. The Article 1 goal is a practical system with documented
    limitations, not comprehensive infrastructure. Recurring obstacles
    that ordinary Rust programmers cannot readily avoid come first,
    especially compiler-generated helpers, so Chat 2's work takes priority.
    S1–S4 overlap with the helper work and will be reconsidered with it.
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

- [ ] Shared trap-aware contract (owner chose option A): after acceptance
  of the candidate (now `080cb6a`), propose for review a minimal shared trap-aware contract and
  checker design (promoting the fixture-local `OutcomeBehavior`,
  `VerifiedOutcomeCall`, outcome-aware `StatementDigest` and
  `RoutineChecks`, and `run_panic_cases.py` as needed), with a tiny Rust
  example that panics on some inputs and returns normally on others. Keep
  invoking panic (the routine's specified outcome) distinct from the linked
  executable's implementation of panic handling. Implement only after
  review; the example's statement needs owner approval.
- [ ] Retire `starter-experiments/bounded-vec` (u32 and Pair) once the new
  u32-only BoundedVec experiment is verified and ready to replace it. Do
  not keep the fixture solely for trap coverage: its removal waits only for
  the new example's maintained solved variant (the `memmove` and nested
  call coverage), not for the shared trap-aware contract.
  Started: the permanent archive is done and the coverage plan is in
  [bounded-vec-fixture-retirement.md](bounded-vec-fixture-retirement.md).
  - Archive first under `/mnt/d/` and in Git (tag the last revision that
    verifies it, approved by the owner; deferred after `4b88712`'s hosted
    run `47727563786` failed before the fixed-constants rebase in `080cb6a`),
    with specifications, proofs, approvals, snapshots, and reproduction
    instructions.
  - Preserve its unique coverage as small separate regressions where the
    new experiment lacks it: trap-aware `OutcomeBehavior` statements and
    QEMU expected-trap tests; a linked compiler-builtin callee (`memmove`)
    with `CallerContext` nested calls; an indirect (pointer-returned)
    result ABI; 42 checker self-test rejections; and a large proof that
    exercises shared infrastructure at scale. By the owner's decision, no
    regression is kept merely for Pair or two element types.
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

- [ ] Create a single release-version bump command that updates `starter/VERSION`,
  image references, experiment manifests (`starter-experiments/*/experiment.json`),
  and other release-dependent version pins consistently, with a regression check
  for missed pins (deferred until after Article 1).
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
