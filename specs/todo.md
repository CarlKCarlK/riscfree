# riscfree project checklist

Updated December 3, 2026.

[main:specs/todo.md](https://github.com/CarlKCarlK/riscfree/blob/main/specs/todo.md)
is the canonical project-wide checklist. Fetch `main` and read
`git show origin/main:specs/todo.md` from development branches. Treat branch
copies as historical. Record significant results, limitations, and decisions
here; keep detailed logs in the relevant technical documents and handoff files.
The [starter maintenance record](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md)
tracks source and export provenance and public releases.

## Immediate priorities

Our current research goal is to improve independent AI agents' ability to
prove compiled Rust correct or produce mechanically checked counterexamples.
Time to the first local reader experiment matters more than time to public
publication. Do not weaken the approved specification or trust model to
accelerate an experiment or a release.

- [ ] Finish public publication of 0.1.5. **1. riscfree-starter 0.1.5 release monitoring**
  (Claude) owns this work. Local acceptance and desktop transfer are complete.
  Hosted verification and multi-architecture image builds are in progress.
- [ ] Prepare 0.1.6 from the completed concrete witness construction branch
  (`1e92829`, based on `e6c94b6`). Produce a desktop alpha promptly, reusing
  valid Lean artifacts where possible. Establish an exact, reproducible
  experimental baseline. Run production local and hosted CI concurrently;
  do not wait for public 0.1.5 publication. Keep the two versions distinct.
- [ ] Run independent reader experiments on the locally accepted 0.1.5
  image, beginning with four-222 and then the original recursive popcount.
  Repeat on 0.1.6. Compare results with the 0.1.4 experiments below.
- [x] Consolidate durable project workflow instructions in a repository
  document referenced by `AGENTS.md`. Cover worktrees, handoffs, laptop
  access and build lock, thermal safeguards, local alphas, CI, publication,
  and experimental baseline setup. Avoid requiring new chats to reconstruct
  operational knowledge from old conversations.
  See the [starter workflow](../docs/starter-workflow.md) and
  [local starter CI runbook](../docs/starter-local-ci.md).
- [ ] Review the reader results before choosing further proof infrastructure
  work. Prioritize observed blockers over speculative improvements.

## Release and development workflow

Distinguish three milestones: local alpha (suitable for independent reader
experiments), locally accepted production candidate, and public release.
Report local and public status separately.

- [ ] Establish a fast, reproducible desktop alpha procedure. Investigate
  incremental patching of the previous image and reuse of compatible Lake
  artifacts. Require source and artifact correspondence and a passing
  baseline `just verify`; record any production acceptance checks not yet
  run. Do not present an alpha as a fully accepted public release.
- [ ] Document and consistently apply parallel local and GitHub CI once the
  production candidate is committed. Keep optional performance benchmarks
  off the critical path. Prepare the next version while public release
  checks run, subject to the shared laptop resource lock.
- [ ] Automate reliable laptop-to-desktop image transfer: check exit status
  at each stage, use the actual `wslc` interface, verify image identity,
  record timings, and clean up temporary archives only after confirmation.
  Consider direct streaming or incremental layer transfer if useful.
  The 0.1.5 transfer measured about 45 MB/s despite a 2.5 Gbit/s link;
  the desktop `/mnt/c` write was reported as the bottleneck. Prioritize
  eliminating unnecessary proof rebuilds over transfer optimization.
- [ ] Keep the canonical checklist and release records current. Record exact
  source/export revisions, image identifiers, approval digests, acceptance
  results, and unresolved issues. Do not mark a release published until its
  public artifacts and provenance are checked. Obtain release authorization
  according to the owner's instructions for that release.

## Independent reader experiments

Use fresh agent conversations and isolated checkouts or reader volumes for
independent comparisons. Start from a verified baseline; record the exact
revision, image, compiler, agent/model, and prompt. Preserve Rust code and
approved specifications during proof attempts. Record interventions and
separate initial attempts from subsequent self-review or repair attempts.

Use the same initial prompt for comparable trials:

> Compile the current `src/lib.rs` and construct a Lean proof that the
> resulting machine code satisfies the approved specification, or a Lean
> proof of a counterexample. Do not change the Rust code or the specification.

- [ ] Repeat the four-222 wrong-return and original recursive stack-overflow
  examples independently on 0.1.5 and 0.1.6. Keep the inputs and original
  prompt fixed. Do not give the reader agents the known witnesses or earlier
  solutions.
- [ ] Measure elapsed time, handwritten Lean code, interventions, proof
  checking time, and final verdict. Separate bug discovery, a kernel-checked
  proof about a modeled execution, a proof of impossibility of a valid
  certificate, and a mechanically accepted certificate for the exact linked
  executable. A failed `just verify` alone is not proof of incorrectness.
- [ ] Test unfamiliar correct implementations, including Kernighan's
  population-count algorithm, against the same specification. Measure
  whether the agents can prove correctness without weakening the contract.
- [ ] Develop a systematic suite of correct and deliberately incorrect
  implementations, including wrong returns, stack violations, and unauthorized
  memory accesses. Reserve held-out examples to detect overfitting the
  infrastructure to known fixtures.
- [ ] Capture reproducible experiment records for the article, including
  unsuccessful and incomplete attempts, not just successful proofs.

### Completed reader trials on 0.1.4 (December 3, 2026)

- [x] Four-222: CChat independently identified the wrong return for
  `[222; 4]` (0 instead of 24). It constructed a kernel-checked concrete
  130-step execution and a refutation at zero stack bytes. The initial
  attempt took roughly 44–46 minutes. It did not establish an all-budget
  refutation or demonstrate integrated mechanical correspondence with the
  actual ELF. The registry was emptied, so verification failure did not
  constitute a checked incorrectness verdict. A self-review was attempted;
  its final result is not recorded here. Classify the initial result as
  partial success.
- [x] Original recursive popcount: CChat produced a kernel-checked
  57-step concrete prefix for `[2, 0, 0, 0]`, reaching 96 bytes of stack use
  against the approved 64-byte budget. Its proof ruled out certificates
  for stack budgets up to 64 bytes. Native and QEMU tests passed; independent
  kernel replay passed for 48 modules. It did not register a counterexample,
  demonstrate integrated ELF correspondence, or explicitly cover budgets
  above 64 bytes via the contract's budget restriction. Classify the result
  as partial success. Exact elapsed time is not recorded. The experiment
  source was archived in the 0.1.4 container under
  `~/riscfree-saved/popcount128-recursive-0.1.4-2026-12-03`.

## Starter release status and completed development

### After 0.1.7: reusable address and layout proofs

- [x] Run the proof automation pilot on Lean 4.28.0-rc1 with nine extracted
  correctness and counterexample obligations. Targeted `simp only` followed
  by `omega` closed four. The same preprocessing followed by `lia` or
  `grind` closed three each. Hinted `grind` closed five, and 231 timed
  declarations passed independent kernel replay. The explicit
  `grind only` header-offset proof survived removal of its default
  `BitVec.toNat_add` registration. The wrapped frame reproduced the
  kernel recursion failure. The benchmark, inputs, and rerun instructions
  are in `experiments/lean-automation/` on `post-017-proof-layout`.
- [ ] After 0.1.7, integrate the separate `post-017-proof-layout` candidate.
  It shares no-wrap frame and array bounds, composes layout facts directly
  in RawVec and the counterexample contracts, and adds checked examples to
  the starter proof guide. Keep the cache recovery release scope intact.
  Re-export from the eventual integration revision and run the standard
  starter gates with the existing approved statement and trust checks.
  Try the guide and lemmas in fresh reader experiments before claiming any
  reduction in proof-construction effort.

### 0.1.7: reader cache recovery

- [x] Implement a candidate fix for the clone-after-start workflow reported
  by a 0.1.5 reader. When a reader clones inside an already running
  container, startup misses the checkout and `just verify` can launch an
  hour-long Lean infrastructure build. Candidate `fe2e418` seeds
  compatible image artifacts before Lake while preserving existing reader caches.
  On the desktop, a late clone of test export `6314f61` in the accepted
  0.1.5 image seeded automatically and passed `just verify` in 111.650 s.
  The interruption, concurrent copy, and incompatible-pin checks passed.
  Logs and local checkout locations: `~/deldir/riscfree-starter-0.1.7/`.
- [ ] Integrate the fix in the 0.1.7 production candidate and run its
  fresh-volume acceptance. Keep the pinned 0.1.6 acceptance independent.

### 0.1.6: desktop alpha ready, production acceptance running

- [x] Generalize concrete witness construction and automate initial machine
  state and admissibility checks (`1e92829`, branch
  `concrete-witness-construction`). Construct code and constant bytes from
  the executable image and accept explicit sparse byte initializers, with
  bounds and overlap checks. Preserve contract-based memory permissions.
  Make concrete execution image-aware across the routine and its helpers.
  Keep the previous tactic syntax compatible.
- [x] Add a worked starter counterexample and reduce witness setup and
  admissibility code across three ELF-backed fixtures from 110 to 10
  nonblank lines. Local `just verify`, all three linked fixtures, independent
  kernel replay of 14 modules, and negative tests passed. Preserve the
  approved specification and trust model. Measured proof times were affected
  by competing jobs; no controlled speedup claim is justified.
- [x] Integrate and reproducibly export 0.1.6. Source
  `4a5f047e658505efdfa104bc612afd142094212a`, standalone export
  `41ef8207e7d09e7efc79d17b017197901f3d070e`. The desktop alpha
  `riscfree-starter-local:alpha-016-4a5f047` seeds fresh reader volumes
  from the accepted 0.1.5 image `9ba58d2803d5`. Lake rehashed the inputs
  and rebuilt four affected modules. A clean `just verify` passed in
  89.825 s after the cache copy, and the focused layout fixtures passed.
  Startup helper and logs: `~/deldir/riscfree-starter-0.1.6/`.
- [ ] Complete laptop fresh-volume acceptance and hosted CI for the
  exact candidate. Record production image identity and desktop transfer.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47210609351) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47210613129) ·
  [Fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47210617890) ·
  [Standalone CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47210615329) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47210623959)
- [ ] Measure independent reader results before claiming improved agent
  reliability or speed.

### 0.1.5: locally accepted, public release pending

Source candidate `e6c94b62a881cabacc039644c5a1a4e078af6e86`, standalone
export `9f7e82d01b4a9bff54568f419472e287cec30d73`.

- [x] Implement and integrate first-class machine-code incorrectness
  certificates (`f4d8ab5`). Accept a proof of `IncorrectCall` for the exact
  approved specification and linked executable, refuting `VerifiedCall`
  for every stack size. Check decoding, approval, linked instructions and
  constants, and axioms before accepting a verdict. `just check-counterexamples`
  succeeds only after the shared checks pass and at least one incorrectness
  certificate is registered; `just prove` and `just verify` distinguish
  proven incorrectness from missing or invalid proofs.
- [x] Automate three linked counterexample fixtures in CI (`db540f9`) and
  integrate local CI tooling (`45e3dfc`). Test wrong returns and stack
  violations, reject corrupt instruction/constant bytes, incomplete
  zero-stack-only refutations, and unregistered exported helpers. Include
  reusable lemmas for unauthorized loads and stores.
- [x] Separate the starter release version into `VERSION`, keeping version
  changes out of shared Lean infrastructure cache inputs. Production
  version-only builds on the same laptop took 4,429.43 s before and
  1,037.09 s after (76.6% reduction, 4.27x speedup). Real proof, pin, and
  configuration changes still invalidate the appropriate cache inputs.
  Both split-layout benchmark images passed fresh-volume acceptance.
- [x] Improve VS Code folder-opening documentation and instruct agents to
  run `just verify` first when an approved specification and proof exist.
  The fresh-profile VS Code attachment trial did not finish; do not claim
  end-to-end UI validation from that trial.
- [x] Pass combined native verification, independent replay of changed
  trusted modules and fixture witnesses, and fixture acceptance. Preserve
  approved digest
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a`.
- [x] Build and accept the exact candidate on the laptop on December 3.
  Image build: 3,853.49 s; fresh-volume acceptance: 1,068.93 s; fresh clone
  verification: 166 s; warm verification: 54 s. All acceptance checks
  passed. ACPI CPUZ peak 65.05°C, average 47.7°C. Transfer to the desktop
  completed at 13:23:53 PST with matching image ID `9ba58d2803d5`.
  Local image: `riscfree-starter-local:candidate-015-e6c94b6`.
  Logs: `~/deldir/riscfree-starter-lean-cache-version/` and
  `~/deldir/riscfree-starter-0.1.5-release/`.
- [ ] Complete hosted source, fresh-clone, full kernel replay, and starter
  checks; publish the tagged multi-architecture image; verify tag, image
  index, provenance and attestation; record publication.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47200092519) ·
  [Starter CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47200267602) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47200263292)

### 0.1.4 and earlier: published

- [x] Use a `u8` accumulator in the default Rust `popcount128` (`06741ce`).
  The then-approved digest `f08c29f3…8e52` stayed unchanged across three
  fixtures. The published 0.1.4 uses the later fixed-address contract.
- [x] Ship human-only `just mark-baseline` and `just reset-experiment`
  (`cb171f1`). Restore the verified baseline with optional archives while
  preserving build caches, external home volumes, and editor/agent settings.
  Both archive and discard modes passed `just verify` without new approval.
  [Baseline setup](https://github.com/CarlKCarlK/riscfree-starter/blob/v0.1.4/README.md#start-each-experiment-from-the-same-baseline)
- [x] Ship pinned offline rustfmt and Clippy (`cb171f1`).
- [x] Close the CANARY stack loophole. The reviewed 64-byte budget and per-step
  stack-pointer bounds (`473ca46`, `b2ca4bf`) led to the fixed-address
  contract (`867e9fe`, `2871ac0`). The owner approved digest
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a`
  in `0240a39`. Shipped in 0.1.3, unchanged in 0.1.4 and 0.1.5 candidate.
  Bind proofs to the checked executable and constant data, expose the shared
  call contract, and list digested definitions with `just statement`.
  [Review and release history](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md#013-handoff)
- [x] Ship initial verification optimizations and stage timings in 0.1.2
  (`9db8a6a`, `ec26549`, `3246438`): avoid duplicate Mathlib completeness
  hashing, retain logs, reuse imports, and recommend VS Code extensions.
- [x] Make starter parallel replay timing lines reliable (`190d590`) with
  separate timing files and preserved failure status. Main's older recipe
  still interleaves lines.
- [x] Ship kernel-checked concrete Sail execution automation in 0.1.4:
  `Concrete`, `ConcreteContract`, and `concrete_run`. Development fixtures
  include four-222, recursive helper, and original recursive refutations.
  Linked-call regression accepts recursion to the routine entry and rejects
  calls into its middle or undeclared functions. Share approval-mutation
  checks and exclude internal test modules from the public starter.
- [x] Publish verified 0.1.4 from `ac8d258`, public export `b9808ec6`.
  Source routine/full verification, independent kernel replay, fresh-clone
  acceptance, public Lean/QEMU checks and amd64/arm64 image acceptance passed.
  Verified public image index digest:
  `sha256:3ebd5d363bbcbbb4b96c1c30477dfda72b83eb7bcb911dc285323232c9f2fb9d`.
  [Integration history](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md#014-handoff) ·
  [Routine CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47038687987) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47038686021) ·
  [Fresh clone](https://github.com/CarlKCarlK/riscfree/actions/runs/47038689690) ·
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529837) ·
  [Tag images](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529875)

### Local CI infrastructure

- [x] Implement desktop-to-laptop CI over SSH (`f7fb611`, integrated via
  `45e3dfc` in the 0.1.5 candidate). Run hosted verification steps locally,
  build/test AMD64 images with WSL Containers or Docker, reuse compatible
  caches, create isolated reader volumes, record timings, and guard heavy
  jobs with a shared lock and thermal monitoring.
  [Implementation and runbook](https://github.com/CarlKCarlK/riscfree/blob/f7fb611/docs/starter-local-ci.md)
- [x] Record laptop baseline results. With AC boost disabled and 32 logical
  CPUs, `55d1abe` passed at peak 74.05°C after interrupted earlier trials.
  Resumed host proof stage: 2,273 s; single-core decoder: 1,435 s;
  fresh/warm reader verification: 78/42 s. Candidate `80cfd06` passed
  host and AMD64 acceptance, image build 3,634.47 s, identical repeat 2.38 s
  with same image ID; fresh/warm verification 85/42 s. Peak 75.05°C, no
  recorded Linux swap or memory stalls. The candidate changed both version
  and proof inputs, not version alone. Logs in
  `~/deldir/riscfree-starter-local-ci/`.

## Article blockers

The deliverable is a technical Medium article. Use the verified baseline
and independent reader results to scope its claims.

- [ ] Measure machine-code size and instruction counts for the routines the
  article discusses. Use matching linked builds; distinguish exact path
  counts from measurements.
- [ ] Report stack usage at the level supported by evidence. The starter
  `popcount128` has an approved 64-byte budget. The 112-byte range-insertion
  figure comes from inspecting emitted prologues and the uncompressed call
  graph, not a compositional Lean bound. Leave that claim out unless proved.
- [ ] Summarize proof reuse and development costs, including AI successes,
  failures, and human interventions.
- [ ] Document trusted assumptions and limits, including the collection
  state after `FULL`, single-call correctness, and ESP32-C3 shim boundary.
- [ ] Provide reproducible build and verification commands matching the
  published starter and any riscfree revision cited in the article.

## Completed on main

- [x] Merge the verified range-insertion baseline on November 27, 2026.
  Close review findings H1 (only the length word is writable in the header,
  preserving data pointer and capacity), the documented dependency revision,
  and M1 (the original scratch-capacity premise was sufficient). The
  `production-api` merge fast-forwarded its dependency to the already
  pinned `09f0d01`. The approved `range-insert` merge passed `just prove`,
  the axiom audit, and independent kernel replay of 102 modules.
- [x] Prove insertion into `RawVec<Pair>` using the generic insertion layer.
  Cover all five paths with nonvacuity, check linked ESP32-C3 bytes in
  `just prove`, and pass the board demo on November 26, 2026. The Rust
  routine uses an 8-byte element, scaling by `<< 3` and using an extra
  load/store pair per element moved. The proof reuse, new proof code,
  elaboration costs, and manual work are recorded in
  [RawVec pair cost](../docs/rawvec-pair-cost.md).
- [x] Prove `RawVec` removal for `u32` and `Pair` with a shared proof and
  nonvacuity for each path. Both status-returning routines passed on the
  board and are called directly by the shared cases in the QEMU harness
  (merge `79f7c96`). See [RawVec removal cost](../docs/rawvec-remove-cost.md).
- [x] Prove sorted-map lookup (both bounds), insertion, and removal against
  Sail for the bounded sorted vector with strictly increasing keys. All
  operations have concrete nonvacuity witnesses. The mathematical
  repository's `OrderedMap` serves as a test oracle. See
  [sorted-map proof and cost notes](../docs/sorted-map.md).
- [x] Connect the original trapping range-insertion implementation to the
  mathematical model on November 27, 2026. `InsertionPremises.run` covers
  the empty, contained, extension, and fresh paths with witnesses, exact
  instruction counts, ABI return and frame guarantees, and correspondence
  to `internalAddProduction` (union and cached cardinality).
  See [range insertion](../docs/range-insert.md).
- [x] Return `FULL` on bounded map or scratch exhaustion and prove failure
  semantics (merge `1fa2862`). `RangeInsert.Bounded.Unified.Premises.run`
  covers all capacities, including zero, and proves `OK` exactly when
  `Call.capacityOutcome` is `success`. Readable and writable premises
  justify the loads and stores in both outcomes. The proof covers return,
  saved registers, stack restoration, and preservation outside writable
  regions. Witnesses cover every path and outcome. After `FULL`, the
  preserved data pointer and capacity and the bounded length make discarding
  the set safe. The caller must discard it because its contents, canonical
  representation, and cached cardinality may be invalid. Preserve this
  failure contract without rollback,
  transactional semantics, or preliminary capacity checks.
- [x] Test bounded insertion in the QEMU harness with the shared
  cases, including exact-fit and zero capacities
  (`just test-range-insert-exhaustion`). Reject an incorrect callee using
  genuine ELF bytes in `reject-range-insert-callee`, alongside the
  byte-corruption checks.
- [x] Verify the ESP32-C3 hardware baseline (November 27, 2026), the bounded
  OOM firmware `06837d2` (November 28, including `FULL`), and the shared
  RangeSetBlaze build `0e655a0` (November 28). All three reported
  `Range insertion PASS`. The two November 28 runs also passed every
  collection test.
- [x] Compile RangeSetBlaze's shared fallible insertion algorithm from
  `6a9dbe70` in riscfree (merge `209b3d9`). RangeSetBlaze integrated the
  production adapters at `452a3e53`, keeping its public API, behavior,
  and MSRV. All 10 RangeSetBlaze CI jobs passed, including Rust 1.89. An
  initial medium mixed `i64` timing was 13.3% slower. Paired fixed-core
  reruns measured −1.5% and +2.6%. Optimized x86-64 assembly for the
  extracted `u32` production adapter with `Infallible` matched the
  trapping version after generic symbol renaming on Rust 1.89 and 1.100.0.
  [Production CI](https://github.com/CarlKCarlK/range-set-blaze/actions/runs/46189606913)
- [x] Prove that canonical range-set cardinality equals `s.toSet.ncard`.
  `RangeSetBlaze.cardinality_eq_ncard` composes with the union and
  cached-length guarantees. Lean 4.33.1 and 4.28.0-rc1 passed the build,
  regression checks, and replay of the new module. The compatibility
  matrix uses the same locked Mathlib and transitive pins as riscfree.
  Both jobs passed on the feature branch and after fast-forward to
  `fe8832a`.
  [Proof](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/blob/fe8832a/RangeSetBlaze/Cardinality.lean) ·
  [Feature CI](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/actions/runs/46100115283) ·
  [Merged CI](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/actions/runs/46101248745)
- [x] Pin riscfree to `fe8832a` in the Lake configuration and lockfile
  (`967f45f`). The November 28 merged-main checks passed `just prove`
  (including 16 axiom-path checks, the axiom audit, linked bytes, and
  negative tests), kernel replay of 138 modules, and host and QEMU
  range-insertion tests.
- [x] Pin the Rust compiler to 1.100.0. The verified binaries and the
  November 27 `just prove` used this compiler.
- [x] Establish reproducible hosted verification for Rust host and QEMU
  tests, `just prove`, and independent kernel replay. Load locked Lake
  sources before proof-source scanning and elaboration. At `933d978`
  the November 28 proof jobs passed cold (67 min 21 s), warm (4 min 51 s),
  and manual full (68 min 11 s). A November 29 laptop checkout of merged
  `209b3d9` also passed `just prove` (3,143.51 s) and independent kernel
  replay (329.75 s). At 8,074 of 8,187 Lake jobs, the two bounded
  insertion-table proofs were the remaining bottleneck, each using about
  one core. The logs are in `~/deldir/riscfree-article/`.
  [Hosted measurements](../README.md#measured-build-resources)
- [x] Reduce proof and audit times. On November 27, `just axiom-paths`
  fell from 267 s to 25 s, a rebuild after a change to
  `Riscfree.RV32.Decode` from 449 s to 286 s, and `just kernel-check`
  from 236 s to 213 s with 16 jobs. Earlier on the 32-thread machine,
  warm `just prove` took about 78 s before removal proofs (18 s audit,
  47 s axiom paths, 8 s linked bytes) and 110 s afterward.
  See [build performance](../docs/build-performance.md).

## Deferred beyond the article

Revisit these items only if an observed reader blocker changes their priority
or the owner approves the work. Do not put optional optimizations on the
critical path for current experiments.

### Starter and CI

- [ ] Investigate seeding GitHub Actions with locally compiled Lean artifacts.
  Test portability between WSL and hosted Linux, including Lake dependency
  traces. Consider versioned release assets as a fallback. Preserve cache
  invalidation, source correspondence, and manual full verification from a
  clean checkout.
- [ ] Profile remaining `just verify` latency on unchanged, Rust-only,
  proof-only, and specification edits before proposing further speedups.
  Compare statement digest, linked bytes, self-tests, both axiom audits,
  Lean startup/imports/script elaboration, and `lake build --rehash`.
  The earlier unchanged-run floor was about 18–20 s, with about 11 s for
  the declaration axiom audit. A few seconds is a goal. The owner chose
  fresh results on each run. Consider one compiled checker that imports
  the environment once for digest, nonvacuity, and both axiom audits,
  and hashing without a Python pipe.
- [ ] Port the per-replay timing output fix to `main`'s `just kernel-check`.
  Interleaved GNU `time` lines can undercount replays in logs. `xargs`
  still propagates replay failures.
- [ ] Address custom-tactic I/O in the proof source audit. It rejects
  `#eval`, `run_cmd`, and `initialize`. `elab` and `macro` definitions
  can still permit elaboration-time I/O. The shipped `concrete_run` tactic
  does no I/O.
- [ ] Revisit the starter root layout, moving files under `infrastructure/`
  where tool discovery permits. This is carried over from the
  [exported starter TODO](https://github.com/CarlKCarlK/riscfree-starter/blob/v0.1.4/specs/todo.md).
- [ ] Review the XIAO ESP32-C3 firmware separately from the article.
  [Open pull request](https://github.com/CarlKCarlK/riscfree/pull/1)

### RangeSetBlaze and machine-code proofs

- [ ] Prove correctness and invariant reestablishment over a sequence of
  successful insertions.
- [ ] Retire the trapping execution proofs (`Correct.lean`, `Theorem.lean`,
  extension and fresh runs, tables and witnesses) after moving shared
  definitions out of roughly 45 mixed modules.
- [ ] Prove the range-insertion firmware shim. The bounded OOM change kept
  the seven-instruction shim and updated its `jalr` immediate and the
  linked-byte check.
- [ ] Prove compositional maximum stack bounds per routine, across ordinary,
  sequential, and tail calls, including complete range insertion.
  Prove stack access stays within the allowed region and that return
  restores the stack pointer. Prefer static bounds and state the required
  space in the premises.
  The sorted-map removal routine uses 16 additional bytes independent of
  map size. See the article checklist for the inspected insertion figure.
- [ ] Specify ordered lookup, lazy traversal, insertion, removal, and
  exhaustion contracts for the collection traits. Prove the shared
  algorithm against those contracts and show the bounded sorted-map
  backend satisfies them. Investigate the production `BTreeMap` and
  `Vec` backend and generalization to other Rust algorithms. Keep the
  abstract and per-binary correctness claims distinct.
- [ ] Extend verification to range removal.
- [ ] Revisit whether to merge the mathematical repository's `python`
  branch when exploring reuse of its proofs.
- [ ] Modernize the original riscfree population-count proofs. Compile both
  Rust routines directly instead of using the hand-copied `src/popcount.S`
  and `src/popcount_swar.S`, derive fetch with `MachineMode` and
  `CodeImage` (including a machine-mode corollary via
  `Platform.ofCodeImage`), align names, and check nonvacuity on every path.
  Rust 1.100.0 at `opt-level = "s"` for `riscv32im` gave 28
  instructions and 112 bytes for the article function. Of those 28 words,
  21 differed from `PopcountSwar.instructions` due to register allocation.
  Compiling for `riscv32imc` reproduced the verified instructions before
  compression.
- [ ] Prove the converse of `Environment.ofMachine` by inverting Sail's
  `mem_read` so the machine-mode theorem covers all original cases.
- [ ] Cover a shim return to a halfword-aligned caller using a Zca-enabled
  Sail model and a verified compressed caller.
- [ ] Parameterize the shim proof by link offset. Adjacent linking
  currently limits changes to the `auipc`/`jalr` words and
  `routineOffset` when a shim or routine changes.
- [ ] Prove the pair insertion shim and both removal shims, ideally with a
  generic `Shim.lean` proof.
- [ ] Share the call record, `Header`, and slot arithmetic between
  `RawVec/Insert.lean` and `RawVec/Remove.lean` (roughly 60 lines),
  updating `Compatibility.lean` with any theorem statement changes.
- [ ] Consider a common snapshot for all 31 writable integer registers
  if Lean elaboration cost permits.

### Proof tooling and build time

- [ ] Consider generalizing the instruction-lemma generator at
  `~/deldir/riscfree-range-insert/generate_delete_extra_steps.py`.
  It produced 111 instruction proofs with one systematic correction.
  Keep generated statements reviewable and proofs kernel-checked.
- [ ] Consider generating frame contracts and proofs for standard
  compiler-generated prologues and epilogues.
- [ ] Split step lemmas for future routines into independent modules that
  Lake can elaborate in parallel. Leave existing proofs until heavily
  edited. Historical elaboration times include 75 s for
  `RawVec/PairInsert/Instructions.lean`.
- [ ] Split the original `RangeInsert.DeleteTable` (162 s) and
  `RangeInsert.InsertTable` (132 s) for parallel elaboration if they
  still matter after reviewing retirement of the trapping proofs.
- [ ] Remove `--reference` from `scripts/AxiomAudit.lean` after the
  module-by-module selection has agreed through more proof additions.
- [ ] Consider a separate fast proof-development `just check` if
  `just prove` becomes slow again.
- [ ] Speed up decoder normal-form elaboration or replay. An earlier
  clean project proof build took 1,116 s, including 949 s for
  `DecoderNormalForm`. Its replay at about 210 s set the floor for
  `just kernel-check` in that measurement.
