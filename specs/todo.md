<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# riscfree project checklist

[main:specs/todo.md](https://github.com/CarlKCarlK/riscfree/blob/main/specs/todo.md)
is the canonical project-wide checklist. Record status and significant results
here across sessions. From a development branch, read it with
`git show origin/main:specs/todo.md` after fetching `main`. Treat existing
branch copies as historical and send project-wide checklist updates to
`main`. The starter source and export provenance are tracked in the
[starter maintenance record](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md).

## Immediate priority

- [ ] Have CChat run independent reader experiments from the published
  riscfree-starter 0.1.4 baseline. Use a fresh conversation and an isolated
  checkout or reader volume for each experiment. Record what CChat can
  reproduce unaided, where it gets stuck, and what human intervention it
  needs, including when it tries to construct a counterexample with
  `Concrete` and `ConcreteContract`. Capture those results for the article
  and review them before approving further infrastructure work.

## Article blockers

The deliverable is a technical Medium article. Use the verified baseline
and the reader results to scope its claims.

- [ ] Measure machine-code size and instruction counts for the routines the
  article discusses. Use the matching linked builds and distinguish exact
  path counts from measurements.
- [ ] Report stack usage at the level supported by the evidence. The starter
  `popcount128` has an approved 64-byte budget. The 112-byte range-insertion
  figure comes from inspection of the emitted prologues and call graph for
  the uncompressed routines. A compositional Lean bound for the complete
  insertion remains deferred. Leave that claim out unless the proof exists.
- [ ] Summarize proof reuse and development costs, including AI successes,
  failures, and human interventions.
- [ ] Document trusted assumptions and verification limits, including the
  collection state after `FULL`, the scope of single-call correctness, and
  the ESP32-C3 calling shim boundary.
- [ ] Provide reproducible build and verification commands and check that they
  match the published starter and any riscfree revision cited in the article.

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

## Completed for the starter

- [x] Use a `u8` accumulator in the default Rust `popcount128`. Commit
  `06741ce` kept then-approved digest `f08c29f3…8e52` across all three
  fixtures. The published 0.1.4 Rust routine still uses `u8`; its approved
  statement is the later fixed-address contract below.
- [x] Ship human-only `just mark-baseline` and `just reset-experiment`
  (`cb171f1`). They restore the verified Git baseline with optional
  local archives and preserve build caches, external home volumes, and
  local editor and agent settings as documented. The reset script
  recommends a fresh conversation. The local end-to-end test passed
  `just verify` after both archive and discard modes with no new approval
  (log in `~/deldir/riscfree-starter/verify-speed/reset-e2e.log`).
  The tagged README documents baseline setup and release-tag fallback,
  including the commands the owner can use from a verified checkout.
  [Baseline setup](https://github.com/CarlKCarlK/riscfree-starter/blob/v0.1.4/README.md#start-each-experiment-from-the-same-baseline)
- [x] Ship pinned rustfmt and Clippy in the published image (`cb171f1`).
  Both tools passed the offline checks in image acceptance. This closes
  the local reset/rustfmt image and publication follow-up.
- [x] Close the CANARY stack loophole for the approved starter statement.
  The reviewed 64-byte budget and per-step stack-pointer bounds
  (`473ca46`, `b2ca4bf`) led to the fixed-address contract (`867e9fe`,
  `2871ac0`). The owner approved digest
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a`
  in `0240a39`. It shipped in 0.1.3 and stayed unchanged for 0.1.4.
  The fixed-address release also bound proofs to the checked executable
  and constant data, exposed the shared call contract, and made
  `just statement` list the digested definitions.
  [Review and release history](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md#013-handoff)
- [x] Ship initial verification optimizations and stage timings
  (`9db8a6a`, `ec26549`, `3246438`). Skip duplicate Mathlib
  completeness hashing, report elapsed times and retain logs, and reuse
  imports across routine checks. The performance changes shipped in
  0.1.2, along with VS Code extension recommendations. Further latency
  work remains deferred below.
- [x] Make the starter's parallel replay timing lines reliable
  (`190d590`). The shared starter recipe writes a separate timing
  file per replay, reports the count, and preserves failure status.
  The older main recipe still interleaves lines.
- [x] Ship kernel-checked concrete Sail execution automation in 0.1.4.
  `Concrete`, `ConcreteContract`, and `concrete_run` prove runs and
  prefixes from concrete snapshots using existing Sail step theorems,
  including the former 57-instruction recursive prefix. The development
  repository retains three `VerifiedCall` refutations (four-222,
  recursive, and original recursive). The linked-call regression accepts
  recursion to the routine's entry and rejects calls into its middle or
  to undeclared functions. The release also shares the approval-mutation
  check and excludes internal test modules from the starter.
  [Integration history](https://github.com/CarlKCarlK/riscfree/blob/starter-export/docs/starter-maintenance.md#014-handoff)
- [x] Publish verified starter 0.1.4 from `ac8d258`, tagged at public
  export `b9808ec6`. The source passed routine and full verification
  (including kernel replay) and fresh-clone acceptance. The public tag
  passed Lean and QEMU verification and amd64 and arm64 image acceptance.
  The published multi-architecture image index has verified provenance,
  with digest
  `sha256:3ebd5d363bbcbbb4b96c1c30477dfda72b83eb7bcb911dc285323232c9f2fb9d`.
  [Routine CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47038687987) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47038686021) ·
  [Fresh clone](https://github.com/CarlKCarlK/riscfree/actions/runs/47038689690) ·
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529837) ·
  [Tag images](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529875)

## Completed on the local CI branch

- [x] Chat 3 implemented desktop-to-laptop CI over SSH in
  `starter-local-ci` (`f7fb611`). It runs hosted verification steps
  locally, builds and tests an AMD64 image with WSL Containers or Docker,
  reuses compatible host build caches, and creates separate reader volumes.
  It records logs and per-stage timings, supports full replay and
  fresh-clone modes, and monitors laptop temperatures with automatic
  cutoff. This work is local to its development branch.
  [Implementation and runbook](https://github.com/CarlKCarlK/riscfree/blob/f7fb611/docs/starter-local-ci.md)
- [x] Record Chat 3's laptop results. Baseline `55d1abe` passed at 32
  logical CPUs with AC boost disabled, peaking at 74.05°C after earlier
  interrupted trials. The resumed host proof stage took 2,273 s and the
  single-core decoder proof took 1,435 s. Fresh and warm reader verification
  took 78 s and 42 s. The exact 0.1.4 integration candidate `80cfd06`
  passed host checks and AMD64 WSL Containers acceptance. Its image build
  reused toolchain layers and took 3,634.47 s. An identical repeat took
  2.38 s and produced the same image ID. Fresh and warm reader verification
  took 85 s and 42 s. The trial peaked at 75.05°C with no recorded Linux
  swap use or memory stalls. The candidate changed both the package version
  and shared proof inputs. These timings measure a combined change and a
  warm rebuild of identical inputs. Logs and timing tables are in
  `~/deldir/riscfree-starter-local-ci/`.

## Deferred beyond the article

Only revisit these items if an observed reader blocker changes the priority
or the owner approves the work. Other project TODOs are also deferred.

### Starter and CI

- [ ] Avoid rebuilding Lean infrastructure when the starter version changes.
  The Dockerfile copies `lakefile.toml` into the infrastructure stage before
  building its Lean inputs, so a version-only edit invalidates that layer.
  The 0.1.3 → 0.1.4 laptop trial rebuilt infrastructure, including
  `DecoderNormalForm.lean`, which took about 24 minutes on one laptop
  core in the baseline run. Separate version-dependent
  metadata from infrastructure build inputs for Docker and WSL Containers.
  Preserve invalidation for changed sources, dependencies, toolchains, and
  build settings. Verify correctness and measure before and after with an
  isolated version-only bump and with real build-input changes.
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
- [ ] Automate `scripts/check-concrete-fixtures.sh` in development CI.
  It checks the three counterexample instruction tables against linked ELFs
  from patched starter exports. Build those fixtures in the workflow or
  use small checked-in ELFs.
- [ ] Improve admissibility witnesses and consider shipping a worked
  starter counterexample after observing CChat's attempts.
  `InstructionTests.ConcretePopcountWitness` has about 110 reusable lines
  in riscfree.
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


- [ ] Simplify concrete counterexample witness construction.
  - Generalize the existing `ConcretePopcountWitness` development fixture
    into reusable infrastructure.
  - Automate routine admissibility and initial machine-state proofs.
  - Provide a worked counterexample example in riscfree-starter.
  - Preserve the approved specification and existing trust model.
  - Measure the improvement using independent coding-agent experiments.

  Update the canonical TODO list with today's findings. Consolidate with existing entries rather than duplicating them.

**Release workflow improvements:**
- Prioritize time to first local reader experiment.
- Distinguish local alpha, locally accepted release candidate, and public release.
- Investigate incremental desktop image patching and Lean artifact reuse.
- Run local and hosted CI concurrently.
- Keep performance benchmarks off the release critical path.
- Automate reliable laptop-to-desktop image transfer, with error checking.
- Continue development of the next version during public release checks.

**Research experiments:**
- Repeat the four-222 and recursive counterexample experiments independently with 0.1.5 and 0.1.6.
- Compare elapsed time, handwritten Lean code, human interventions, and mechanically accepted incorrectness certificates.
- Test unfamiliar correct implementations, including Kernighan's popcount algorithm.
- Eventually develop a systematic suite of correct implementations and deliberately incorrect variants, including held-out examples.

Record the completed 0.1.4 experiments and distinguish their partial successes from fully checked incorrectness certificates.

Commit and push only the TODO file, then stop.
