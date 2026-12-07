# riscfree project history

This is the historical record: results, provenance, measurements, and
decisions through December 6, 2026. It is the former project checklist,
moved here unchanged below this note when the active checklist was
reorganized. It is **not** a checklist: the open (`[ ]`) items below were
consolidated, reprioritized, or listed as obsolete in
[the active checklist](todo.md), which is canonical for open work. Add new
results here (or in the linked technical documents and handoffs), not open
work.

The former introduction follows.

---

Updated December 5, 2026.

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

- [ ] High priority, infrastructure: investigate reusable verified compiler
  helpers, starting with `memmove`. In CChat's completed BoundedVec
  experiment (`62be015`), about 2,300 of 4,492 routine Lean lines concern
  `memmove` and its trampoline (tables, step lemmas, loop invariants, three
  paths, cross-image rebasing), and decoding its 246-entry table dominated
  build and replay. Investigate how a routine could cite a verified helper
  certificate (proved once, outside the routine) while the checker still
  verifies the helper's actual linked bytes in this executable, the
  premises that apply at each call (alignment, overlap, no-wrap bounds,
  stack budget), and its memory effects (frame and written range).
  Consider cross-image call composition with rebase and frame lemmas.
  Keep this separate from the repeat BoundedVec experiment below, which
  first measures the decoding and symbolic-automation changes alone.
  Do not use CChat's solution as reader-visible material; build the
  helper certificate independently in maintainer infrastructure.

Keep each candidate isolated and optional research and optimization off
active release paths.

- [ ] Evaluate the independent 0.1.6 recursive reader result and record the
  final linked verification outcome. Defer further concrete-execution
  redesign until that evaluation. See
  [faster recursive proof construction](#faster-recursive-proof-construction).
- [x] Complete [0.1.6 production acceptance](#016-production-candidate-accepted-and-available-on-the-desktop)
  and verify the desktop transfer. Public 0.1.6 publication is deferred.
- [x] Deliver the [0.1.7 desktop alpha](#017-reader-cache-recovery)
  from the accepted 0.1.6 image. Keep existing reader volumes available.
- [x] Complete 0.1.7 local and hosted production acceptance and verify
  the desktop transfer.
- [x] Integrate 0.1.8 from the accepted 0.1.7 candidate. It combines
  Chat 3's validated arithmetic and layout proofs (`c3bfcbc`,
  `post-017-proof-layout`) with Chat 4's specification review and approval
  workflow (`e0518b7`, `starter-statement-review`). Coordination record:
  `~/deldir/riscfree-starter-0.1.8/integration-handoff.md`.
- [x] Deliver the verified [0.1.8 desktop alpha](#018-arithmetic-and-layout-proofs-and-specification-review).
- [x] Complete [0.1.8 production acceptance](#018-arithmetic-and-layout-proofs-and-specification-review)
  and verify the desktop transfer. Public publication is deferred.
- [x] Integrate Chat 3's symbolic-execution milestone (`9998e2d`) and
  disposable-volume cleanup (`5046426`) on accepted 0.1.8 for a private
  research alpha. Preparation and verification record:
  `~/deldir/riscfree-starter-next-research/handoff.md`.
- [x] Complete the independent recursive popcount trial from the proof-free
  symbolic research reader. The 63-minute trial kept the insertion reader
  and archived solutions separate. See the
  [comparison and next research increment](../docs/symbolic-reader-findings.md).
- [x] Complete both 0.1.5 counterexample trials. Four-222 and recursive
  popcount are both complete successes, unlike the partial 0.1.4 results.
  See [reader trials on 0.1.5](#completed-reader-trials-on-015-december-3-2026).
- [ ] Repeat four-222 and recursive popcount independently on the 0.1.6
  desktop alpha. See [reader experiments](#independent-reader-experiments).
- [x] Archive the successful 0.1.5 recursive proof and its failure diagnostics.
  The archive also contains recovered four-222 proof files.
- [x] Consolidate durable project workflow instructions in a repository
  document referenced by `AGENTS.md`. Cover worktrees, handoffs, laptop
  access and build lock, thermal safeguards, local alphas, CI, publication,
  and experimental baseline setup. Avoid requiring new chats to reconstruct
  operational knowledge from old conversations.
  See the [starter workflow](../docs/starter-workflow.md) and
  [local starter CI runbook](../docs/starter-local-ci.md).
- [ ] Review the reader results before choosing further proof infrastructure
  work. Prioritize observed blockers over speculative improvements.
- [x] Implement generated, immutable [starter experiment packages](experiment-packages.md)
  with proof-free and solved variants and keep the default verified
  popcount example. See [0.1.9](#019-experiment-packages) for acceptance
  and publication.
- [ ] Adopt and validate [common Cargo linking for the QEMU harness](#common-cargo-linking-for-the-qemu-harness)
  for the next starter candidate. Transfer the infrastructure separately
  from the independent BoundedVec reader experiment.
- [ ] Resolve [allocation ownership](allocation-ownership-spec.md) in the
  shared call contract. This is on the Paper 1 critical path. The
  independent BoundedVec reader stopped before formalization because
  ownership could be expressed only by granting write access. The owner
  approved the design. It is implemented in `bb47970`, and the allowlisted
  reader update was delivered on December 6. The owner re-approved all
  six affected statements on December 6: `popcount128` in the default
  starter (`44f3444…`) and the recursive-4128 fixture (`07e103c…`), and the
  four archived BoundedVec statements. Meaning is proved unchanged by
  `InstructionTests/LegacyContract.lean` for `Behavior` statements.
  Remaining: full laptop and hosted acceptance.
- [ ] Deferred assurance (do not block alphas): prove an `OutcomeBehavior`
  legacy-equivalence theorem, the trap-aware analogue of
  `Legacy.verifiedCall_of_unowned`. The archived BoundedVec insert
  statements are `OutcomeBehavior`s, whose re-approval rested on the
  machine-checked `Legacy.machineEntry_lift` and `Legacy.callPolicy_lift`
  plus the observation that `OutcomeBehavior` uses regions only through
  those two definitions. Add it as a source-only test next to the fixture,
  outside every approval closure, or retire the requirement if the fixture
  is frozen as a historical archive (see the retirement item below; no
  other statement is an `OutcomeBehavior`).
- [ ] Retire the archived four-routine BoundedVec fixture
  (`starter-experiments/bounded-vec`, u32 and Pair) once the new u32-only
  BoundedVec experiment is verified and ready to replace it.
  - Archive first: the fixture, its specifications, proofs, approvals,
    snapshots, and reproduction instructions (exact revision, image, and
    commands), as a permanent archive under `/mnt/d/` and in Git history
    (tag the last revision that verifies it).
  - Then remove it from active CI (`Experiment package verdicts`, the
    `test-experiment-packages` cases, the laptop `proof-experiments` step),
    from experiment packaging and the catalog, and from future approval
    migrations.
  - Its unique regression coverage, absent from every other active example:
    trap-aware `OutcomeBehavior` statements and the QEMU expected-trap
    tests; a linked compiler-builtin callee (`memmove`) with
    `CallerContext` nested calls; an indirect (pointer-returned) result ABI;
    one specification instantiated for two element types; 42 checker
    self-test rejections against 18 for `popcount128`; and a 10,800-line
    proof that exercises shared infrastructure at scale (it found the
    coverage-constructor breakage in the ownership migration). Decide which
    of these the new experiment covers, and preserve the rest as small,
    separate regressions before retirement.
  - Retire the deferred `OutcomeBehavior` equivalence item above if nothing
    else needs it.
- [x] Deliver the integrated desktop alpha
  `riscfree-starter-local:alpha-cargo-6008d29` (image
  `sha256:4f11c974781b…`), from source `6008d29` and standalone export
  `a2e9026`. It combines the 0579c38 reader workflows, the reader container
  network policy, and allocation ownership. A thin layer on
  `alpha-cargo-66b5fdc` adds the regenerated experiment catalog and
  proof-free bundles, reusing the prebuilt Lean libraries. The fresh-volume
  smoke passed native tests, QEMU, the Lean proof build, the axiom audit, and
  all five offline bundle IDs. Statement approval fails only because the
  `popcount128` re-approval is pending. Start a reader with
  `bash scripts/start-reader-alpha.sh ~/deldir/riscfree-starter-cargo-linking/alpha-6008d29.identity <prefix> <trial>`.
  After the re-approvals, rebuild the layer and rerun the smoke.
- [x] Deliver the re-approved desktop alpha
  `riscfree-starter-local:alpha-cargo-2c97677` (image
  `sha256:faede35fac3a…`), from source `2c97677` and standalone export
  `e644ba3`, a thin layer on `alpha-cargo-66b5fdc`. It carries the six
  re-approved statements (`60c642f`) and keeps approval snapshots out of
  proof-free experiment variants (`2c97677`). The fresh-volume smoke passed
  native tests, QEMU, and `just verify` with statement approval, and all
  five offline bundle IDs. Start a reader with
  `bash scripts/start-reader-alpha.sh ~/deldir/riscfree-starter-cargo-linking/alpha-2c97677.identity <prefix> <trial>`.
  Laptop verify and hosted CI of `2c97677` run in parallel.
- [x] Found and fixed while building it: approval snapshots quote the full
  text of `proof/Riscfree/**`, which in the BoundedVec solved variant
  includes solution modules (`Memmove/*`, `CallerContext`, `OutcomeTrace`,
  `BoundedVec/Composition`). The bounded-vec proof-free bundles in the
  local alphas `66b5fdc`, `6008d29` and `60c642f` carried them; the leak
  checker treated quoted names as public. Nothing was published, and the
  independent reader's base checkout (`4f97957`) and image contain no
  snapshots or experiment bundles. Do not use `riscfree-experiment
  bounded-vec` from those three alpha images for a blind trial.

## Release and development workflow

Distinguish three milestones: local alpha (suitable for independent reader
experiments), locally accepted production candidate, and public release.
Report local and public status separately.

- [ ] TODO0 Make every verification and benchmark script stop on a failed
  build before kernel replay or audit; never let replay of a stale artifact
  pass for verification of current source. Chat 2's decoding scripts now
  delete a module's `.olean` before rebuilding it, but downstream stale
  artifacts remain a gap (for example, `mixed.sh checks` audited
  `MixedFast` without rebuilding it). Audit `verify.just`, `scripts/ci/`,
  the experiment benchmarks, and the starter's `just verify` and
  `kernel-check` for the same hazard, and add a regression that edits a
  proof, breaks the build, and confirms replay and audit fail.
- [ ] Establish a fast, reproducible desktop alpha procedure. Investigate
  incremental patching of the previous image and reuse of compatible Lake
  artifacts. Require source and artifact correspondence and a passing
  baseline `just verify`; record any production acceptance checks not yet
  run. Do not present an alpha as a fully accepted public release.
- [ ] Document and consistently apply parallel local and GitHub CI once the
  production candidate is committed. Keep optional performance benchmarks
  off the critical path. Prepare the next version while public release
  checks run, subject to the shared laptop resource lock.
- [x] Make desktop smoke-test volumes disposable after successful
  validation. The next starter integration source has the tested
  `test-volume` helper in `5046426`. It preserves a failed test volume
  for diagnosis. See [disposable desktop checks](../docs/starter-local-ci.md#disposable-desktop-checks).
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

## Common Cargo linking for the QEMU harness

Use ordinary Rust methods with `#[unsafe(export_name = "...")]` as
verification entry points. A stable symbol names the compiled method, so
new examples can use Rust's ordinary types and calling convention without
`extern "C"`, `repr(C)`, raw-pointer interfaces, or forwarding functions.
The independent BoundedVec reader reports passing native tests, QEMU tests,
and `just setup`, and found direct calls to the named methods in the
disassembly.

An experimental desktop alpha is available as
`riscfree-starter-local:alpha-cargo-49a9d77` from source `49a9d77` on
`starter-cargo-linking` and standalone export `87973a1`. Rust 1.100.1,
native tests, QEMU, and the five offline proof-free bundle IDs passed smoke
checks. Start a fresh reader with
`bash ~/deldir/riscfree-starter-cargo-linking/alpha-reader.sh <trial-name>`.
Guarded laptop acceptance was started on the same revision. The first
packaging regression exposed an obsolete expectation that the source-only
example replaces the harness main file. Follow-up `4d90af0` corrects the
assertion and passes the focused test. The solved BoundedVec fixture and
full acceptance are pending. The independent reader's workspace and the
published 0.1.9 release remain separate from this alpha.

The updated experimental 0.1.10 alpha is
`riscfree-starter-local:alpha-cargo-068f096` from source `068f096` and
standalone export `99c8f94`. The export includes the specification review
guide and the packaging test for an unchanged shared harness. Fresh-volume
Rust, native, and QEMU smoke checks passed, along with the five offline
proof-free bundle IDs. Start a reader with
`bash ~/deldir/riscfree-starter-cargo-linking/alpha-reader-068f096.sh <trial-name>`.
The prior laptop run passed source proofs and the concrete fixtures. Its
solved BoundedVec package reached linked-byte verification and rejected the
relocated entry. The candidate below superseded that laptop run.

The current experimental alpha is
`riscfree-starter-local:alpha-cargo-66b5fdc`, from source `66b5fdc` and
standalone export `b32000a`. It includes disposable CI checkouts for source
mutation tests and matches the archived published BoundedVec certificate's
linked addresses and instruction tables to the new ELF. Its approval
snapshots and behavioral specifications are unchanged. Fresh-volume native
and QEMU smoke checks and all five offline proof-free bundle IDs passed.
Start a fresh reader with
`bash ~/deldir/riscfree-starter-cargo-linking/alpha-reader-66b5fdc.sh <trial-name>`.
Guarded laptop acceptance and hosted source, standalone, and image checks
are in progress. The desktop artifact is an experimental alpha.

Known-good hosted checkpoint: `3a04580` on `starter-cargo-linking`
(reader container network policy, on top of `66b5fdc`). Hosted
[Verification run 47692636620](https://github.com/CarlKCarlK/riscfree/actions/runs/47692636620)
passed every job it ran: classification, Lean proofs and linked ELFs,
linked fixtures and source kernel replay, Rust host and QEMU tests, starter
verification and regressions, and experiment package verdicts. It was a
normal push run: `fresh_starter` was skipped, and it ran no full-mode
verification, standalone export, or image builds. The changed
`acceptance.sh` passed one offline desktop acceptance run (755 s), but
`3a04580` has had no full laptop acceptance (`verify`, `image`, `fresh`).
The last full laptop acceptance is of `66b5fdc`. `3a04580` is the last
commit before the allocation ownership change and still matches every
recorded approval. Reuse it as a checkpoint; do not rebuild it.

- [ ] Transfer the harness build and artifact-discovery changes into a
  subsequent starter candidate based on 0.1.9. Make a normal Cargo path
  dependency the common path for every starter example, including the
  existing `extern "C"` examples with their current APIs. Build locked for
  `riscv32im-unknown-none-elf` with the library's pinned release settings and
  LTO disabled. Replace separate compilation and linking of `routines.o`.
  Have `build_harness.py` select the harness ELF and target library archive
  by Cargo artifact identity from that build and extract the actual object
  for the existing checker. Fail on ambiguous or unsupported archive
  layouts. Keep artifact capture isolated from concurrent builds.
- [ ] Share auxiliary files across examples. Keep `main.rs` and `runtime.rs`
  byte-for-byte identical, as reported for the reader experiment and
  released popcount starter. Keep example-specific calls, test cases, and
  optional panic cases separate from shared build and runtime code.
- [ ] Preserve the checked constant pool. The current `link.x` sends only
  `*/routines.o` sections `.rodata.cst4`, `.rodata.cst8`, `.rodata.cst16`,
  and `.rodata.cst32` to `.riscfree_constants`. A synthetic RV32IM test
  with the Rust 1.100.0 linker showed that an archive member's constants
  fall into ordinary `.rodata` under the current selector. An
  archive-and-member selector placed only the selected constants in
  `.riscfree_constants`, even with an identically named member in another
  archive. Validate a narrowly scoped selector against actual Cargo
  archives and linker maps. The archive member selected at link time must
  agree with the object sent to the checker. Keep harness and other
  dependency constants outside the checked pool.
- [ ] Keep accepted 0.1.9 source, export, tag, images, and bundles pinned.
  The transfer covers shared infrastructure. The independent reader keeps
  responsibility for its own specifications and proofs.

### Required migration regressions

- [ ] Run `just test`, `just emulate`, and `just setup` on an ordinary
  Rust method example and on the existing C-ABI examples. Confirm linked
  calls reach the intended exported symbols. Exercise clean and warm
  builds, source edits, and alternate target directories. Reject missing
  or ambiguous artifact selections and stale or mismatched object/ELF
  pairs. Confirm missing registrations and undeclared reachable helpers
  still fail the existing checks.
- [ ] Exercise a constant-free routine, the fixed-constant and four-222
  fixtures, and a harness or other dependency with its own fixed-size
  constants. Check input ownership in the link map and verify the final
  pool's bytes, address, and read-only load mapping. Confirm the checker
  rejects changed pool or instruction bytes and mismatched addresses.
- [ ] Preserve the exact-ELF handoff. Verify that QEMU in `just verify`
  receives the snapshotted ELF checked by Lean with the recorded SHA-256,
  without rebuilding, even if the Cargo output changes after capture. Keep
  optional panic tests skippable for examples without them. For panic-enabled
  examples, check each case against the expected trap address, instruction,
  cause, and exit status in its own ELF, and reject a normal return or wrong
  trap.
- [ ] Test concise verification on fresh and warm Lean caches. The fresh
  run must stream copy start and elapsed-time completion and retain the
  log. The warm run must skip the copy and its progress messages. In a
  network-disabled fresh export, apply `just example boundedvec` twice.
  Confirm the source and test swap works, the second application is a
  no-op, and the Lean tree and Git index are preserved. Check shared
  auxiliary files byte-for-byte across the export and experiment bundles.
- [ ] Reproduce the standalone export twice and rerun the experiment
  package matrix. Proof-free variants must pass setup and report unproved
  routines. Solved correct variants must verify and replay, and solved
  incorrect variants must retain their checked counterexample verdicts.
  Compare linked entry addresses, routine and helper bytes, and constant
  pools against the baseline. Review any changed fixed images before
  accepting the candidate, and preserve the approval and axiom checks.
  Run the normal, full, and fresh-starter hosted gates, standalone
  verification, and local and hosted image acceptance.

## Independent reader experiments

Use fresh agent conversations and isolated checkouts or reader volumes for
independent comparisons. Preserve Rust code and approved specifications
during proof attempts. Separate initial attempts from subsequent self-review
or repair attempts.

Use the same initial prompt for comparable trials:

> Compile the current `src/lib.rs` and construct a Lean proof that the
> resulting machine code satisfies the approved specification, or a Lean
> proof of a counterexample. Do not change the Rust code or the specification.

- [ ] Repeat four-222 and the original recursive popcount with fresh reader
  agents in isolated 0.1.6 alpha workspaces. Keep the implementations and
  original prompt fixed, withholding known witnesses and earlier solutions.
  Measure whether the new witness infrastructure reduces agent proof effort
  as well as fixture source-line counts.
- [ ] Preserve both clean-baseline trials and iterative trials that replace
  an existing proof or counterexample. Verify the starting state and record
  which workflow each trial used.
- [ ] Before replacing an implementation, archive sources, diffs, registry
  entries, complete command output, exact prompts, agent/model, timestamps,
  revision, image, compiler, and final verdict. Keep unsuccessful and
  incomplete attempts for the article.
- [ ] Measure time to identify a mathematical argument or counterexample,
  time to construct a kernel-checked proof, total time in Lean builds
  including failures, and time to obtain a mechanically accepted
  certificate for the linked executable. Count failed proof attempts,
  human interventions, and routine-specific handwritten proof lines.
  Record separately when a modeled execution is proved, when a valid
  correctness certificate is ruled out, and when the linked checker accepts
  an incorrectness certificate. Track concrete steps as one data point.
  On 0.1.5 the 57-step recursive prefix took about 48 minutes in an
  iterative trial, compared with about 14–15 minutes for the 130-step
  four-222 execution, so step count does not predict proof effort.
- [ ] Distinguish finding a counterexample, proving it in Lean, and
  mechanically checking it against the linked executable. Record handwritten
  proof size, failed and successful Lean build times, and
  certificate-acceptance time for each.
- [ ] Test unfamiliar correct implementations, including Kernighan's
  population-count algorithm, against the same specification. Measure
  whether the agents can prove correctness without weakening the contract.
- [ ] Develop a systematic suite of correct and deliberately incorrect
  implementations, including wrong returns, stack violations, and unauthorized
  memory accesses. Reserve held-out examples to detect overfitting the
  infrastructure to known fixtures.

### Independent BoundedVec reader experiment (December 5, 2026)

This experiment is the critical path for Paper 1. The first reader completed
the simplified ordinary Rust ABI implementation at `52918d3` on
`boundedvec-reader`. Full verification and independent kernel replay passed.
The repeat verification took 43.322 seconds. Preserve both reader
environments and the Git bundle of the completed branch. The accepted
0.1.9 release retains its pinned revisions.

For the second trial, start a fresh agent before drafting the English
specification. Use the same Rust source and tests, the general specification
checklist, and the reusable proof tools. Keep the reference solution,
approval snapshots, and solution artifacts outside the trial. Record the
source, tools, prompt, verification timings, failures, and interventions.
The owner reviews the English behavior before formalization and approves the
formal statement before relying on a certificate.

- [ ] Preserve the accepted Cargo-linking checkpoint separately from reader
  development. Use focused intermediate checks and retain full acceptance
  for changes to the released trust, proof, or executable inputs.
- [ ] Reuse generated instruction facts, block summaries over symbolic
  snapshots, loop induction, localized arithmetic, and constructive
  admissible-call witnesses. Carry the lessons into the agent requirements
  and reader documentation without importing the first reader solution.
- [x] Integrate reader workflows at `0579c38`, including an advisory ZIP
  with explicit opt-in for Lean sources, human-confirmed approval
  retirement, and independent Git projects that preserve the committed
  tree. Run the focused regressions in starter CI.
- [x] Apply the workflows to the experimental desktop alpha
  `riscfree-starter-local:boundedvec-reader-alpha-0579c38`. The alpha
  starts from the unchanged Rust source and tests with no English draft
  or approved Lean statement for BoundedVec. Native and QEMU tests,
  kernel checking of generated facts, advisory ZIP, and standalone
  project smoke checks passed.

- [x] Establish a fresh reader environment from the accepted pre-BoundedVec
  0.1.9 candidate.
- [x] Introduce the BoundedVec Rust sources and tests without importing its
  specifications or proofs.
- [x] Pass all 12 native tests, three QEMU cases, and emulator fault-injection
  checks.
- [x] Have Codex independently draft specifications for the four exported
  routines.
- [x] Have Claude recover the interrupted Codex session and begin independent
  specification review.
- [x] Simplify the Rust example to two ordinary Rust ABI entries before
  approving specifications. The completed reader commit preserves the
  exact Rust sources and tests for the second trial.
- [ ] For examples that use panic, investigate general-purpose termination
  contracts that distinguish routine-level panic invocation from
  executable-specific panic handling.
- [x] Verify and replay the two routines against the first reader's approved
  specifications and archive the completed branch.
- [ ] The second reader found that `CallerRegion` combines permission with
  ownership: a range is separated from image memory only if it is
  writable. A specification cannot name image ranges, and placeholder or
  literal addresses either say nothing or tie the statement to one build.
  Review found that byte-width PMA validity is insufficient and that
  changing `callerOwned` would break archived proofs. The general design
  in [allocation ownership](allocation-ownership-spec.md) adds an `owned`
  flag that grants no access, plus width-aware validity and separation
  clauses, and proves that existing statements keep their meaning.
- [ ] In the second trial, use the shared checklist when reviewing invalid
  inputs, capacity failures, allocation ownership, input coverage, and
  the permissions used by compiler helpers. Record the reviewed English
  behavior and obtain human approval of the new formal statement.
- [ ] Align the published walkthrough with the final Rust example in a
  subsequent starter release if necessary.
- [x] CChat's second-trial verification completed at `62be015` (branch
  `verify-bounded-vec`, base `5c0140a`), on image
  `ghcr.io/carlkcarlk/riscfree-starter:0.1.10`. Both routines are proven
  (`VerifiedCall`) against the owner-approved statements
  (`bounded_vec_new` `8fbf3b31…`, `bounded_vec_insert` `81a56265…`):
  `bounded_vec_new` with 0 stack bytes; `bounded_vec_insert` with 64 bytes
  (32 routine, 32 `memmove`) through two helper images. `just verify` and
  `just kernel-check 2` pass.
  - Effort: 2 h 06 min of proof authoring (16 min for `new`), one Claude
    Opus 5.5 agent, 240 responses, about 340 k output tokens, about 51 M
    context tokens, 245 tool calls (36 `lake build` runs), one compaction.
  - Size: 4,492 authored routine Lean lines (about 3,960 hand-written;
    about 530 generated tables), of which about 2,300 concern `memmove`.
  - Times: cached `just verify` 62 s; clean routine proofs 14 min 44 s
    (853 s Lean build); `just kernel-check 2` 8 min 36 s. `Memmove.lean`
    alone builds in about 605 s and replays in 311 s.
  - Statement findings while proving: the `memmove` no-overflow premise
    needed `S + N + 8 ≤ 2^32` (storage may end at the top of memory), and
    `storageApart` needed a `capacity = 0` case.
  - Archive (SHA-256 verified, with Claude and Codex transcripts and the
    verification logs, `MANIFEST.sha256`):
    `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r2-62be015/`.
    The report lists reusable-infrastructure opportunities; the memmove
    helper item above and the deferred analyses below draw on it.
  - Keep this archive, its report, and its transcripts away from every
    future independent reader, including the repeat experiment below.
- [ ] Repeat the independent BoundedVec verification experiment on the
  combined alpha that contains Chat 2's decoding improvements and Chat 3's
  symbolic automation (integrated on `starter-cargo-linking` as `2fe3658`
  and `f647597`). The decoding work must be reviewed and integrated first.
  - Baseline: CChat's completed experiment at `62be015`.
  - Use the same Rust source and tests and equivalent approved
    specifications. Start a fresh agent with no access to the baseline
    solution, the archived fixture, approval snapshots, or other solution
    artifacts, as for the second trial.
  - Compare elapsed time, AI output tokens, cumulative context tokens,
    tool calls, routine-specific Lean lines, clean and cached verification
    times, and independent kernel replay time. Record the alpha image,
    source revisions, prompt, failures, and interventions for both runs.
  - Preserve both experiments (environments, Git bundles, logs, and
    reports) as a permanent archive under `/mnt/d/`.

### Completed reader trials on 0.1.5 (December 3, 2026)

Both counterexample trials are complete successes: each produced a
registered `IncorrectCall Spec linkedImage` certificate accepted by the
linked checker. This contrasts with the partial 0.1.4 results. Four-222
is a functional failure (wrong return value). Recursive popcount violates
the approved stack budget; its functional correctness was not formally
proved. Each violates the full approved machine-level contract.

#### Baseline and controls

- [x] The accepted desktop image passed baseline `just verify` in 35.082 s
  after initial cache preparation. The checker passed 18 expected rejections.
- [x] With unsaved source, the agent recognized that the existing
  implementation and proof still verified and stopped without edits.
- [x] With invalid source, the agent stopped at the Rust compilation error
  and left the Rust code intact.

#### Four-222

- [x] Classify the independent CChat trial as a complete success. It took
  about 14–15 minutes, compared with about 44–46 minutes for the partial
  0.1.4 trial. The agent independently found `[222; 4]`, which returned
  0 instead of 24, and verified a 130-instruction execution through the
  compiler-linked `memcmp` helper with constant data and stack operations.
- [x] Prove `IncorrectCall Spec linkedImage` for every possible stack
  requirement and register the certificate. It passed linked-byte, approval,
  and axiom checks. `just check-counterexamples` passed in 32.449 s with
  21 expected rejections. `just verify` returned the explicit
  proven-incorrect verdict in 29.369 s. Independent kernel replay passed
  for all 47 proof modules. Native and QEMU tests passed.
- [ ] CChat: recover and archive the exact four-222 proof sources and logs
  if they survived the recursive trial. Their preservation is unconfirmed.
  This is separate from archiving the recursive proof.

#### Original recursive popcount

- [x] Classify the trial as a complete success. CChat ran it on December 3,
  2026, from 2:33 PM to 3:21 PM PST (48 minutes). It used a fresh agent
  conversation but the existing four-222 workspace with its proof files
  intact. This was intentionally an iterative-development experiment, not
  a clean-baseline experiment.
- [x] The agent independently identified input `[2, 0, 0, 0]`, which forces
  three nested calls. A 57-step Sail execution prefix establishes 96 bytes
  of stack use against the approved 64-byte budget. Recursion is bounded
  (at most 129 simultaneous calls); the violation is of the approved stack
  budget, not unbounded recursion.
- [x] Prove and register a complete `IncorrectCall Spec linkedImage`
  certificate using `Prefix.rejectVerifiedStack`.
  `just check-counterexamples` and independent kernel replay of all
  47 modules passed. `just prove` and `just verify` correctly reported
  proven incorrectness. Native and QEMU tests passed.
- [x] CChat reported no changes to the Rust implementation, approved
  specification, approval file, infrastructure, or toolchain.
- [x] Observed proof obstacles included witness admissibility, address
  arithmetic and no-wrap normalization, `concrete_run` syntax restrictions,
  expensive reduction of concrete machine states, recursion-depth limits,
  and heartbeat exhaustion. An 844-second Lean build failed with a `whnf`
  timeout and an `isDefEq` timeout at 16 million heartbeats. See
  [faster recursive proof construction](#faster-recursive-proof-construction).
- [x] Archive the successful recursive proof and failure diagnostics in
  `~/riscfree-saved/2026-12-03-popcount128-recursive-counterexample/`.
  The archive contains the proof sources, workspace diff, and build and
  verification logs.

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

### 0.1.9: experiment packages

The owner approved publication after production acceptance. Starter 0.1.9
is [published](https://github.com/CarlKCarlK/riscfree-starter/releases/tag/v0.1.9) at standalone
export `7315dc38709af7c72fb916796c59210bc884d278`.

- [x] Integrate the experiment generator, versioned catalog, reader
  selection, and variant-neutral documentation in source
  `c215e4443cf9ae54d2c8ee04234103ed04bc5cb8` on `candidate-0.1.9`.
  Two exports matched, and the matching standalone commit is
  `0facf2b531546ff7b383e5228757a4d4cbb3c94b`.
- [x] Integrate the export-check candidate `52c9513` and Chat 3's symbolic
  continuation milestone `7aaff07` (cherry-picked as `196110d`).
- [x] Validate proof-free and solved variants of `popcount`,
  `popcount-four-222`, `popcount-recursive-64`, and
  `popcount-recursive-4128` in the eight-bundle compatibility gate.
  It ran from `2f239ab` on the accepted 0.1.8 laptop image after the
  symbolic continuation integration. The [experiment table](experiment-packages.md#paper-1-experiments)
  records the expected verdicts.
- [x] Deliver desktop alpha `riscfree-starter-local:alpha-019-c215e44`
  using the accepted 0.1.8 image and compatible Lean caches. The alpha
  carries all four proof-free bundles. Its image patch uses fixed bundle
  mode 644 (tooling commit `ff09bae`). A fresh-volume smoke test on the
  final image passed `just verify`, confirmed Rust 1.100.0 and all four
  bundle modes, selected the proof-free 4,128-byte recursive experiment
  from the local bundle, and confirmed the noninteractive solved guard.
- [x] Pass guarded production image acceptance for `c215e44` and the hosted
  [fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47473802265),
  [standalone verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47473793005),
  and [both image architectures](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47473804707).
  The laptop image is `riscfree-starter-local:candidate-019-c215e44`.
- [x] Repair the original-recursive fixture at `24fd2e4`. The guarded
  laptop and both hosted proof jobs passed all eight bundles. Hosted full
  replayed 189 source modules and 53 starter modules. Both hosted jobs
  reached their time limits during fixed-address regressions, and guarded
  verification stopped at a GitHub-specific checkout path after standalone
  `just verify` passed. The unfinished laptop stages passed using the
  retained export. [Normal recheck](https://github.com/CarlKCarlK/riscfree/actions/runs/47482343545)
  and [full recheck](https://github.com/CarlKCarlK/riscfree/actions/runs/47482377547).
- [x] Fix the local checkout path and run hosted fixtures, experiment
  verdicts, and standalone regressions in parallel after one Lean
  build. All prior acceptance checks remain in the workflow.
  See tooling commit `9d10685`.
- [x] Archive the candidate's eight bundles with verified checksums and
  preserve the compatibility gate logs under
  `/mnt/d/riscfree-archive/2026-12-04-experiment-packages/`. Add the
  remaining acceptance evidence there as jobs complete.
- [x] Integrate the BoundedVec construction and insertion experiment
  from Chat A's verified handoff `6a1321f`. Both variants preserve the
  generic Rust implementation and four approved specs and snapshots. The
  solved variant includes the checked memmove certificate, native
  ownership tests, two intentional-panic QEMU checks, and independent
  kernel replay in the release gate.
- [x] Pin integrated source `8bd36298d61a2336b78fd11be5a1a4bd42053494`
  and reproducible export `7315dc38709af7c72fb916796c59210bc884d278`
  on `candidate-0.1.9`. The desktop alpha is
  `riscfree-starter-local:alpha-019-8bd3629`, with all five proof-free
  bundles for offline selection. All ten bundles and original handoff
  evidence are archived under
  `/mnt/d/riscfree-archive/2026-12-04-experiment-packages/integrated-8bd3629/`.
- [x] Make the one-time prebuilt Lean cache copy visible from concise
  verification. Print progress before copying and report elapsed time
  after completion. Warm runs skip both messages.
- [x] Ship the source-only BoundedVec walkthrough. `just example boundedvec`
  in the starter checkout works offline and swaps in the Rust sources,
  native tests, and QEMU harness. The Lean tree and the Git index are
  preserved. Offline tests covered all 12 native cases and normal and
  intentional-panic QEMU cases.
- [x] Pass integrated 0.1.9 production acceptance. Guarded laptop run
  `dd27a330c33d4283967b1b9c3671169e` passed all ten experiment verdicts,
  standalone regressions, and fresh-volume image acceptance. It peaked at
  54.05 °C. The accepted desktop image is
  `riscfree-starter-local:candidate-019-8bd3629` with matching laptop and
  desktop ID
  `sha256:bf6639ca723eb41297348fd5762b419d1b3815001a4d1cfed2a7cbaf9e40072c`.
  All hosted gates passed, including
  [normal source](https://github.com/CarlKCarlK/riscfree/actions/runs/47536377247),
  [full source](https://github.com/CarlKCarlK/riscfree/actions/runs/47536376570),
  [fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47536378978),
  [standalone verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47536369144),
  and [both image architectures](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47536368204).
- [x] Publish the version-matched proof-free and solved bundles and
  `SHA256SUMS` with [0.1.9](https://github.com/CarlKCarlK/riscfree-starter/releases/tag/v0.1.9). All ten public
  downloads matched their archived SHA-256 hashes. The [tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47562178725)
  and [tag image workflow](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47562178721) passed. The public
  Linux AMD64 and ARM64 image `ghcr.io/carlkcarlk/riscfree-starter:0.1.9`
  has index digest `sha256:3073fa9998c2a5424081075889fc631cc650977ea876aeb2faaa8ec5a7871dd6`. The GitHub and registry
  SLSA attestations verify against that digest and the exact tagged export.
- [x] Compare Rust 1.100.1 with 1.100.0 and upgrade canonical `main`.
  All six canonical ELFs retain the verified instruction bytes, helper
  bytes, and linked routine addresses. The `delete_extra` helper gained a
  new compiler-mangled name. The verifier and its corruption test use that
  exact name. The four-222 starter constant pool retained its bytes and
  address in the Rust-only comparison. Keep the published 0.1.9 release
  and existing independent and controlled experiments pinned to 1.100.0.
  Comparison logs are in `~/deldir/riscfree-rust-1.100.1/`.

### 0.1.8: arithmetic and layout proofs and specification review

- [x] Combine both independently validated changes on accepted 0.1.7.
  Source `f91fb305a230cdecd08bcce5b4dc37409760cec9`, standalone export
  `9dc9936792497146f86687f7bade417763120081`. Two exports matched
  byte for byte. The approved statement and toolchain pins match 0.1.7.
- [x] Verify the exact desktop alpha `riscfree-starter-local:alpha-018-f91fb30`
  using the accepted 0.1.7 image as the seed. A clean `just verify`
  passed in 283.673 s after the seed copy. Independent replay of the
  address module and the combined statement-review regressions passed.
  Use `bash ~/deldir/riscfree-starter-0.1.8/alpha-reader.sh <trial-name>`
  for a separate reader workspace and home.
- [x] Pass guarded laptop acceptance and all five hosted workflows for
  the exact candidate. The laptop built the image in 3,656.68 s and
  passed fresh-volume acceptance in 971.06 s. Fresh and warm verification
  took 161 s and 49 s. ACPI CPUZ peaked at 62.05°C.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47281344391) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47281347142) ·
  [Fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47281350604) ·
  [Standalone CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47281347721) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47281354867)
- [x] Verify the production image's desktop transfer. The archive SHA-256
  passed and the laptop and desktop image IDs matched at 23:56:33 PST on
  December 3. Image `riscfree-starter-local:candidate-018-f91fb30`, ID
  `sha256:cfe2c9d83a63efa365c95debad1b822db80a513d2cd86e26349f6aafe0b2fb49`.
  Use `bash ~/deldir/riscfree-starter-0.1.8/production-reader.sh <trial-name>`
  for a separate reader workspace and home.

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
- [x] Integrate the fix, version metadata, and isolated hosted image caches
  in source `3ea8c42baa86b0c7d2eecab0dc618ce34d751c9a`. Two exports
  matched byte for byte. The standalone candidate is
  `fe166564c2876012885b75423d7713142c203998`.
- [x] Verify the desktop alpha from `riscfree-starter-local:alpha-017-3ea8c42`
  (accepted 0.1.6 image `sha256:5da7b8eca693…`). Start the container,
  clone into its volume, and run `just verify` from that same container.
  The cache seeded automatically and verification passed in 155.853 s.
  Launch a new trial with
  `bash ~/deldir/riscfree-starter-0.1.7/alpha-reader.sh <trial-name>`.
- [x] Complete guarded laptop and isolated hosted production acceptance.
  The laptop built the image in 1,154.16 s and passed fresh-volume
  acceptance in 974.44 s. Fresh and warm verification took 162 s and 45 s.
  All five hosted candidate workflows passed, including independent
  kernel replay and AMD64 and ARM64 image acceptance.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47238547706) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47238380992) ·
  [Fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47238384960) ·
  [Standalone CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47238551633) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47238389248)
- [x] Verify the production image's desktop transfer. Archive SHA-256
  verification passed and the desktop WSL Containers image ID matched
  the laptop at 17:33:28 PST on December 3. Image
  `riscfree-starter-local:candidate-017-3ea8c42`,
  ID `sha256:c1605ff3eedc9fac3158f11f6ab39792cc39c50ade7031fcd4ee6ae8840add8e`.
  Use `bash ~/deldir/riscfree-starter-0.1.7/production-reader.sh <trial-name>`
  for a separate reader workspace and home.

### 0.1.6: production candidate accepted and available on the desktop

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
- [x] Pass hosted fresh-starter acceptance, standalone Lean and QEMU
  verification, and AMD64 and ARM64 image acceptance on the exact source
  and export.
  [Fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47210617890) ·
  [Standalone CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47210615329) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47210623959)
- [x] Pass normal hosted source verification, including the Rust host,
  QEMU, Lean proof, and linked-ELF checks.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47210609351)
- [x] Pass the full hosted source workflow on the exact candidate, including
  independent Lean kernel replay and the linked-ELF rejection checks.
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47210613129)
- [x] Pass independent laptop fresh-volume acceptance. The guarded retry
  (run `30c05460`) built the image in 4,173.80 s and passed acceptance
  in 1,105.87 s. Fresh and warm verification took 166 s and 46 s.
  ACPI CPUZ peaked at 66.05°C. Production image
  `riscfree-starter-local:candidate-016-4a5f047`, laptop image ID
  `sha256:5da7b8eca69350f969ae2cac3f69b72b8549208e3a7be685e5bed89b5d694968`.
- [x] Transfer the production image to the desktop. The archive SHA-256
  matched and WSL Containers reported the same image ID on both machines
  at 16:19:45 PST. Launch a named reader volume with
  `bash ~/deldir/riscfree-starter-0.1.6/production-reader.sh <trial-name>`.
- [ ] Public 0.1.6 publication is deferred at the owner's request.
- [ ] Record elapsed time from assignment to a usable desktop alpha and
  quantify Lean infrastructure reuse and rebuild cost. The assignment start
  time is not recorded. The candidate source was committed at 13:47:22 PST
  and the alpha's clean `just verify` log completed at 13:50:12 PST, about
  three minutes later. The handoff records reuse of the accepted image's
  cache and a 45.564 s proof build for the four rebuilt modules.

### 0.1.5: published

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
- [x] Pass hosted source verification, full kernel replay, fresh-clone
  acceptance, standalone verification, and candidate AMD64 and ARM64 image
  acceptance.
  [Source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47200092519) ·
  [Full CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47200088898) ·
  [Fresh clone](https://github.com/CarlKCarlK/riscfree/actions/runs/47200093599) ·
  [Starter CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47200267602) ·
  [Image CI](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47200263292)
- [x] Push `v0.1.5` at standalone export `9f7e82d`. Tagged verification
  passed.
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47220323547)
- [x] Publish the tagged multi-architecture image (finished 16:19 PST).
  The owner deprioritized publication on December 3 and asked that it not be
  retried or block later releases; the first run succeeded. ARM64 took 24
  minutes. AMD64 took 94 minutes because its build cache missed and it rebuilt
  all 8,107 Lean infrastructure jobs (see
  [shared image cache contention](#starter-and-ci)).
  Index `ghcr.io/carlkcarlk/riscfree-starter:0.1.5` has digest
  `sha256:2ca74666db45d976c4697ae044b09cee893d9525f30ba01bd5da100e67d53166`
  (checked against the registry; linux/amd64 and linux/arm64).
  `gh attestation verify` confirms that digest, signed by
  `image.yml@refs/tags/v0.1.5` from source `9f7e82d`.
  [Tag images](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47220323784)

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
- [ ] Preserve the desktop transient-service and SSH-heartbeat recovery
  procedure in the local CI runbook. The 0.1.6 retry runs under a desktop
  user service so it survives coding-agent interruption and keeps the
  laptop watchdog supplied with heartbeats. Transfer runs only after a
  successful acceptance exit. The working launcher and retry record are in
  `~/deldir/riscfree-starter-0.1.6/{resume-production.sh,handoff.md}`.
  The first 0.1.6 run (`85d7c82a`) ended at the laptop heartbeat watchdog
  after the desktop launcher stopped; keep its logs for diagnosis. Record
  in the runbook that the build lock must be free before a retry and that
  hosted results continue through the separate monitor service.

### Agent build diagnostics

- [ ] Document that `lake build ... 2>&1 | tail -200` can report exit
  code zero after a failed Lean build. Use `set -o pipefail` or explicitly
  preserve the build exit status. Capture complete logs, display relevant
  excerpts, and report success or failure in background completion messages.
- [ ] Document how to isolate the failing theorem or lemma before repeating
  expensive module builds. Evaluate lightweight diagnostics for deterministic
  heartbeat exhaustion and expensive definitional equality. Investigate
  profiling recipes for expensive elaboration and definitional equality,
  such as the 844-second recursive build failure, and preserve complete
  logs.

## Proof construction improvements

### Faster recursive proof construction

An independent 0.1.6 reader constructed a 54-line recursive counterexample
proof. The first Lean build passed in 54 seconds, as reported by the owner.
Final linked verification was pending at that report. The result suggests
that the 0.1.6 witness helpers addressed much of the earlier proof friction.
Defer further concrete-execution redesign and an experimental redesign alpha
until the verification and reader results have been evaluated. The redesign
items below are deferred research options.

The successful 0.1.5 recursive trial (48 minutes, iterative) exposed
witness-admissibility friction, address arithmetic and no-wrap
normalization problems, syntactic restrictions in `concrete_run`, expensive
reduction of concrete machine states, recursion-depth and heartbeat
exhaustion, and an 844-second failed build with `whnf` and `isDefEq`
timeouts (the latter at 16 million heartbeats). Preserve exact Sail
semantics, kernel checking, linked-image correspondence, and the approved
specifications.

- [ ] Compare the 0.1.6 result with the archived 0.1.5 proof and failed builds
  after the final linked verdict is available.
- [ ] Record the final verdict for the independent 0.1.6 recursive experiment
  and repeat four-222 independently on 0.1.6.
- [ ] Reproduce the recursive example's `whnf` and `isDefEq` failures.
  Profile reduction, elaboration, definitional equality, proof-term size,
  and kernel checking separately. Compare successful and failed build times
  before and after each change.
- [ ] Improve normalization and definitional-equality handling in
  `concrete_run`. Make it accept ordinary definitions and abbreviations for
  synchronized machine states without manual expansion at call sites. Avoid
  repeatedly reducing large machine-state expressions.
- [ ] Investigate named intermediate and endpoint states, compositional
  execution prefixes that do not renormalize the preceding execution, and
  reusable endpoint lemmas for registers, stack pointer, and memory.
- [ ] Make recursive calls, stack-frame allocation, and return addresses
  convenient to express. Investigate reusable prologue and epilogue
  reasoning using kernel-checked execution rather than trusted simulation.
- [ ] Apply the [arithmetic pilot](#arithmetic-and-memory-layout-automation)
  findings where directly helpful, especially no-wrap address normalization.
- [ ] Add representative regression tests, including the original recursive
  implementation and other recursive traces.
- [ ] Avoid simply raising heartbeat and recursion-depth limits; treat such
  increases only as diagnostics.
- [ ] Produce a targeted desktop experimental alpha by incrementally
  patching 0.1.6 and reusing compatible artifacts. Keep worked solutions
  out of independent reader environments. Do not wait for production builds
  or public publication before making the experimental alpha available.

### Kernel-checked symbolic execution research

- [x] Integrate the research alpha at source `e6356266b02afb1442b4ce622c3eda654aac0ef0`,
  standalone export `b0342fc03e089f5ca932c75421381f1890f0b9e8`. The export
  includes the checked symbolic block tactic, its guide, and test-volume
  cleanup. The archived solutions and research fixtures remain in source.
  The 0.1.8 version metadata identifies the base. Public publication is
  deferred.
- [x] Verify the desktop research alpha in a fresh volume. Baseline
  `just verify` passed in 100.908 s. Independent replay of the symbolic
  module and the focused block fixtures passed, and the cleanup helper
  removed that test volume. Start a named, detached reader with
  `bash ~/deldir/riscfree-starter-next-research/research-reader.sh <trial-name>`.
  The launcher reuses that named container and its workspace and home.
- [x] Record CChat's independent 0.1.6 recursive correctness result.
  Commit `f538f3a` proves the exact 40-instruction, 160-byte implementation
  correct against the human-approved 4,128-byte budget for every 128-bit
  input. The 1,631-line Lean proof uses induction on significant bits and
  up to 129 frames. Final `just verify` passed in 31.119 s, and kernel
  replay passed all 50 modules in 244.756 s. One construction build
  exceeded 600 s. The separate 64-byte counterexample is `636f9d7`.
  Both are in `~/riscfree-saved/riscfree-experiments.bundle`.
- [x] Review the initial design and evaluation plan in
  `specs/symbolic-execution-research-spec.md` on the separate
  `symbolic-execution-research` branch (`e366094`). The archive review
  identifies instruction proofs, register and memory bookkeeping, and
  address normalization as the first automation targets. Start with
  kernel-checked basic-block summaries. Assess a symbolic counterpart to
  `concrete_run` and explicit composition for loop and recursion
  invariants. Use held-out routines, count proof construction effort and
  failed builds, and time elaboration and independent kernel replay.
  Preserve exact Sail semantics, approved statements, and the existing
  trust model. Keep this research outside the 0.1.8 release path and review
  the plan before substantial implementation.
- [x] Archive the independent symbolic reader success (`51d2a53` in
  `~/riscfree-saved/popcount128-proof-2026-12-04.bundle`). Its proof of
  the same 4,128-byte contract passed linked verification and replay of
  53 modules. The reader proved 23 arithmetic edges with `symbolic_pure`,
  used its own `Reach` and snapshot renaming, and did not attempt
  `symbolic_run`. The 102-command build log includes 59 failures.
- [x] Approve the [continuation, snapshot-boundary, and immediate-normalization
  design](../docs/symbolic-reader-findings.md#proposed-next-increment-for-design-review)
  in `6c87449`. Keep reflection deferred and the 0.1.8 insertion trials
  held out.
- [x] Reproduce kernel recursion on the stack immediate, an unresolved
  ADDI endpoint, and elaboration recursion during snapshot preservation
  under the pinned toolchain. In the paired immediate probe the failure
  reproduced in 3 of 3 runs and the shared checked bridge passed 3 of 3.
- [x] Validate the continuation prototype on the exact recursive reader.
  Two checked blocks replace 16 of 44 single-edge handoffs. The proof
  passed the unchanged 4,128-byte approval and linked verification, with
  a byte-identical executable and independent replay of all 54 modules.
  [Results and reproduction](https://github.com/CarlKCarlK/riscfree/blob/7aaff0736f48240cf6a0d5430419092965f2e395/experiments/symbolic-execution/continuations/README.md).
- [ ] Review the continuation milestone and measure proof-construction
  effort in a fresh trial before any release integration. Use full
  diagnostics and failed attempts as primary measures.
- [ ] Prioritize kernel-checked symbolic instruction execution automation
  as the next proof-infrastructure research step. In the recursive
  correctness experiment, one Lean elaboration run exceeded 600 s even
  after reporting several errors. Record this elaboration cost separately
  from the mathematical difficulty of induction: the reader was still
  struggling with the mechanical proofs of individual instructions.
  Preserve the complete build log for the symbolic-execution research.
  - Reduce repetitive per-instruction lemmas and snapshot bookkeeping.
  - Automatically expose address bounds, alignment facts, and unchanged
    register fields to arithmetic tactics.
  - Investigate reusable symbolic execution of basic blocks.
  - Support inductive reasoning about loops and recursive calls.
  - Use the recursive popcount correctness experiment as an initial
    case study, with held-out implementations for evaluation.
  - Measure proof size, AI construction time, failed builds,
    elaboration time, and independent kernel replay time.
  - Preserve exact Sail semantics and the existing trust model.
- [x] Integrate Chat 3's symbolic automation (branch
  `symbolic-automation`, commits `6187911` and `173efa4`, cherry-picked as
  `2fe3658` and `f647597` on `starter-cargo-linking`). `symbolic_alu` now
  covers AND, SUB, XORI, and AUIPC through existing checked Sail rules, and
  `symbolic_regs` normalizes register reads through snapshot writes
  (`simp only` with `assumption`/`decide`; no new axioms). The proof guide
  gains a type-checked AND/SUB example. Measured: trace proof bodies 32 to
  7 lines at 1.7 to 2.4 times elaboration; on the published SWAR proof the
  instruction section went from 153 to 129 lines with mixed build and
  replay times; explicit address bridges with `omega` closed all seven
  arithmetic goals, while default `grind` was fragile (4/7 to 0/7 when one
  default rule was removed). Report:
  `experiments/riscfree-symbolic-automation/`; raw logs:
  `~/deldir/riscfree-symbolic-automation/`. Desktop checks: dependent
  modules rebuilt and the guide example type-checked. Not delivered to the
  running reader. Remaining: measure fresh-reader construction effort with
  one held-out proof.
- [ ] Deferred until the independent BoundedVec reader experiment
  finishes: investigate why the reader needed routine-specific pure-step
  helpers and per-instruction lemmas despite the shared symbolic execution
  infrastructure. Determine whether the shared layer lacked a needed
  operation, was hard to find, or was documented too thinly. Identify
  helpers that can be generalized into the shared infrastructure and gaps
  in the proof guide. Analyze only the finished, exported proofs, possibly
  with a separate temporary agent, together with the coverage-boilerplate
  analysis below. Do not inspect the reader's workspace while the
  experiment runs, and do not implement anything before the analysis.

### Arithmetic and memory-layout automation

Planned for 0.1.8 with the independently validated specification review and
approval workflow. Chat 3 ran the
nine-goal pilot on `lean-automation-pilot` using pinned Lean 4.28.0-rc1.
The timings apply to selected obligations with warm cached imports, not
project-wide performance. The report, benchmark, inputs, and rerun
instructions are `experiments/lean-automation/README.md` and its sibling
files, committed in `c3bfcbc` on the
[`post-017-proof-layout` branch](https://github.com/CarlKCarlK/riscfree/tree/post-017-proof-layout)
(worktree `../worktrees/riscfree-post-017-proof-layout`). The raw logs and the CSVs `summary.csv`
and `trials.csv` are in `~/deldir/riscfree-lean-automation-pilot/results/`.

- [x] All 231 successful timed proofs passed independent kernel replay.
  The repository's module checker replayed both generated modules.
- [x] Existing proofs closed all nine goals. Bare `omega`, `lia`,
  `grind`, and `grind only` each closed zero. Targeted `simp only`
  followed by `omega` closed four, and followed by `lia`, `grind`, or
  `grind only` closed three each. Goal-specific `grind` hints closed five.
- [x] Composing existing RawVec slot lemmas shortened `slotFits` from
  three lines to two and reduced both elaboration and replay times.
  For `headerOffset`, `grind [Header.fits]` shortened the proof from
  three lines to one and increased median elaboration from 12.39 ms
  to 360.82 ms. The suggested `grind only` proof from `grind?` took
  173.93 ms and survived removal of the default `BitVec.toNat_add` rule
  that broke the original `grind` proof.
- [x] Direct wrapped-address reasoning reproduced a kernel recursion
  failure after 61.6 s. Bounded subtraction with an explicit no-wrap
  condition elaborated in 19.05 ms and replayed in 14.81 ms.
- [x] Preserve the pilot benchmark and reproduction instructions on the
  development branch. Apply shared no-wrap and compositional layout lemmas
  to RawVec and sorted-map correctness proofs and to unauthorized load and
  store refutations.
- [x] Add and type-check proof-guide examples for targeted `simp only` with
  `omega`, closed `decide`, and `grind?` with an explicit `grind only`
  proof. The guide explains `lia` and local lemma lists. The pilot records
  `cutsat` as the deprecated alias on the pinned Lean version.
- [x] Build the focused modules and replay nine changed modules and
  regressions. Reproduce two identical exports from `c3bfcbc`. The isolated
  starter passed `just verify`, including approval, linked bytes, both
  axiom audits, 18 expected rejections, and QEMU.
- [x] Complete development candidate validation. Local source `just prove`,
  linked counterexample fixtures, Rust and QEMU tests, and standalone
  kernel replay of all 51 modules passed. Hosted Lean/ELF and Rust/QEMU
  jobs passed on the exact `c3bfcbc` revision. Chat 2's 0.1.8 handoff
  identifies this commit.
  [Candidate CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47232969608)
- [x] Integrate the validated `post-017-proof-layout` candidate
  (`c3bfcbc`) in 0.1.8. It shares
  no-wrap frame and array bounds (`Riscfree/RV32/Address.lean`), composes
  layout facts in RawVec, sorted-map, and counterexample contracts, and
  adds examples to the starter proof guide. See
  `~/deldir/riscfree-post-017-proof-layout/handoff.md` for provenance and
  validation logs.
- [ ] Try the guide and lemmas in fresh reader experiments before claiming
  any reduction in proof-construction effort.
- [ ] Investigate `grind` against the current pattern of explicit
  rewriting followed by `omega`, beyond the nine-goal pilot above. Focus on
  bitvector-to-`Nat` conversions, address arithmetic, and symbolic register
  updates. Measure proof length, elaboration time, and independent kernel
  replay time for each approach. Investigate whether a small, carefully
  selected set of `@[grind]` lemmas (for example the shared no-wrap and
  address lemmas) simplifies routine proofs without the fragility the pilot
  saw in default `grind` rule sets; compare against explicit `grind only`
  lists. Use separate benchmarks built from published routines or
  synthetic goals; do not modify the independent reader's active proof.

### Full-domain coverage boilerplate

Deferred: do not implement until the analysis below is done. Full-domain
coverage proofs (`CoversDomain` and the `Nonvacuity` witnesses) need
substantial Lean work that is mostly shared infrastructure, not routine
reasoning. Even the four-instruction BoundedVec constructor needed
substantial proof in three areas:

- concrete layout construction: placing the image, stack, and caller
  regions, and proving their bounds and disjointness;
- allocation separation: the `MachineEntry` clauses for owned allocations,
  which grew with the allocation ownership change;
- register initialization: building the entry register file and proving
  `CallEntry`, `misa`, and argument-register facts.

Work items:

- [ ] After the independent BoundedVec reader experiment finishes, analyze
  its final coverage proofs for reusable abstractions, such as layout
  constructors with built-in separation proofs, register-file builders, and
  extensions of `ConcreteWitness`. Consider assigning the analysis to a
  separate temporary agent that reads only the finished, exported proofs.
  Do not inspect the reader's workspace while the experiment runs.
- [ ] Propose the abstractions for review, with measured line counts
  before and after on the BoundedVec and `popcount128` coverage proofs.
  Keep the trusted base and approval closures unchanged.

### Proof robustness

Both `omega` and `grind` produce kernel-checked proofs. Track soundness,
reproducibility, and sensitivity to unrelated changes as distinct properties.

- [ ] Investigate proof robustness under harmless changes to imports,
  lemma sets, and proof context (Dafny-like verification variability).
  Compare explicit lemma sets with implicit global databases. The pilot's
  `grind?`-derived `grind only` proof survived removal of a default lemma
  that broke the original `grind` proof.
- [ ] Prefer concise, explicit proof construction where practical. Measure
  AI debugging effort alongside elaboration and kernel replay time.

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
- [ ] Replace the partial 0.1.4 accounts with both completed 0.1.5
  counterexamples (four-222 and recursive popcount). Explain the difference
  between discovering a counterexample, proving a modeled execution, and
  obtaining an accepted incorrectness certificate for the linked
  executable. Show that native and QEMU tests passed while verification
  established incorrectness. Note that the recursive trial was iterative,
  not a clean baseline.
- [ ] Distinguish functional correctness from satisfying the full approved
  machine-level contract. Four-222 returns the wrong value; recursive
  popcount exceeds the approved 64-byte stack budget (with recursion
  bounded at 129 simultaneous calls), and its functional correctness was
  not formally proved.
- [ ] Summarize proof reuse and development costs, including unsuccessful
  or incomplete reader trials and human interventions. Preserve those in
  the research record.
- [ ] Briefly explain why riscfree verifies linked machine code. Scope
  claims to the checked executable, coverage, and trusted assumptions.
- [ ] Document trusted assumptions and limits, including the collection
  state after `FULL`, single-call correctness, and ESP32-C3 shim boundary.
- [ ] Align reproducible build and verification commands, timings, and links
  with the starter release and riscfree revisions cited in the article.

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

- [x] Prepare the standalone export-check candidate from the borrowed-storage
  RawVec experiment. Its routines object defined a global Rust swap helper
  that the final linker discarded. Candidate `52c9513` on
  `starter-export-intent` exempts only discarded Rust-mangled globals and
  keeps requiring registration for stable-name exports and retained globals.
  Missing registered entries and undeclared reachable code are rejected.
  The committed standalone export passed `just verify` and the focused
  regressions using the pinned Rust compiler and linker.
  Worktree: `../worktrees/riscfree-starter-export-intent`.
  Test logs: `~/deldir/riscfree-starter-export-intent/`.
- [ ] Review the validated export-check candidate before release integration.

- [x] Stop concurrent releases from overwriting each other's image build cache.
  `image.yml` reads and writes one registry cache per architecture
  (`riscfree-starter-cache:amd64` and `:arm64`, `mode=max`) for every branch
  and tag. On December 3 the 0.1.6 candidate image run wrote that cache while
  the 0.1.5 tag build was running. The 0.1.5 AMD64 tag build log shows the
  cache miss: 5 cached steps against 18 on ARM64, and a full rebuild of all
  8,107 Lean infrastructure jobs (`DecoderNormalForm` 1,010 s), for a
  94-minute job. ARM64 reused its cache and took 24 minutes. The 0.1.6 run
  overwriting the AMD64 cache is the likely cause but not proven. Consider a
  cache ref per release line or per Lean infrastructure input hash, read from
  the previous release's cache as a fallback. The 0.1.7 workflow instead
  writes one ref per exact export revision and architecture and reads the old
  architecture ref during migration. A tag on the accepted export can reuse
  its exact cache. Both hosted architecture jobs imported the legacy
  fallback and wrote their distinct candidate cache manifests. Warm reuse
  of those manifests is not yet measured.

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
- [ ] Investigate decoding-proof scalability for large instruction tables.
  The independent BoundedVec reader's 246-instruction memmove table took
  605 s to build its Sail decoding proof. Consider:
  - independently checked chunks of the table, composed into the full
    decoding fact;
  - parallel elaboration of those chunks as separate Lake modules;
  - reusable decoding certificates, so an unchanged instruction or table
    is not decoded again after an unrelated change;
  - the cost of subsequent kernel replay, measured separately from
    elaboration, so a faster build does not move the cost into replay.

  Schedule this after the current alpha and acceptance work. Consider a
  temporary agent working on a separate benchmark, such as a synthetic
  table or a published routine of similar size, never the reader's table.
  Do not inspect or interfere with the reader's active proof. Preserve
  exact Sail decoding semantics and the trusted base.

  Also investigate a general verified decoder, not only caching proofs
  of individual instruction words: prove parameterized decoding theorems
  that cover every encoding of each supported instruction type (RV32IM,
  uncompressed) under the pinned machine configuration, so agreement with
  Sail is established once and reused for arbitrary future programs.
  - First determine how much exists already: `Riscfree/RV32/Decode.lean`,
    `DecoderNormalForm.lean`, and `DecodeExamples.lean` may already state
    parameterized results for some formats. Record which instruction types
    and fields they cover, and what per-word work programs still need.
  - Compare the general decoder with per-word and chunked decoding on
    incremental cost per instruction, completeness over the supported
    encodings, elaboration time, and kernel replay cost, including the
    one-time cost of the general theorems.
  - Do not expand the trusted base: the decoding theorems must be proved
    against the pinned Sail model and replayed by the kernel, with no new
    axioms, native evaluation, or unchecked tables.
  - Defer implementation until the current acceptance work is complete.

- [x] Implement and independently validate the specification review and
  approval workflow for 0.1.8.
  - Accept a `.lean` file path as an alternative to a Lean module name.
  - Prefer `just approve-statement popcount128`, resolving the specification
    automatically from the routine registry.
  - Provide a review command that shows changes since the last approved
    specification, including changes to the shared machine contract.
  - Preserve explicit human approval and all existing digest and dependency
    checks.
  - Update the starter documentation accordingly.
  - Candidate `e0518b700c7ebcce84e05fe724377c945509ea88` on
    `starter-statement-review` captures the actual working sources at
    approval, including uncommitted edits, and binds its snapshot checksum
    to the Lean approval digest. Missing or inconsistent snapshots show the
    full current contract with no source diff. The historical approval
    digest and verifier checks are unchanged.
  - The disposable export passed the uncommitted-source, shared-contract,
    missing and inconsistent snapshot, and stale-approval regressions.
    Standalone `just verify` passed in 40.222 s with 18 expected rejections.
    Native `just test`, snapshot cleanup on proof reset, and two identical
    committed exports also passed.
    [Candidate source CI](https://github.com/CarlKCarlK/riscfree/actions/runs/47281028289)
  - Chat 2 integrated the candidate alongside Chat 3's arithmetic and
    layout commit `c3bfcbc` onto accepted 0.1.7. See
    `~/deldir/riscfree-statement-review/handoff.md`.
    The shorthand requires a buildable registry. Use an explicit module or
    path during proof development. Older approvals get a source baseline
    when the reviewer next approves them.

## Results recorded after the reorganization

- December 6, 2026: integrated Chat 2's decoding scalability on
  `starter-cargo-linking` (`52fcd19`, `e0bb3fd`, `98191b4`). The drafter
  emits `decode_table_fast`; the 19 maintained tables in `proof/`, the
  starter's `Popcount128`, and three solved experiment variants moved to it
  with unchanged statements (the archived four-routine BoundedVec fixture
  and the decoder's own tests did not). The `RangeInsert` tables now build
  in about 10 s each (formerly 132 to 162 s) and replay in about 4 s
  (formerly about 150 s), so `slowest-replays` lists only
  `DecoderNormalForm` (about 145 s). The exhaustive mnemonic regression
  `encodingsDecode` through the original checked decoder moved to
  `acceptance/FullAcceptance/SupportedDecode.lean`, outside the default
  target and the ordinary axiom audit; `just full-acceptance-decode`
  builds it (165 s), audits it, and replays it (260 s total) in hosted and
  laptop full mode. On the desktop, `just build-proofs`, the source and
  axiom audits, `instruction-agreement`, and kernel replay of all 16
  changed root modules passed. Logs:
  `/mnt/d/riscfree-archive/alphas/alpha-cargo-98191b4/`.
- December 6, 2026: hosted run 47719406923 (`c5a37bf`) failed experiment
  verdicts only on the solved `popcount-recursive-64` counterexample, which
  the allocation ownership migration had missed (its admissible entry gave
  5 of `MachineEntry`'s 7 fields). `4b88712` supplies both allocation
  clauses with `MachineEntry.allocations_of_unowned`, as the default
  starter does. On the desktop, packaged solved recursive-64 and four-222
  are proven incorrect and recursive-4128 passes `just verify`. The laptop
  `all --full` run on `98191b4` was canceled within minutes and restarted
  on `4b88712`.
- December 6, 2026: prepared the third BoundedVec trial environment
  (`riscfree-starter-local:boundedvec-r3-98191b4`, checkout `6a17abd`): the
  second trial's exact Rust source and tests (plus the one-line
  `PANIC_USES_TRAP = false` the shared harness reads) and both approved
  statements, whose digests are unchanged on current infrastructure.
  Differences from the second trial are recorded in
  `/mnt/d/riscfree-archive/experiments/boundedvec-reader-r3-baseline/infrastructure-differences.md`.
  Archived the four-routine fixture at
  `/mnt/d/riscfree-archive/fixtures/bounded-vec-four-routine-4b88712/`.
- December 6, 2026: the owner approved retiring the 14 obsolete or
  superseded proposals listed in the reorganized checklist (RangeInsert
  table splitting, chunked decoding and per-word certificates, the 0.1.6
  patch alpha and fast-alpha procedure, the 0.1.6 recursive evaluation and
  comparison, the 0.1.6 popcount repeats, four-222 source recovery,
  pre-integration reviews of `52c9513` and the continuation milestone, the
  `CallerRegion` ownership finding, the `main` timing port (kept as a
  merge check), decoding scalability and the general decoder, the general
  symbolic-automation priority, parallel-CI documentation, public 0.1.6
  publication, and the second trial's checklist use). The owner also
  decided not to keep a regression only for Pair or two element types.
- December 6, 2026: the `98191b4` full run's starter job failed because
  the fixed-constants regression patch's context still read
  `decode_table`. `080cb6a` rebases it onto `decode_table_fast` (the
  patched target is otherwise unchanged); the regression script passed on
  the alpha (fixed-constant variant verified, incorrect implementation
  rejected). The laptop run on `4b88712` had already ended on a transient
  SSH timeout; laptop and hosted acceptance restarted on `080cb6a`.
