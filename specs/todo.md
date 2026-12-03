<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Medium article: Before publication

The goal is a technical Medium article, not an academic research paper
or a comprehensive verification framework.

This checklist governs project priorities across development sessions.

## Phase 1: Establish and merge the verified baseline

- [x] Strengthen the header-preservation postcondition (H1). The writable header region is now only the length word, and `InsertionPremises.run` states that the data pointer and capacity are preserved.
- [x] Correct the documented dependency revision.
- [x] Document that the conservative scratch-capacity premise (M1) is sufficient but not necessary. Strengthening the theorem is deferred to the OOM work.
- [x] Resolve remaining merge-blocking review findings. The review listed H1, the dependency revision, and M1 as merge-blocking.
- [x] Pass full proof build, kernel replay, and axiom audit. On merged `main` (November 27, 2026): `just prove` passed, and `just kernel-check` replayed all 102 modules.
- [x] Merge `production-api` and repin riscfree. It fast-forwarded the dependency's `main` to `09f0d01`, the revision riscfree already pinned, so no repin was needed.
- [x] Obtain approval and merge `range-insert`.

## Phase 2: Additional verification

- [x] Return OOM status and prove failure semantics. `RangeInsert.Bounded.Unified.Premises.run` covers every path and every map and scratch capacity, including zero, with no capacity premise. It returns `OK` exactly when `Call.capacityOutcome` is `success`, so `FULL` is never spurious, and on both outcomes it proves termination, return, saved registers, and preservation outside the writable regions. Witnesses cover every path and outcome.
- [x] Prove that discarding the set after OOM is safe. After `FULL` the header's data pointer and capacity are unchanged and its length is within capacity.
- [x] Verify zero production overhead from `Infallible`. Optimized x86-64 assembly for the extracted `u32` production adapter matches the trapping version on Rust 1.89 and 1.100.0 after renaming generic symbols.
- [ ] Retire the trapping version's execution proofs (`Correct.lean`, `Theorem.lean`, the extension and fresh runs, and their tables and witnesses), which no longer describe a built binary. This requires moving the shared definitions out of about 45 mixed modules first.
- [ ] Prove correctness over a sequence of successful insertions.
- [x] Connect cardinality to `ncard`. `RangeSetBlaze.cardinality_eq_ncard` proves that every canonical range set's count equals `s.toSet.ncard`. Lean 4.33.1 and 4.28.0-rc1 both passed the build, regression checks, and kernel replay of the new module. The theorem composes with production insertion's cached-length and union guarantees. See [the mathematical proof](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/blob/fe8832a/RangeSetBlaze/Cardinality.lean).
- [ ] Prove compositional stack-space bounds, including the complete range-insertion routine.
- [ ] Prove the firmware shim. Do this after the OOM work, since the calling convention or return-value handling may change. The OOM work kept the seven-instruction shim; only its `jalr` immediate changed, and the linked-byte check now expects the new words.
- [x] Add a negative test for `checkCalls`. `reject-range-insert-callee` checks genuine ELF bytes against a wrong expected callee address and accepts only a call-target rejection; the byte-corruption tests remain.

## Phase 3: Testing and reproducibility

- [x] Pass ESP32-C3 hardware tests on the final implementation. The pre-OOM baseline passed on November 27, 2026, including `Range insertion PASS`. The bounded OOM firmware (commit `06837d2`), including its `FULL` cases, passed on November 28, 2026, with every collection test and `Range insertion PASS`. The firmware built from RangeSetBlaze's shared algorithm at `6a9dbe70` (riscfree commit `0e655a0`) also passed on the board on November 28, 2026, with every collection test and `Range insertion PASS`.
- [x] Integrate with the QEMU harness. `just test-range-insert-exhaustion`
  executes the shared collection and range-insertion cases, including exact-fit
  and zero capacities.
- [x] Pin the Rust toolchain. `rust-toolchain.toml` pins rustc 1.100.0, which built the verified binaries; `just prove` passed with it on November 27, 2026.
- [x] Confirm GitHub Actions runs for the reproducibility feature branch. The
  verification workflow runs host and QEMU tests, `just prove`, and independent
  kernel replay. `just prove` now loads Lake's locked dependency sources before
  scanning the proof sources and elaborating the proofs. On commit `933d978`,
  the cold routine, warm routine, and manual full runs all passed on
  November 28, 2026. The warm proof job took 4 min 51 s (README, Measured
  build resources).
- [x] Add Lean 4.28.0-rc1 to the mathematical repository's CI matrix. The compatibility job uses the same locked Mathlib and transitive dependency revisions as riscfree. Both matrix jobs passed `lake build` and `lake test` on the `lean-ci-cardinality` feature branch ([run](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/actions/runs/46100115283)). The branch was fast-forward merged into the mathematical repository's `main` at `fe8832a`, where both jobs passed again ([run](https://github.com/CarlKCarlK/range-set-blaze-vibe-validation/actions/runs/46101248745)).

## Infrastructure

- [x] Speed up proof builds and axiom audits where there is low-hanging fruit. On November 27, 2026: `just axiom-paths` went from 267 s to 25 s, a rebuild after a change to `Riscfree.RV32.Decode` from 449 s to 286 s, and `just kernel-check` from 236 s to 213 s, with 16 jobs kept as the default. See [build-performance.md](../docs/build-performance.md). Splitting `RangeInsert.DeleteTable` and `RangeInsert.InsertTable` and restructuring the decoder normal form are deferred until after publication.

Improve reusable proof infrastructure only as needed by the approved work.

## Article preparation

- [ ] Measure machine-code size and instruction counts.
- [ ] Report provable maximum stack usage.
- [ ] Summarize proof reuse and development costs.
- [ ] Describe AI successes, failures, and human interventions.
- [ ] Document trusted assumptions and verification limitations.
- [ ] Provide reproducible build and verification commands.

## Scope and workflow rules

- This section governs priorities and supersedes conflicting requirements elsewhere in this document.
- Complete Phase 1 before undertaking Phase 2.
- Do not expand the project without approval.
- Existing TODO items outside this list are deferred until after publication.
- In particular, defer arbitrary-backend correctness, range removal, and general-purpose proof automation.
- Preserve the existing bounded-backend OOM specification: no rollback, transactional semantics, or preliminary capacity checks.
- Mark items complete only after verifying their completion.
- Record significant results, measurements, and lessons as the work progresses, rather than reconstructing them during article preparation.
- Keep this checklist current across agents and development sessions.
- This is a project-wide plan, not an assignment to complete in a single session.


- [x] Cover all legitimate collection and scratch capacities, including
      zero, and prove that OOM is never returned spuriously. Done for range
      insertion by `RangeInsert.Bounded.Unified.Premises.run`, merged at `1fa2862`.
- [x] Establish the validity of all memory accesses, including reads,
      on both successful and failed executions. Done for range insertion:
      both outcomes are complete Sail runs whose every load and store is
      justified by a readable or writable premise.

---

# Detailed specifications, project history, and deferred work

# Plan: from RawVec to RangeSetBlaze

The processor infrastructure is now strong enough to build on: Sail fetch
derived from `CodeImage`, machine-checked nonvacuity, axiom-path checks, and a
verified calling shim (see `docs/rawvec-assurance.md`). The next work returns
to data structures. Do not improve the processor infrastructure unless an
application below needs it. When one does, add the general lemma under
`proof/Riscfree/RV32/` rather than a workaround in the application.

## 1. Insertion into `RawVec<Pair>`

Status: proved (`proof/RawVec/PairInsert.lean`); the cost is recorded in
`docs/rawvec-pair-cost.md`. The extended demo passed on the board on
November 26, 2026 (`research/vec-ffi/README.md`).

Verify `raw_vec_pair_insert`, the same generic `RawVec<T>::insert` in
`research/vec-ffi/linked/raw_vec.rs` with `T = Pair` (two `u32` words, 8 bytes).
The research report predicts the differences: `<< 3` instead of `<< 2` and one
extra load/store pair per moved element.

- Link it into the ESP32-C3 demo the way `raw_vec_u32_insert` is linked, and
  extend the board test and `just prove`'s ELF check to it.
- Follow the `AGENTS.md` rule: add a nonvacuity file covering all five paths.
- Reuse the u32 proof as far as practical. Where the u32 proof hard-codes the
  element size, factor out the size-independent parts (`Call`, the header
  checks, the copy-loop invariant, `unchanged`, the nonvacuity model) so that
  both proofs instantiate them.

**Measure the cost.** This item tests whether the workflow is practical. Record
in the commit message or a short note in `docs/`:

- the new lines of proof specific to the pair routine, the lines reused or
  generalized from the u32 proof, and any new `proof/Riscfree/` lemmas;
- elaboration time and peak memory for the new modules;
- what still had to be written by hand per instruction or per routine, and
  what could become generic (for example generated step lemmas).

## 2. Vector removal

Status: proved for `u32` and `Pair` (`proof/RawVec/U32Remove.lean`,
`proof/RawVec/PairRemove.lean`) on the shared layer `proof/RawVec/Remove.lean`,
with nonvacuity on every path, and passed on the board and under a scratch copy
of the QEMU harness. The routine returns a status, not the removed element.
The cost is recorded in `docs/rawvec-remove-cost.md`.

- When the QEMU harness (branch `emulator-research`) reaches `main`, add
  `src/cases/raw_vec_remove.rs` to it, calling the two routines directly.

## 3. Minimal ordered map with linear search

Status: both bounds, insertion, and removal have Sail proofs and concrete
nonvacuity witnesses, merged into `main`. See
[the sorted-map proof and cost notes](../docs/sorted-map.md).

Implement and verify the smallest ordered-map operations that RangeSetBlaze's
insertion needs, over the bounded pair vector, using linear search: lower-bound
lookup, insert, and remove. Keys are strictly increasing and unique. Keep the
`OrderedMap` experiment in range-set-blaze-vibe-validation as a test oracle,
not as the machine-code interface (see `research/vec-ffi/REPORT.md`).

## 4. Connect to the RangeSetBlaze insertion algorithm

Status: proved and merged into `main` on November 27, 2026. See
`docs/range-insert.md`. `InsertionPremises.run` in
`proof/RangeInsert/Theorem.lean` covers the empty, contained, extension, and
fresh paths. It gives the exact instruction count, the ABI return, and
preservation of registers and memory outside the writable regions. It also
proves that the stored map and cache represent the production model
`internalAddProduction`, whose result is the union with its cardinality
cached. Nonvacuity witnesses exercise every successful branch.

Connect these operations to RangeSetBlaze's actual insertion algorithm
(`internal_add2` and `delete_extra`) and to its existing abstract Lean proof.
`research/vec-ffi/REPORT.md` already lists what bounded storage forces:
capacity exhaustion before the deletion pass, failure that leaves the
collection unchanged, and the byte-size and overflow premises.

The ESP32-C3 firmware test passed on the board on November 27, 2026,
including `Range insertion PASS`. The firmware shim's formal proof remains
open (Phase 2, after the OOM work).

## Deferred infrastructure

Do these only when an application above needs them:

- Give the popcount proofs a machine-mode corollary through
  `Platform.ofCodeImage`, with nonvacuity.
- Prove the converse of `Environment.ofMachine` (inverting Sail's `mem_read`),
  so the machine-mode theorem provably covers every case the original covers.
- Cover the shim's final `ret` to a halfword-aligned caller. This needs a Sail
  configuration with Zca and, in turn, a verified compressed caller.
- Make the shim proof independent of link layout. The shims are now linked
  next to the routines, so only a change to the shims or routines moves the
  `auipc`/`jalr` words and `routineOffset`. A proof parameterized by the
  offset would remove even that update.
- Prove the pair routine's calling shim, ideally by making `Shim.lean`
  generic over the routine it calls. The two removal shims would follow from
  the same generic proof.
- Share the call record, `Header`, and slot arithmetic between
  `RawVec/Insert.lean` and `RawVec/Remove.lean` (about 60 duplicated lines).
  This would change the insertion theorems' statements, so do it together with
  an update of `Compatibility.lean`.

## Deferred build-time work

Measured on the 32-thread development machine with everything built:
`just prove` took about 78 s before the removal proofs (axiom audit 18 s,
`axiom-paths` 47 s, linked-byte checks 8 s) and about 110 s with them. A clean build of the project's proofs takes about
1,116 s, of which `DecoderNormalForm` takes 949 s.

- Split each future routine's step lemmas into several independent modules
  that Lake can elaborate in parallel, as a convention for new routines. Today
  `RawVec/PairInsert/Instructions.lean` takes 75 s, and every edit to it or to
  a module it imports pays that cost. Leave the existing proofs as they are
  unless they are edited heavily.
- Speed up `just axiom-paths` (47 s), now the largest part of `just prove`. Done on November 27, 2026: it had grown to 267 s and now takes 25 s ([build-performance.md](../docs/build-performance.md)).
- Split `RangeInsert.DeleteTable` (162 s) and `RangeInsert.InsertTable` (132 s) into modules that Lake can elaborate in parallel. Deferred until after publication.
- Remove `--reference` from `scripts/AxiomAudit.lean` once the module-by-module
  selection has agreed with it through a few more proof additions.
- Consider a separate fast `just check` for proof development if `just prove`
  becomes slow again.
- Speed up the decoder normal form (949 s). It runs only on rare rebuilds. Its replay (about 210 s) is also the floor on `just kernel-check`. Deferred until after publication.

### Compositional stack-space bounds

- Prove the maximum additional stack space required by each verified machine-code routine, as a constant or a function of its inputs.
- Compose stack-space bounds across ordinary calls, sequential calls, and tail calls without reproving callees.
- Prove that execution never accesses stack memory outside the permitted region and restores the stack pointer on return.
- Establish a sufficient stack-space bound for the complete RangeSetBlaze insertion algorithm.
- Prefer statically proved bounds over runtime stack-overflow checks. Document insufficient stack space as outside the correctness theorem's premises.

The current sorted-map removal routine requires 16 additional bytes, independent of map size.
The range-insertion helper's nested calls use at most 112 bytes for the uncompressed routines.

### Backend-independent algorithm correctness

- Specify the mathematical contracts of the collection traits, including ordered lookup, lazy traversal, insertion, removal, and capacity exhaustion.
- Prove that the shared RangeSetBlaze insertion algorithm is correct for any backend satisfying these contracts.
- Establish that the verified bounded sorted-map backend satisfies the contracts.
- Investigate how to establish that the production `BTreeMap` and `Vec` backend satisfies the same contracts.
- Distinguish backend-independent algorithm correctness from the machine-code correctness of a particular compiled instantiation.

Explore whether this approach generalizes to other existing Rust algorithms through the substitution of simpler, verification-friendly collection backends.

### range-set-blaze-vibe-validation

- Leave its `python` branch alone for now. Later, review whether its work should be merged. It is another example of the value of having a single mathematical proof library serving multiple implementations.
- Its `main` (merged at `fe8832a`) adds Lean 4.28.0-rc1 alongside the default Lean 4.33.1 job. Both jobs verify the same proof sources.
- [x] Update riscfree's dependency pin (`lakefile.toml` and `lake-manifest.json`) from `09f0d01` to `fe8832a`, so riscfree can use `RangeSetBlaze.cardinality_eq_ncard`. Done after the OOM work merged (November 28, 2026). On merged `main`, `just prove` passed (including the axiom audit, all 16 axiom-path checks, linked bytes, and every negative test), `just kernel-check` replayed all 138 modules, and the host and QEMU range-insertion tests passed.

### Proof automation

- Consider incorporating a generalized version of the instruction-lemma generator into riscfree. It currently lives in `~/deldir/riscfree-range-insert/generate_delete_extra_steps.py`. Generating 111 instruction proofs with only one systematic correction is strong evidence that this machinery could be reusable. The generated proofs still pass through Lean's kernel, so we need not trust the generator for logical correctness, but we still inspect what its theorems state.
- Automate proofs of conventional function prologues and epilogues. Compiler-generated stack management is highly mechanical. Ideally, a future riscfree tool could recognize these instruction sequences and automatically generate their frame contracts and proofs. This would complement the instruction-lemma generator.

### Bounded-backend failure

- [x] **Return OOM status from the bounded range-insertion backend.** Merged at `1fa2862`; see the Phase 2 checklist and `docs/range-insert.md`. After completing the current machine-code proof, change the generic collection interface to propagate allocation failures via `Result`, preferably with an associated error type. The production `BTreeMap`/`Vec` backend uses `Infallible` and retains its existing allocation-failure behavior. The bounded RISC-V backend returns an OOM status instead of trapping when either the map or the deletion-key buffer runs out of capacity.
  - On success, retain the existing correctness guarantees.
  - On OOM, guarantee memory safety, stack restoration, and preservation of unrelated memory. The caller must discard the set; its contents, canonical representation, and cached cardinality need not remain valid.
  - Do not introduce rollback, transactional semantics, or preliminary capacity checks.
  - Verify that monomorphization and inlining eliminate the OOM return paths in production, with no runtime overhead.
  - Update the machine-code proofs and tests to cover both successful execution and OOM returns.

Consider tracking all 31 writable integer registers in a common snapshot structure for future projects, provided doing so doesn't substantially increase Lean's elaboration costs.

OOM Spec addition:
- Cover all valid map and scratch-buffer capacities, including zero.
- Remove sufficient-capacity premises from the top-level theorem.
- Prove that insertion succeeds whenever the actual intermediate
  storage requirements are met and returns OOM otherwise.
- Do not permit spurious OOM returns.

- [x] Integrate the shared, fallible insertion algorithm and production
      collection adapters into RangeSetBlaze itself. Have riscfree
      compile the same algorithm source. Preserve RangeSetBlaze's
      public API, MSRV, behavior, and performance. RangeSetBlaze merged
      `6a9dbe70` into `main` at `452a3e53`; riscfree compiles that file
      from the pinned revision. All 10 RangeSetBlaze CI jobs passed,
      including MSRV 1.89. A first medium mixed `i64` timing on Rust 1.89
      was 13.3% slower, but paired reruns on fixed cores measured −1.5%
      and +2.6%, so no consistent regression.

- [ ] Investigate seeding GitHub CI caches with locally compiled Lean
  artifacts to avoid hour-long cold builds. Test portability between WSL
  and GitHub-hosted Linux runners, including Lake's dependency traces.
  Consider versioned GitHub release assets as a fallback cache source.
  Preserve cache invalidation, source correspondence, and manual full
  verification from a clean checkout.

  No restart. A higher thread count wouldn't speed up what's left.

Nearly done: Lake has finished 8,074 of 8,187 build jobs.
Two files are the bottleneck: only two Lean processes are running, RangeInsert/Bounded/InsertTable and RangeInsert/Bounded/DeleteTable. They're among the slowest modules in the repository, and everything still left waits on them.
The thread cap isn't binding: each process is using about one core, although LEAN_NUM_THREADS=2 would let it use two. A vmstat sample shows 6% of the 32 CPUs busy, and the load average is 2.0. So these files are limited by their sequential work, not by the cap. Raising it would just leave more cores idle.
A restart would cost time: Lake keeps every finished module, so a restart wouldn't lose the 8,074 completed jobs. But it would throw away the two files' 2 to 2.5 minutes of progress, and those are the only things running.
Memory is fine: each process holds about 7.7 GB. 81 GiB is still available, and swap use is 0 with no swap activity.
The thread cap would matter during the wide middle of a cold build, when many modules are ready at once. That phase is over.

Since you want verification finished quickly, I plan one addition: when just prove finishes, I'll run just kernel-check 16 on the laptop. That's the independent kernel replay from the "full" CI mode. With 16 workers it took about 4 minutes on your desktop, where memory peaked 17 GiB above idle, well within the laptop's RAM. I'll watch memory and swap while it runs. Tell me if you'd rather stop after just prove.

## riscfree-starter (branch `starter-export`)

- [ ] Change the default `popcount128` to a `u8` accumulator and keep the
  approved digest `f08c29f3…8e52`. The edits are in the worktree; the
  behavioral experiments are running in the WSL dev copy. Commit and push
  after they pass.
- [ ] Add `just reset-experiment` (with `just mark-baseline`): a Git-based,
  human-only reset to the installed, verified baseline that keeps `.lake`,
  `target/`, the home volume, and editor and agent settings. Document it in
  the README, recommend a new AI conversation per experiment, test a reset
  followed by `just verify` with no new approval, and give the owner steps
  to set the baseline in `riscfree-starter-next` (do not modify that
  container).
- [ ] **Priority (2026-12-01):** close the CANARY stack loophole in the
  approved `popcount128` statement. Proposal: `specs/stack-budget-spec.md` on
  `starter-export`; waiting for owner review. Do not publish the current
  statement as the final starter specification.
- [ ] Deferred: the rustfmt/Clippy/reset image (built and tested locally as
  `riscfree-starter-local:reset-rustfmt`) and its publication.
- [ ] Deferred (owner chose no result reuse): one compiled checker that
  imports the environment once and runs the digest, nonvacuity, and both
  axiom audits; digest hashing without the Python pipe. Measured floor about
  18–20 s for an unchanged run (the axiom audit alone is about 11 s). Done:
  skipping the duplicate Mathlib rehash (`9db8a6a`).
- [ ] Speed up repeated `just verify` runs, aiming for a few seconds or
  less when nothing changed. First measure each stage and component (the
  pause after `PASS RV32IM harness build`: statement digest, linked bytes,
  self-tests, axiom audits; Lean startup, imports, script elaboration;
  `lake build --rehash`) for unchanged, Rust-only, proof-only, and
  specification changes. Report the measurements before any architectural
  change. Never reuse stale results for changed code or specifications, and
  keep a way to force every check.
- [ ] Add the `rustfmt` component of the pinned Rust toolchain to the
  starter container image, and check that it is available in the image
  acceptance tests (found missing by Chat 3).


### Automate concrete execution proofs

Develop a reusable Lean tactic or proof generator that constructs kernel-checked proofs of concrete Sail execution traces and prefixes.

The recursive `popcount128` counterexample required hundreds of lines of repetitive instruction-by-instruction reasoning to establish a 57-instruction execution prefix.

Given an initial machine state and an instruction count, automate register updates, memory updates, instruction decoding, branch decisions, and trace construction.

This could substantially reduce AI proof-construction time and simplify counterexamples involving incorrect results, unauthorized memory accesses, and excessive stack usage.

Do not introduce new trusted axioms or rely on unverified simulation results. The Lean kernel must check the resulting proof.

### Avoid rebuilding Lean infrastructure when the starter version changes

The starter Dockerfile copies `lakefile.toml` before building the Lean infrastructure. Consequently, a version bump invalidates the expensive infrastructure layer even when the dependency pins and infrastructure sources are unchanged.

During the 0.1.3 → 0.1.4 local build, this caused unnecessary recompilation, including `DecoderNormalForm.lean`, which takes approximately 24 minutes on a single core.

Separate version-dependent package metadata from infrastructure build inputs so that Docker and WSL Containers can reuse compiled infrastructure layers across releases.

Preserve cache invalidation when relevant sources, dependencies, toolchains, or build settings change. Verify correctness and measure incremental build times before and after the change.