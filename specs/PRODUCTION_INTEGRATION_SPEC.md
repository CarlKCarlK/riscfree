<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Share RangeSetBlaze insertion with riscfree

Move the generic baseline insertion algorithm into RangeSetBlaze. Have riscfree compile that private module from a pinned production revision. Production continues to use its `BTreeMap` and `Vec` adapter, and riscfree continues to use its bounded sorted map and RawVec adapter. The nightly cursor implementation and RangeMapBlaze insertion have separate control flow and stay outside this integration.

## Source baseline

The production comparison baseline is the released RangeSetBlaze v0.8.0 source at `2d96087a6d2d4cedb07031a75b33cc5eef5b24aa`, also the local `origin/main` during this investigation. The local `gpu-on-simd` checkout is at `6ae67451fc57f7b0c91692ff17c4d53b284dbec7`, the original extraction point. Its baseline insertion body still follows the same path. Compare again against the current production merge base when implementing. [Released insertion source](https://github.com/CarlKCarlK/range-set-blaze/blob/2d96087a6d2d4cedb07031a75b33cc5eef5b24aa/src/set.rs#L836) · [Original extraction](../docs/range-insert.md)

The production caller extracts range bounds and computes the existing boolean return from the cached length. Baseline insertion rejects backward ranges, uses an inclusive predecessor lookup, and either returns for containment, extends the predecessor in place, or inserts a fresh entry. Keep these details of the forward pass:

1. Borrow the selected entry and walk the suffix lazily. Compare successors against the **original** insertion end. Short-circuit before incrementing a maximum endpoint.
2. For each absorbed successor, update the candidate end, subtract the successor's cardinality, then record its key. Stop at the first gap or failed scratch append.
3. Adjust the cached cardinality before updating the selected end. Release the suffix borrow and remove the collected keys in ascending order.
4. For a fresh entry, insert first and add the incoming cardinality after the removal pass. For predecessor extension, add its initial extension cardinality and update its end before the pass.

These orders determine the required capacities and the mutation prefix on `FULL`. On the production side they also determine when the first scratch allocation can happen. Preserve the checked and unchecked successor operations as written, including their short-circuit guards.

## Traits and adapters

Use RangeSetBlaze's existing public `Integer` in the production module. It supplies the four operations already used by the extraction and calls the existing associated type `SafeLen`. Keep the public trait, implementors and re-export intact. In the shared module, import `crate::Integer`. Bind it to the same public trait in the first riscfree integration candidate through a pinned Cargo build. The isolated RV32 probe below established that the released trait can be used directly without adding machine calls. If that adds costly or unverified calls or a disproportionate dependency on the production workspace, keep a local private `Integer` contract with a single `u32` implementation in the riscfree adapter. That fallback duplicates the four-operation interface and its unsigned arithmetic, with an explicit equivalence check against the production `u32` methods. Both routes compile the same algorithm file. [RangeSetBlaze Integer](https://github.com/CarlKCarlK/range-set-blaze/blob/2d96087a6d2d4cedb07031a75b33cc5eef5b24aa/src/integer.rs#L25)

The extraction's `'static` bound is stronger than the public trait's. Use a borrow-specific lifetime on the mutable suffix iterator, with `T: 'map` for the returned references. A standalone Rust 1.89 compiler probe accepted this signature and its `BTreeMap` implementation. Keep return-position `impl Iterator` with shared keys and mutable values. The first yielded value must remain borrowable during traversal of later entries. Static dispatch also lets the bounded backend use a live-slice iterator and the production backend use the existing B-tree iterator without boxing.

| OrderedMap method | Proposed contract and relationship to BTreeMap |
| --- | --- |
| `predecessor_mut(key: T)` | Return the greatest key at or below `key`, with its mutable value. Keep the specialized operation. Production uses `range_mut(..=key).next_back()` (equivalent to the current reverse iterator followed by `next`). Bounded uses upper bound and one slot borrow. `get_mut` has exact-match semantics. |
| `suffix_mut(key: T)` | Yield the inclusive suffix in ascending order, lazily. Production uses `range_mut(key..)`. Keep the narrower contract so bounded search requires one lower-bound call and has no arbitrary-bound or reverse-iteration machinery. |
| `insert_new(key: T, value: T) -> Result<(), Error>` | Requires an absent key. Production calls `BTreeMap::insert` once, keeps the existing debug assertion for unexpected replacement, and returns `Ok(())`. The bounded primitive can report replacement, full capacity, or invalid state. Preserve the adapter's existing status handling. `BTreeMap::try_insert` models an occupied key and is nightly-only. |
| `remove(&T)` | Match the standard borrowed-key convention if object and production checks pass. Retain unit return and the precondition that the recorded key exists. Production discards the old value. The bounded primitive returns a status and does not return the removed endpoint. Keep the current by-value key if the signature change creates proof or performance work without a corresponding benefit. |

[BTreeMap API](https://doc.rust-lang.org/alloc/collections/btree_map/struct.BTreeMap.html)

Keep the associated errors and `DeletionKeys` private. Production uses `Infallible` for both collections and `let Ok(()) = …` at the call boundary. Keep the original invariant panic and message for production even when targeting RV32. Give the bounded adapter its own fatal invariant handling, since its current `unimp` avoids a panic dependency and is part of the checked object. A monomorphized diverging hook for the impossible missing-selected-entry case is one option. Inspect the emitted cold paths before settling on its shape. Preserve the existing cfg selection and baseline differential tests.

## Deferred deletion-key buffer

Use a monomorphized `make_deletion_keys: impl FnOnce() -> Keys` with
`Keys: DeletionKeys<T, Error = Error>`. Pass `Vec::new` as a function item
in RangeSetBlaze and `move || BoundedKeys::new(scratch)` in riscfree.
Use a normal `#[inline]` hint on the shared insertion entry point.
The caller passes the function item or closure directly, so dispatch is
static. The production function item carries no payload.

Forward the factory to the deletion helper along the two mutating paths.
Call it once, when the helper has obtained the selected entry and is about
to scan successors. Keep the debug assertion that the newly created buffer is empty at the
point of use. An empty range, a contained range and a failed fresh map
insert all return without creating a buffer. A mutating insertion with no
absorbed successor can create an empty buffer in the helper. `Vec::new`
allocates no heap storage, and the bounded constructor initializes only a
header for caller-provided storage.

Retain the explicit lazy loop. Each accepted successor updates the
candidate end and cached length before the fallible push. A failed push
returns immediately, leaving the existing discard-on-`FULL` contract in
place. The fresh path still inserts before scanning and deletes only after
collecting the keys. An instrumented standalone check of the shared source
passed for backward and contained inputs, fresh map exhaustion before the
factory call, scratch exhaustion after a successful push, and ordered
removal on success.

The factory runs at the start of the successor scan. Experiments that
waited for the first accepted key improved some short cases and slowed
several small merges. Keep the scan-entry factory and explicit pushes
to avoid that trade-off and the extra control flow. Keep the existing
by-value endpoints.

## Source and package layout

Place the sole authoritative algorithm under RangeSetBlaze `src/` as a private module, with distinct adapter files. The normal crate and packaged source compile the file locally. A regular production build needs no Git checkout, build script, or new dependency for this change. riscfree records the production repository, full revision and algorithm path, then obtains the file from that Git object at explicit setup time. Start with a Git submodule pinned by gitlink or an equivalent explicit locked fetch. Build from a materialized immutable blob or validate the staged file against the pinned blob before compilation. Use a tracked pin and avoid silently using a sibling working tree or fetching in `build.rs`.

Resolve the module from the existing shared object builder so both firmware and QEMU use the same compiler invocation. Preserve the module name `range_insert_algorithm` and entry ABI. Use a module path when practical, or stage the file in `OUT_DIR` and include it with a compile-time path. Include-compatible sources can use ordinary header comments. Register the pin, source and any path overrides as build inputs, and share resolution with the host test. A local override for development must form a distinct, explicit input. Prove builds must check the pinned revision. Keep the setup compatible with reproducibility and CI work, using coordination at integration time.

| Alternative | Trade-off |
| --- | --- |
| Pin source and use a private module with Cargo-provided `Integer` | Reuses the exact trait without exporting the algorithm or moving the public trait. Use a small locked Cargo driver with default features disabled and an explicit object output. Keep the dependency and object optimization levels used in the RV32 probes. Build the trait and take the algorithm file from the same checked-out production revision. The resulting standalone object goes to the existing firmware and QEMU links. |
| Pin source and use a private bounded `u32` implementation | Keeps the direct `no_std` object build dependency-free and small. Production still uses the real trait. Audit the single arithmetic implementation against production and keep the machine arithmetic proof. |
| Depend on a new published internal core crate | Standard Cargo reuse, including from packaged production, but adds a crate release and dependency. Moving the entire `Integer` trait there would require resolving its dependencies and production-type-returning methods (feature-gated `from_slice` in v0.8.0, `from_slice` and `from_slices` on the inspected development branch). A narrower core trait reintroduces an adapter. |
| Expose the algorithm or adapters from the main crate | Cargo dependency could carry everything, but requires cross-crate visibility and an internal API made public. Adds production release and target coupling. |
| Use a registry archive as the riscfree source | Also viable after publication. Pin an exact version and checksum and extract the module at setup. Useful for checking the published artifact. The Git pin can be checked before a production release. |
| Commit a synchronized copy, rely on a sibling path, or add a Git dependency to published RangeSetBlaze | A copy requires synchronization enforcement, a local path makes clean setups depend on workspace layout, and a production Git-only dependency conflicts with crates.io packaging. |

Confirm with `cargo package --list` and a package build that the production module is included and the packaged crate builds independently. [Cargo dependency rules](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html) · [Cargo packaging checks](https://doc.rust-lang.org/cargo/commands/cargo-package.html)

## Production compatibility and code generation

The same shared factory source was compiled in disposable copies of the
released v0.8.0 library and the bounded backend. On x86-64, both `u32`
wrapper bodies returned to 16 assembly instructions on Rust 1.89 and
1.100.0, down from 20 with an eager buffer. Their instruction sequences
still differ from the release. The emitted insertion helpers returned
`void` with `Infallible`. The plain factory removed the eager `Vec` header
setup. Adding the shared entry's `#[inline]` hint improved timings in the
downstream benchmark context, with the same assembly instruction counts
for the four separately compiled wrappers and the same RV32 object as
the plain factory.

The original exploratory run measured a 32-range `char` merge at 505.47
versus 534.12 ns and a four-range `u128` fresh insertion at 39.01 versus
42.05 ns on Rust 1.100.0. The follow-up replayed the original benchmark
source with 20 paired process samples per compiler. It also used 24
paired samples on each of two separate physical cores in a focused
downstream benchmark with both a direct call site and a separate caller
marked `#[inline(never)]`. Each candidate had its own adjacent release
sample, with release-first and candidate-first orders alternating. The
reported changes are medians of per-pair changes. The broad run used
nine pairs per variant and compiler, with `u32`, `i64`, `char`, and
`u128`, one to 256 starting ranges, five insertion paths, and both
caller shapes.

| Workload and compiler | Replay of original harness | Focused benchmark across both cores and caller shapes |
| --- | ---: | ---: |
| `char`, 32 ranges, merge, Rust 1.89 | −2.6% | −6.0% to −5.0% |
| `char`, 32 ranges, merge, Rust 1.100.0 | −12.1% | −12.5% to −10.8% |
| `u128`, four ranges, fresh, Rust 1.89 | +9.2% | +2.9% to +17.6% |
| `u128`, four ranges, fresh, Rust 1.100.0 | −3.2% | −5.5% to −3.1% |

Positive numbers indicate slower insertion. The original `char` merge
slowdown did not reproduce. The `u128` fresh slowdown reproduced on the
MSRV, where its direction held in both caller shapes. The two signs on
different toolchains and the spread between callers matter when choosing
an implementation. The broad matrix also found repeatable slowdowns on
Rust 1.100.0 for four-range `u32` fresh (+8% to +12%) and adjacent (+8%
to +14%) insertions in the replay and broad runs. The broad `i64`
four-range fresh and adjacent cases were about 6–7% slower. The noisier
256-range timings warrant a controlled rerun before drawing conclusions.

### Reachable code and formulation experiments

- The `char` merge performed one allocation and three reallocations in
  every probe, with 240 bytes requested across those calls. On Rust
  1.100.0, the release's deletion helper called an out-of-line
  `MapWhile::next` and used the collector's reserve path. The explicit
  push version inlined the lazy traversal into its helper and called
  `RawVec::grow_one` when needed. Restoring the lazy `Vec::collect` form
  also restored the collector helpers and reduced the gain in the paired
  benchmark. The traversal and growth code are plausible explanations
  for the timing difference.
- The four-range `u128` fresh case allocated zero bytes in both builds
  and hit the first gap without recording a deletion key. The
  out-of-line Rust 1.89 `internal_add2` reserved 248 bytes of local stack
  with the factory versus 200 in the release, and the B-tree insertion
  and deletion scan used different register and call layouts. Passing
  the original range by reference just to the fresh helper left the
  larger local frame and kept a repeatable slowdown. Forcing that helper
  inline moved the map insertion to a separate adapter call and reduced
  the focused Rust 1.89 penalty, while worsening several short paths on
  Rust 1.100.0. The evidence points to B-tree and scan code generation
  rather than factory dispatch or error handling. The effect of
  individual spills or branches remains unmeasured.
- A shared fresh branch eliminated a duplicate call site and helped
  `u128` fresh insertion on Rust 1.100.0. It left the MSRV slowdown,
  increased the generated `ranges_insert` body size, and worsened
  small `u32` adjacency. Extra inline hints on the collection adapter
  or deletion scan also left regressions. Keep the normal inline hint
  at the shared entry and avoid forcing hot helpers inline for an
  improvement on one compiler.

### Mixed and large insertion workloads

The final run compared the selected factory and unmodified RangeSetBlaze
v0.8.0 through the public `insert` and `ranges_insert` methods. Both builds
used the default features and release profile on an AMD Ryzen 9 7950X.
For each compiler, the benchmark used 16 interleaved release/candidate
process pairs on each of two physical cores, alternating the order within
each pair. It cycled three deterministic input seeds and reported the
median of each process's five insertion-only samples. Setup and cloning
were outside the timed interval. Change counts and final range counts were
asserted, and every pair had identical fingerprints of canonical endpoints
and cached cardinality.

- Mixed updates started with 768 or 49,152 ranges and exercised contained
  points and ranges, fresh points, adjacency, merges, and backward ranges.
  Updates were shuffled and applied to a growing or shrinking set.
- Ordered and shuffled ingestion started empty and grew to 16,384 ranges
  over 53,248 operations, mixing fresh points, adjacent ranges, and duplicate
  points.
- Coalescing started with 16,384 singleton ranges. Each of 512 updates
  combined a local group of 32 ranges.

The table reports the median paired percent change in time per insertion.
Negative values mean lower insertion time.

| Rust | Type | Mixed, 768 | Mixed, 49,152 | Ordered ingestion | Shuffled ingestion | Coalescing |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1.89 | `u32` | −16.4% | −1.6% | −4.0% | −2.8% | −1.8% |
| 1.89 | `i64` | −17.3% | −1.0% | −1.8% | −1.8% | −4.7% |
| 1.89 | `char` | −4.8% | −2.0% | −0.9% | −3.6% | +1.8% |
| 1.89 | `u128` | −2.6% | −0.6% | +1.0% | −0.2% | −0.8% |
| 1.100.0 | `u32` | +4.2% | −0.1% | −3.6% | −1.1% | −0.6% |
| 1.100.0 | `i64` | −6.1% | −1.5% | −2.2% | −1.6% | +3.4% |
| 1.100.0 | `char` | −10.0% | −3.1% | −6.0% | −2.5% | −4.6% |
| 1.100.0 | `u128` | −3.9% | −1.8% | −2.8% | −2.3% | −7.4% |

Both cores showed the same direction for the medium `u32` mixed slowdown
on Rust 1.100.0, with medians of +4.9% and +2.2%. These short streams had
more timing spread than the larger workloads. The `i64` coalescing
slowdown on Rust 1.100.0 also held on both cores (+3.7% and +2.7%).
Those are workload-level trade-offs. On this host, large mixed updates
were near parity or faster for every tested type, and all ingestion cases
except Rust 1.89 ordered `u128` improved or were close to parity. The
mixed-workload slowdowns were smaller than the short-path microbenchmark
regressions. The measurements cover insertion and its collection allocations.
Total application impact also depends on work outside insertion.

**Recommendation.** Use the `FnOnce` factory with the explicit lazy push
loop, by-value endpoints, and the normal entry inline hint. The paired
workloads support reasonable overall performance parity with the modest
trade-offs above. Carry forward the released baseline and the benchmark
runner under `~/deldir/riscfree-buffer-factory/workloads.py`. Rerun the
representative workloads on the production merge base during implementation.
Reopen optimization if those runs show a substantial repeatable workload
regression.

## RISC-V proof impact

With the pinned Rust 1.100.0 compiler, building the RangeSetBlaze
dependency at `opt-level=3` and the isolated bounded object at
`opt-level=1` allowed direct reuse of `Integer` without new undefined
symbols. The eager-buffer reference candidate matched both verified
bodies and all eight relocations. The reference factory with explicit
pushes emitted a 448-byte entry and a 488-byte helper, versus 464 and 480
bytes at `d96d27c`. Adding `#[inline]` to the shared entry left the whole
factory object byte-identical to the plain factory object.

On the linked QEMU example, the reference factory's calls resolved to
the same callees. The table gives the zero-based index of the AUIPC word
of each AUIPC/JALR pair.

| Routine and callee | Verified baseline | Factory with explicit pushes |
| --- | ---: | ---: |
| Entry → `sorted_map_upper_bound` | 19 | 19 |
| Entry → `sorted_map_insert` | 38, 50 | 38, 50 |
| Entry → `delete_extra` | 61, 98 | 59, 94 |
| Helper → `sorted_map_lower_bound` | 19 | 19 |
| Helper → `raw_vec_u32_insert` | 64 | 67 |
| Helper → `sorted_map_remove` | 106 | 108 |

The QEMU example reported `Range insertion PASS` for the selected factory.
The linked collection callees retained their baseline bytes and addresses.
The factory requires reproof of the affected bounded entry and helper,
including their tables, step lemmas, frame and stack bounds, exact counts,
layout offsets, and nonvacuity witnesses. Update the linked call and
negative checks, and rebuild and check the ESP32-C3 firmware shim before
using the new artifact. The existing sorted-map and RawVec proofs remain
reusable where the final ELFs confirm their bytes and call contracts.
Retain the abstract capacity and union models and verify that the changed
execution still refines them on every path.

| Change | Expected proof work and check |
| --- | --- |
| Comments, pin or inclusion changes, trait/method renames, host-only adapter | Existing theorem applies when the linked words, resolved calls and layout conditions still match. If only the helper symbol changes, update the lookup in the bounded delete table and the negative fixture's symbol. |
| Use of actual production `Integer`, a changed method signature, inlining, invariant handling, iterator collection, optimization or crate-boundary changes | Compare object words, relocations and external references first. New or altered calls, registers, instructions, frame or control flow require updating affected instruction tables, machine-step lemmas, linked layout and call-site checks, and any dependent count/stack proofs or witnesses. Prove any newly executed callee or inline it and recheck. |
| Same object, different link placement or relaxation | Compare both actual ELFs. Relocation can change `AUIPC/JALR` immediates and relative proof offsets, including the firmware shim's call. Refresh affected tables, offsets and concrete machine images if changed. Retain the existing word-aligned caller/return conventions. |
| Changes to abstract operation order, capacity accounting or ABI | Revisit the capacity model, fixed-end production correspondence, and the top-level theorem, including preservation on `FULL`, safe discard, and all path and outcome witnesses. Avoid these changes in the first integration. |

The active machine-code coverage is `Bounded.Unified.InsertionPremises.run` and its execution theorem. Keep the abstract production model and the bounded capacity model when the shared algorithm still implements their current contracts. The proof binds the bounded `u32` instantiation to those models, with exact success vs. `FULL` and a discardable state after failure. The x86-64 production result is a source correspondence and code-generation comparison. A theorem for any backend, a proof of the production collection contracts, and verification of production machine code remain separate work. [Bounded theorem and evidence](../docs/range-insert.md#phase-2-bounded-execution-theorem) · [Firmware calling guarantees](../docs/rawvec-assurance.md) · [Linked word and call checks](../scripts/LinkedBytes.lean)

## Integration order and completion gates

1. Wait for approval before changing production source or Lean proofs. Then move the baseline entry, fresh insertion, and deletion scan into a private RangeSetBlaze module. Reuse `Integer`, `BTreeMap`, `Vec::new`, and `Infallible`. Preserve the existing public API, cursor feature behavior, and insertion order.
2. Compare against the unchanged production merge base using the mixed and large workloads. Check the `Infallible` specialization, the Rust 1.89 build, default and `--no-default-features` builds, and the existing test matrix, including cursor differentials. Run `just check-all` and verify the packaged crate contains and builds the private module.
3. Pin the same production revision for riscfree's algorithm source and `Integer` dependency. Use the locked RV32 driver with RangeSetBlaze at `opt-level=3` and the bounded object at `opt-level=1`. Replace the extraction with the pinned source, and keep the build cache separate from the reproducibility and CI worktree.
4. Rebuild the ESP32-C3 firmware and QEMU harness. Recheck the linked bytes, every call target, the firmware shim, and the bounded outcomes. Update the entry and helper proofs and their nonvacuity witnesses for the actual linked object. Run the host and QEMU cases, `just prove`, its negative fixtures, and `just kernel-check`. Record production provenance and results before integration is considered complete.
