# Retiring the four-routine BoundedVec fixture

<!-- TODO0 consider deleting this spec once the fixture is retired and its replacement regressions are integrated. -->

The archived generic fixture `starter-experiments/bounded-vec` (u32 and
Pair; four routines) costs re-approvals in every contract migration and
CI time in every experiment-package run. The new u32-only BoundedVec
example (`bounded_vec_new`, `bounded_vec_insert`; owner-approved
statements `8fbf3b31…` and `81a56265…`) replaces it as the Paper 1
experiment. This is Priority 6 in [the checklist](todo.md).

## Done

- Permanent archive at
  `/mnt/d/riscfree-archive/fixtures/bounded-vec-four-routine-4b88712/`
  (source, both packaged variants, its CI wiring, approvals and snapshots,
  `REPRODUCE.md`, verified `SHA256SUMS`). Last verified by hosted run
  47719406923 at `c5a37bf`; `4b88712` is pending in run 47727563786.

## Unique coverage and how to keep it

| Coverage in the fixture | New example covers it? | Plan |
| --- | --- | --- |
| Trap-aware `OutcomeBehavior` statements and QEMU expected-trap tests | No: the new example has no panic cases | Add a small panicking routine (for example a checked index that panics) as a maintained regression with an `OutcomeBehavior` statement and one expected-trap QEMU case, written against the current contract |
| Linked compiler-builtin callee (`memmove`) with `CallerContext` nested calls | Yes, once a maintained solved variant of the new example exists (its insert calls `memmove`) | Use the new solved variant; the compiler-helper investigation may later replace the in-proof `memmove` reasoning with a cited certificate |
| Indirect (pointer-written) result ABI | Yes: `bounded_vec_new` writes its result through `x10` | None |
| One specification for two element types (u32 and Pair) | No | Owner decision: accept the loss (no reader experiment needs it) or keep a small two-instantiation statement-only regression that elaborates and digests both |
| 42 checker self-test rejections (18 for `popcount128`) | Partly: the new example adds its own helper and table rejections | Compare the rejection categories of both and add any missing category to the self-tests of a maintained example |
| A large proof that exercises shared infrastructure at scale (found the coverage-constructor breakage in the ownership migration) | Partly: the new solved proof is about 4,500 lines | Accept |

## Steps

1. Done: archive.
2. After the third reader trial ends: decide which verified proof of the
   new example becomes the maintained solved variant. CChat's archived
   proof is one candidate. It must never be visible to a later independent
   reader, as the old fixture already isn't.
3. Add the trap regression and any missing self-test categories (and, if
   the owner wants it, the two-instantiation regression). Each must pass
   hosted and laptop CI.
4. Add the new example to experiment packaging (proof-free and solved),
   with verdicts, replacing `bounded-vec` in the catalog.
5. Remove the old fixture from CI (`Experiment package verdicts`,
   `scripts/test_experiment_packages.py` cases, the laptop
   `proof-experiments` step), from packaging and the catalog, from
   approval migrations, and from the source tree. Record the removal
   revision in the archive's `REPRODUCE.md`.
6. Retire the deferred `OutcomeBehavior` legacy-equivalence theorem: no
   remaining statement predates allocation ownership once the fixture is
   gone, and the new trap regression is written against the current
   contract.

The owner decides whether to tag the last revision that verifies the
fixture (step 1 records it; tags need the owner's approval).
