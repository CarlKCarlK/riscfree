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
| One specification for two element types (u32 and Pair) | No | Dropped by the owner's decision (December 6): no regression only for Pair or two element types |
| 42 checker self-test rejections (18 for `popcount128`) | Compared (hosted run 47719406923): the only setup self-test categories absent from `popcount` are trap and outcome checks (a different canonical trap, a final call to a different system instruction, a final call to a returning helper, a final call without an outcome certificate) | Covered by the trap regression; nothing separate |
| A large proof that exercises shared infrastructure at scale (found the coverage-constructor breakage in the ownership migration) | Partly: the new solved proof is about 4,500 lines | Accept |

## Finding: the trap machinery is local to the fixture

`OutcomeBehavior`, `VerifiedOutcomeCall` (`proof/Riscfree/RV32/OutcomeCall.lean`,
120 lines), the outcome-aware `StatementDigest.lean` and `RoutineChecks.lean`,
and `run_panic_cases.py` exist only in the fixture's solved variant, not in
shared infrastructure. Deleting the fixture deletes trap-aware statements
from the project entirely. Keeping the coverage means either promoting that
machinery into shared infrastructure (a change to the approval and
certificate checker that needs owner review, plus a small panicking routine
whose `OutcomeBehavior` statement the owner approves), or keeping the
fixture's u32 half as a frozen trap regression (existing approvals; no new
statement). On December 6 the owner chose promotion (option A), proposed for review
after acceptance of `4b88712` with a tiny example that panics on some
inputs and returns on others, keeping invoking panic distinct from the
executable's panic handling. The fixture is not kept solely for trap
coverage: if it is retired before the shared contract lands, trap coverage
is absent in between. The shared starter already runs
`QEMU expected-trap tests` whenever `run_panic_cases.py` exists.

## Steps

1. Done: archive.
2. After the third reader trial ends: decide which verified proof of the
   new example becomes the maintained solved variant. CChat's archived
   proof is one candidate. It must never be visible to a later independent
   reader, as the old fixture already isn't.
3. Separately (not a gate for step 5): the shared trap-aware contract
   and its example regression, after review and approval.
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
