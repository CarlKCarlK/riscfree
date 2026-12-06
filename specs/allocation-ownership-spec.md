# Allocation ownership in the shared call contract

<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

Status: approved by the owner on December 6, 2026, with all three
decisions accepted. Implemented in `bb47970` on `starter-cargo-linking`.
The reader-update generator is in `6008d29`. Focused desktop checks passed:
the contract and witness modules, `CallContractTests`,
`ConcreteWitnessLayout`, the legacy equivalence theorems with the
`popcount128` instance, and starter `just verify` except the expected
re-approval. The allowlisted reader update (`reader-update.patch`, SHA-256
`076750739dd9…c953`) was dry-run twice on throwaway readers from the 0579c38
alpha. Re-approvals await the owner. Full laptop and hosted acceptance run
in parallel.

## Problem

`CallerRegion` combines two properties: access permission (`read`, `write`)
and allocation ownership. `MachineEntry.callerOwned` separates every region
from the stack, but separates only `write = true` regions from image-owned
memory. A specification therefore cannot say "this range is a caller-owned
mutable allocation outside the image" without granting write access to it.

A `Spec` cannot work around this:

- It cannot name image ranges. `StatementDigest.checkImports` rejects a
  statement that imports a routine module, so `bind` and `domain` cannot
  see `image.reserved`.
- Ranges passed through `Arguments` or `Input` say nothing, because
  correctness is quantified over every argument value.
- Literal addresses would tie the approved statement to one build, and no
  check relates them to the ELF.

The limitation is general: it affects any routine that holds `&mut` data or
an allocation but may touch only part of it, such as slices, buffers, and
objects with unused capacity. The independent BoundedVec reader found it
while formalizing a constructor and an insertion routine. Those routines'
narrow, input-dependent grants must not widen to express ownership.

## Review of the reader's proposal

The reader proposed an `owned : Bool := false` field on `CallerRegion`. It
would change `callerOwned` to separate `write ∨ owned` regions from the
image, and add `ownedValid`, requiring every byte of an owned range to lie
in a readable and writable PMA region at width 1. `callPolicy` would not
change. The analysis of why a `Spec` cannot express ownership is correct.
The review found the following:

1. **Byte-width validity is too weak.** Sail's `matching_pma` takes the
   access width: an access matches only if the whole access lies in one
   region. If the bytes of a word are individually valid, an aligned word
   access can still fail to match when the word spans a PMA boundary. The
   contract already has the width-aware form, `StackAccessible`: every
   naturally aligned access of width 1, 2 or 4 inside the range matches one
   readable, writable region. Owned validity should use that form.
2. **Changing `callerOwned` breaks approved proofs.** Archived solved
   fixtures project its third conjunct (`(entry.callerOwned region m).2.2
   writable ...`). Changing that conjunct's premise to `write ∨ owned`
   breaks them. Keep `callerOwned` byte-for-byte and add a new field.
3. **Anonymous constructors need the new field.** Lean 4.28 rejects
   `⟨range, read, write⟩` for a four-field structure even when the fourth
   field has a default ("Insufficient number of fields"). This was tested
   with the pinned toolchain. The approved `popcount128` specification and
   some archived proofs use this form, so their source text changes by one
   token per literal. Structure-instance syntax is unaffected.
4. **Every approval digest changes in any design.** The digest closure is
   the statement plus everything `VerifiedCall` depends on, so any change
   to `CallerRegion`, `MachineEntry`, or `Admissible` changes every
   digest. The only way to keep old digests would be a second, parallel
   contract. That is rejected as a non-canonical duplicate.
5. **The checkers need no change.** None of the Lean or Python checkers
   refers to `CallerRegion` fields. `ConcreteWitness.Initial.Layout` and
   `Initial.machineEntry` need the new check, and `concrete_layout` handles
   an added decidable field unchanged.
6. **The separate-list alternative causes more churn.** A
   `Behavior.owned : Arguments → List ByteRange := fun _ => []` field would
   leave existing specification text unchanged. However, `MachineEntry`
   receives only `regions`, so that design must change either its
   signature or the shape of `Admissible`, which breaks every proof that
   names or destructures them. The flag changes neither.
7. **Composition works.** A call preserves the PMA register (`RegisterFrame`;
   see `CallResult.keepsImage`), and `MemoryFrame` preserves every byte
   outside the write grants. Validity and the contents of owned no-access
   memory therefore carry over to a following call.

## Proposed design

```lean
/-- Each naturally aligned access of width 1, 2 or 4 within the range matches
one readable and writable PMA region. An empty range needs no mapping. -/
def ByteRange.Accessible (range : ByteRange) (machine : Machine) : Prop :=
  ∀ address width, width ∈ [1, 2, 4] → address % width = 0 →
    range.contains address width →
    ∃ regions region, Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (BitVec.ofNat 34 address)) width = some region ∧
      region.attributes.readable = true ∧ region.attributes.writable = true

structure CallerRegion where
  range : ByteRange
  read : Bool
  write : Bool
  /-- The caller owns this range as one valid, exclusively held mutable
  allocation. Ownership alone permits no read or write. -/
  owned : Bool := false

-- New field of `MachineEntry`; `callerOwned` and `callPolicy` are unchanged.
  allocations : ∀ region ∈ regions, region.owned = true →
      (∀ reserved ∈ image.reserved, reserved.disjoint region.range) ∧
      region.range.Accessible machine
  allocationsSeparate :
    ((regions.filter (·.owned)).map (·.range)).Pairwise ByteRange.disjoint
```

The design keeps four properties distinct:

- **Permission** comes only from `read` and `write` through `callPolicy`.
  Ownership grants nothing, so narrow, input-dependent grants, including
  restrictions on temporary writes, stay exactly as written.
- **Separation:** an owned range is disjoint from the stack (existing
  `callerOwned`), from every ELF load range, and from every other owned
  range.
- **Physical validity** is the separately named `ByteRange.Accessible`,
  checked at every supported access width. Specifications may also use it
  in `bind` for unowned writable inputs.
- **Address independence:** image ranges enter only through the shared
  contract, which the checker binds to the ELF. Specifications never name
  addresses.

An allocation is one owned entry. Grants are separate entries, owned or
not, that may overlap it: for example, a read grant for initialized
elements and a write grant on successful inputs. Zero-size ranges satisfy
every clause trivially, so a zero-capacity allocation need not be mapped.

### Decisions for the owner

1. **Should ownership imply validity?** Recommended: yes. An owned mutable
   allocation is, by definition, dereferenceable and writable for its whole
   size; zero size is exempt. No legitimate caller state has owned memory
   that is not valid. A separate validity flag would admit owned-but-invalid
   allocations that no later call could use. The predicate stays separately
   named and reusable. The added premise excludes no legitimate state, so
   it does not narrow the guarantee merely to simplify proofs.
2. **Should owned ranges be pairwise disjoint?** Recommended: yes. Distinct
   owned allocations cannot alias in Rust, and proofs that write one
   allocation need to know the other is unchanged. Without this clause,
   every API must restate pairwise separation in its binding. Specifications
   express overlap between an allocation and its grants with unowned grant
   entries, not a second owned entry.
3. **Accesses outside natural alignment.** Validity is stated for naturally
   aligned accesses, as for the stack. A routine that makes misaligned
   accesses to owned memory needs an additional premise in its own
   statement. The compiled Rust examples do not make such accesses.

## Existing specifications keep their meaning

For a region list with no owned entries, both new fields are trivially true:
the antecedent is false, and the filtered list is empty. The new
`MachineEntry` is then equivalent to the old one, not merely stronger, so
`Admissible`, `CorrectCall`, `CoversDomain`, `VerifiedCall`, and
`IncorrectCall` all keep their meaning. A correctness proof does not
weaken, and a coverage witness does not gain obligations.

Make this machine-checked rather than argued:

- Freeze the current contract as `Riscfree.RV32.Legacy` in a test-only
  module outside every approval closure. Define a `lift` from legacy
  behaviors that sets `owned := false`. Prove `VerifiedCall (lift b) image n
  ↔ Legacy.VerifiedCall b image n`, and the same for `IncorrectCall`.
- Prove that the migrated `popcount128` statement is the lift of a frozen
  copy of its currently approved text. The reviewer then approves a digest
  change whose meaning is proved unchanged.

## Proof compatibility

- **Consumers** of `MachineEntry` fields compile unchanged, because
  `callerOwned` does not change.
- **Constructors** of `MachineEntry` gain two fields. These are
  `MachineEntry.shrink` (pass-through), `Initial.machineEntry` (a new
  `Layout` check, plus validity from the whole-space PMA region), and any
  archived coverage proof that builds the structure directly. A lemma
  `MachineEntry.allocations_of_unowned` discharges both fields when no entry
  is owned.
- **Anonymous `CallerRegion` literals** gain `, false`. Known sites:
  `popcount128`'s specification, the archived recursive-4128 solved proof,
  and `InstructionTests/ConcreteWitnessLayout.lean`. The archived BoundedVec
  fixture was not inspected; the build will find its sites.
- **Input coverage:** unowned specifications are unaffected. A specification
  with owned allocations needs witnesses whose allocations lie outside the
  image, the stack, and each other. Concrete witnesses already map the
  whole address space read/write, so validity is immediate. A domain must
  bound allocation sizes so that they fit beside the image and stack. This
  is a real constraint, and it already applies to write grants.

## Approval migration

- No approval migrates automatically. For each affected statement, the
  reviewer runs the statement review, which shows the shared-contract diff
  and the one-token literal change. The reviewer then approves explicitly
  and retires the old record through the human-confirmed retirement
  workflow.
- Affected statements: the default starter's `popcount128`, the experiment
  fixtures (recursive-4128, recursive-64, four-222), and the archived
  BoundedVec fixture. Re-approving the archived fixtures needs the owner's
  authorization, as for the earlier relocation.
- The published 0.1.9 release keeps its pinned revisions and digests.
- The reader workspace has no approvals, so nothing there migrates.

## Regression tests

- `CallContractTests`: an owned range overlapping an ELF load range, the
  stack, or another owned range makes `MachineEntry` false. An owned
  no-access range permits no load or store under `callPolicy`. A zero-size
  owned range is admissible.
- A width test: a PMA layout where each byte of an aligned word is valid
  but the word spans two regions. Byte-level validity holds and
  `ByteRange.Accessible` fails.
- `ConcreteWitnessLayout`: accepted and rejected concrete layouts for owned
  entries, including a pairwise overlap.
- The legacy equivalence theorems and the `popcount128` instance above.
- Stale-approval rejection after the contract change, and explicit
  re-approval.
- Full matrix: the default starter, all experiment packages (correct
  verdicts verify and replay; incorrect verdicts keep their checked
  counterexamples), the archived BoundedVec fixture, standalone export
  reproduction, and image acceptance.

## Delivering the update to the running reader experiment

1. Implement on the canonical starter branch. Run focused desktop checks:
   the changed modules, the new tests, and `popcount128` re-approval and
   verification in a disposable export.
2. Generate a reader update from the difference between the alpha's base
   export and the new export, restricted to an allowlist of shared
   infrastructure and guide files. Refuse any routine, approval,
   experiment, or solution path. Package it as one commit on top of the
   reader checkout's base revision (`4f97957`) in a Git bundle, and record
   its file list and hashes. A repository script should produce it, so
   later updates repeat the same steps.
3. The owner copies the bundle into the reader container and merges it into
   the reader's branch. The reader's own commits touch other paths, so the
   merge preserves them. Lake then rebuilds only the modules that depend on
   the call contract. Measure the rebuild on a disposable volume from the
   same alpha image first, without opening the reader's workspace.
4. Run laptop and hosted full acceptance on the same revision in parallel,
   off the reader's critical path.
