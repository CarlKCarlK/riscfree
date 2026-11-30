# Agent Guidance for riscfree

These rules add to the shared preferences in `~/.codex/AGENTS.md` and win where
they are more specific.

## Branches

- Work on `main`. Create or switch to another branch only when given
  permission.
- This is a fast-moving preliminary project: commit and push to `main` without
  asking once a change is complete and its self-review and checks pass.

## README credits

- Keep the Credits section of `README.md` up to date. When the project starts
  using a library, tool, model, or another project's technique or design,
  credit it there with a link and a short note on what riscfree uses it for.
  Remove a credit only when the project stops using it.

## Conditional theorems

- Every conditional correctness theorem needs a machine-checked nonvacuity
  result next to it. Bundle the theorem's premises, prove that the bundle
  invokes the theorem, and exhibit concrete states that satisfy the bundle on
  each execution path. Check the result with the kernel. See
  `proof/RawVec/Nonvacuity.lean` and `docs/rawvec-assurance.md`.
- When a theorem's statement changes, update its nonvacuity proof in the same
  change.

## Compressed instructions

- Prefer uncompressed RISC-V instructions (`riscv32im` rather than
  `riscv32imc`) throughout the verified code and, where practical, its callers.
  The pinned Sail model needs four-byte-aligned return addresses, which
  uncompressed callers always provide. The verified routines and the QEMU
  harness in `emulator/` are built this way.
- Investigate whether compressed instructions can be disabled before
  introducing additional calling shims.
- Document any exceptions and their effect on the formal guarantees, as
  `docs/rawvec-assurance.md` does for the ESP32-C3 shims.

## Verification rules

- **Legitimate states.** Cover all legitimate inputs and states.
  Do not strengthen preconditions merely to simplify proofs.

- **Resource exhaustion.** Cover all valid collection and scratch
  capacities, including zero. Succeed when sufficient resources exist;
  otherwise, return the specified error. Do not permit spurious OOM.

- **Memory safety.** Prove the validity of all reads and writes,
  not just preservation of unrelated memory. Cover failure paths
  as well as successful paths.

- **Repeated calls.** Successful operations must reestablish all
  invariants needed for subsequent calls, including allocation metadata.
  Prove that operation theorems compose.

- **Failure states.** Specify which invariants and operations remain
  valid after failure. If the caller must discard an object, prove
  that discarding it is safe.

- **Stack space.** Prefer statically proved, compositional stack-space
  bounds over runtime stack-overflow checks.

- **Specification review.** Review what each theorem states, not merely
  whether Lean accepts its proof. Look for unnecessarily restrictive
  premises, missing postconditions, and vacuous guarantees.

- **Pin the toolchain; verify the bytes.** Pin compiler versions
  and compilation settings to make machine code reproducible.
  Independently check that the linked machine code matches the proof.

## Starter project

- `just export-starter <dir>` writes the standalone starter project from
  committed files: the riscfree files listed in
  `starter/export-allowlist.txt`, copied verbatim, plus everything under
  `starter/`. Keep starter-only files in `starter/`, and keep shared files
  generic, so the export needs no edits.
- Keep the starter's top level small. Readers work in `routines/`
  (functions and test cases), `proof/Routines/`, and `docs/`; everything that
  supports them goes under `infrastructure/`, apart from the files tools look
  for at the root. Shared scripts may land at a different path in the
  starter, so they find the project from the working directory (the root,
  where `just` runs recipes) or from `source_directory()` in `verify.just`,
  never from their own location.
- Riscfree's version is in its `lakefile.toml`, the starter's in
  `starter/lakefile.toml`; the export records both in
  `infrastructure/RISCFREE_EXPORT.toml`. Bump the starter's version when
  publishing a changed export.
- The starter ships one routine, `popcount128`, unproved and QEMU-only (no
  ESP32-C3 support; riscfree keeps its own). Its `just setup` checks the
  infrastructure and `just prove` must fail until a reader proves the
  routine. Never add a worked example, proof, statement, or approval to it.
- `starter-fixture/` (never exported) replaces the starter's routine with
  `add_wrapping_u32` and its approved, completed proof, so CI can run every
  guardrail of the starter's `just prove`, including rejection of a missing or
  stale approval. Keep it passing when the starter's checks change.
- A change to an allowlisted file changes the starter too. CI verifies the
  export in the same run (`proof` and `tests` jobs). Run the
  `Starter from a fresh clone` workflow before a starter release and after
  changes to shared infrastructure.
- Never add a completed riscfree solution (population count, collections,
  range insertion, RangeSetBlaze) to an exported path; the exporter's
  deny-list rejects their identifiers and contents.
- Never approve a starter statement (`approved-statements.txt`) on a
  person's behalf.
- The maintainer has authorized publishing new starter exports to
  `CarlKCarlK/riscfree-starter` and pushing riscfree development branches at
  any time. Merging into `main`, release tags, and GitHub releases still need
  to be asked for.

