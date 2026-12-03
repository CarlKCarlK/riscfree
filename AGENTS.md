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

## Instruction support

Import `Riscfree.RV32.Instructions` and reuse its Sail step theorems.
[Supported instructions](docs/supported-instructions.md) lists the 45 mnemonics,
the linked-code checks, and the platform premises.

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

- See [Maintaining the starter](docs/starter-maintenance.md) for release
  commands, workflow gates, and the current handoff.
- `just export-starter <dir>` writes the standalone starter project from
  committed files: the riscfree files listed in
  `starter/export-allowlist.txt`, copied verbatim, plus everything under
  `starter/`. Keep starter-only files in `starter/`, and keep shared files
  generic, so the export needs no edits.
- Keep the starter's top level small. Readers work in `src/lib.rs` (the
  Rust functions), `tests/integration.rs` (their test cases, which both
  `cargo test` and the QEMU harness run), `proof/Routines/`, and `docs/`; the
  Cargo package lives at the root so that ordinary `cargo test` works there.
  Everything that supports them goes under `infrastructure/`, apart from the
  files tools look for at the root. Shared scripts may land at a different path in the
  starter, so they find the project from the working directory (the root,
  where `just` runs recipes) or from `source_directory()` in `verify.just`,
  never from their own location.
- Riscfree's Lake package version is in `lakefile.toml`. The starter's
  release version is in `starter/VERSION`. The export records both in
  `infrastructure/RISCFREE_EXPORT.toml` and checks starter image references
  against the release version, with `:dev` allowed during development.
- Release procedure for the starter and its container image:
  1. Bump `starter/VERSION`, and change every image
     reference in `starter/` (`:dev` during development) to that version;
     commit, and let riscfree's CI pass. A manual container workflow on
     riscfree-starter `main` publishes `:dev` after acceptance. A release
     tag refuses `:dev` references.
  2. `just export-starter <clone of riscfree-starter>`, commit there as
     "Starter <version> exported from riscfree <commit>", and push `main`.
  3. In riscfree-starter, run the `Container image` workflow manually; it
     builds both architectures and runs
     `infrastructure/container/acceptance.sh`. Start it, and riscfree's
     `Verification` runs, in parallel with the local laptop image build and
     acceptance, not after them. Hand the owner the local image as soon as
     local acceptance passes, without waiting for hosted CI.
  4. The maintainer pushes the tag `v<version>` to riscfree-starter (agents
     prepare the command but do not push tags). The workflow then publishes
     `ghcr.io/carlkcarlk/riscfree-starter:<version>` with a provenance
     attestation.
- Prototype container changes locally before GitHub Actions builds them,
  with WSL Containers on the maintainer's desktop (`wslc.exe` through
  Windows interop; the maintainer has allowed it). Local images are named
  `riscfree-starter-local:<tag>`, never the published name:
  `just starter-image-patch` layers the current startup script onto the
  downloaded `dev-amd64` in seconds; `just starter-image-build` builds the
  current export (cached after the first build); `just starter-image-test`
  clones the export into a fresh volume and runs `just verify` there, as WSL
  Containers readers work (mounting a WSL folder is too slow, and the
  Docker-based acceptance tests run in CI). The `Container image`
  workflow runs only manually or for a version tag; ordinary CI is unchanged.
- `just export-starter-unproved <dir>` writes a starter with the
  `popcount128` proof removed and no Git history, for the fresh-agent
  experiment.
- The starter ships one routine, `popcount128`, with its complete, approved
  proof, QEMU-only (no ESP32-C3 support; riscfree keeps its own). Its first
  `just verify` must pass. `just reset-proof popcount128` removes the proof
  for readers to rebuild; CI checks that the starter then rejects the
  unproved routine, and a missing or stale approval. Keep a single example.
- The starter's `popcount128` statement approval belongs to the maintainer;
  never record or change it on a person's behalf.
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

