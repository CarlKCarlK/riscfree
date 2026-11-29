<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Independent proof checking: Con-leche and distributable artifacts

Status: investigation only. Neither option is part of CI.

## Con-leche

[Con-leche](https://github.com/leanprover/con-leche) is an external Lean
checker with a machine-checked consistency proof. It reads `.olean` files
directly (`--olean --search-path=...`), so it needs no `lean4export` step.

Measured on 2026-11-28 with con-leche `4d39834` (toolchain v4.36.0) against
riscfree's v4.28.0-rc1 build artifacts:

| Item | Result |
| --- | --- |
| Build con-leche (`lake build con-leche`) | 2 min 48 s, 1.6 GiB peak RSS |
| Read riscfree's `.olean` files (format version 2) | Supported |
| `--constant=Riscfree.RawVec.rawVecU32InsertSailCorrect` | Declined (exit 2) after 33 s, 4.1 GiB peak |
| `RangeSetBlaze.AlgoC` closure (no Sail) | Declined (exit 2) after 6 s, 0.7 GiB peak |

Both runs decline at `Nat.land`/`Nat.xor` from Lean's own prelude:
con-leche certifies the accelerated `Nat` operations against pinned
definitions from v4.33.0, v4.34.0-rc2, and two later nightlies.
Both tested closures therefore need a supported Lean prelude.

Outside `--compare` mode, con-leche also declines every axiom other than `propext`, `Classical.choice`, and
`Quot.sound`. The Sail model declares 69 extern stubs as axioms
(`scripts/AxiomAudit.lean`), and the routine theorems reach several of them
(`just axiom-paths`). Con-leche could check the Sail-free RangeSetBlaze
mathematics after a toolchain upgrade. The machine-code theorems would
also need support for the Sail axioms.

The early declines give no timing or memory measurement for a successful
Con-leche check. For reference, the clean local kernel replay took 16 min 53 s
with two workers and peaked at 8.7 GiB in aggregate process memory.

Revisit when riscfree uses a supported toolchain and either Sail's stubs
stop being axioms or con-leche gains an axiom allowlist.

## Distributable proof artifacts

Readers could skip the roughly 50-minute riscfree elaboration by downloading
the compiled `.olean` files for the riscfree, Sail RISC-V, Pico FV, and
RangeSetBlaze packages. Mathlib already comes from its official cache.

Measured on the current build:

| Item | Size |
| --- | ---: |
| `.olean`, `.ilean`, `.trace`, and `.hash` files (1,480 files) | 1.3 GiB |
| `tar` piped to `xz -6 -T4` | 241 MiB, 2 min 29 s to compress |

GitHub release assets may be up to 2 GiB each, so one asset fits.

### Proposed design

A manually dispatched workflow, run on a release tag, would:

1. Check out the tag and run the full verification (clean `just prove`,
   then `just kernel-check 2`).
2. Pack those files into
   `riscfree-proofs-<tag>-lean-<toolchain>-x86_64-linux.tar.xz`.
3. Write a manifest beside it with the commit, `lean-toolchain`, Lean
   githash, `lake-manifest.json` revisions, the SHA-256 of every `.olean`,
   and the SHA-256 of each checked ELF.
4. Attach both to the GitHub release and add a build-provenance attestation
   (`actions/attest-build-provenance`). The attestation ties the bundle to
   the commit and to the workflow run that verified it.

A reader would check out the tag, verify the attestation against the expected
repository and workflow, validate the manifest against the checkout, and
unpack the bundle before running `just prove` and `just kernel-check 2`. `just prove` already
runs `lake build --rehash`. It elaborates nothing when every trace matches,
and it rebuilds modules when their source, imports, or toolchain traces
change. The axiom audit, axiom-path checks,
linked-byte and call-target checks, and negative tests all run as usual.
They rebuild the ELFs from the pinned Rust toolchain. A distributable bundle
would also need to check its source-path inventory before unpacking, because
artifacts for deleted modules could otherwise remain on the import path.

### Verification scope

- `just kernel-check 2` replays declarations in the riscfree proof modules
  and scanned RangeSetBlaze modules. A term that fails verification in
  those modules fails replay. Mathlib, Sail, and the remaining imports
  are part of the replay environment.
- The Lake traces tie each file to the source hash, imports, and toolchain.
  This catches accidental mismatches. A deliberately forged bundle could
  carry matching traces with different theorem statements. The kernel
  can accept valid proofs of substituted statements. The attestation
  supplies provenance by identifying which workflow produced the bundle.
- A reader who distrusts the bundle must still elaborate the statements.
  Elaboration with `lake build` takes about 50 minutes. A statement-only
  comparison (`lake comparator`, or con-leche's `--compare`) would be
  cheaper. `lake comparator` has not been evaluated with the pinned
  toolchain, and con-leche declines the Sail axioms, as described above.

### Open questions

- No bundle has been built or tested yet. A first test should unpack one into
  a fresh x86-64 Linux clone, then confirm that `just prove` elaborates
  nothing and that `just kernel-check 2` passes.
- Whether `.olean` files built on x86-64 Linux load on macOS or AArch64.
- Whether to publish only on release tags or for every `main` commit.
