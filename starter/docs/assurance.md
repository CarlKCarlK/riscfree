# Assurance

What a passing `just verify` means, what it trusts, and how to check the
prebuilt container independently.

## What is proved

For each registered routine, Lean's kernel checks a theorem that the routine's
linked instruction words, run on the pinned Sail RISC-V model, meet a
statement a person reviewed and approved. `just prove` also checks that:

- the executable holds exactly those words, and every control transfer
  resolves;
- the statement, and every definition of this project it uses, still has
  the approved digest (`proof/Routines/approved-statements.txt`);
- a nonvacuity theorem exhibits concrete machines that satisfy all of the
  statement's premises;
- no source uses `sorry`, new axioms, or tactics that trust compiled code,
  and every declaration uses only Lean's three standard axioms and the Sail
  model's 69 declared extern stubs.

QEMU runs the tests as a cross-check; it is not part of the proof.

## What is trusted

With any installation: the pinned Lean toolchain (its kernel above all), the
Sail model and its Lean translation, Pico FV, Mathlib's official precompiled
build, the pinned Rust compiler that produced the bytes, and the reviewer's
judgment that the approved statement says what is intended. Interrupts and
hardware counters are outside the model.

## What the prebuilt container adds

The container image (`ghcr.io/carlkcarlk/riscfree-starter:<version>`) holds
the toolchains and the compiled Lean libraries. On first use they are copied
into your checkout's `.lake`. Lake reuses a compiled module when the hashes of
its inputs match, without recompiling or rechecking it. So, compared with a
native installation, you also trust that the image's compiled modules came
from their sources and that its toolchain binaries are the official ones.

What does not change: the statement approval, the linked-byte checks, the
source scan, and the axiom audit run on your machine every time, and any
module whose sources you change is recompiled.

## Checking the container

From strongest convenience to strongest independence:

1. **Provenance.** Each image is built and published by this repository's
   `Container image` workflow, with a signed build-provenance attestation.
   With the GitHub CLI:

   ```bash
   gh attestation verify oci://ghcr.io/carlkcarlk/riscfree-starter:0.1.0 --owner CarlKCarlK
   ```

2. **Kernel replay.** `just kernel-check` replays every declaration of every
   module through Lean's kernel, so a compiled module that holds an unchecked
   proof is rejected. It uses the image's `lean`.
3. **Rebuild in the container.** `rm -rf .lake` and run `just verify`: every
   module except Mathlib's official cache is rebuilt from source (tens of
   minutes). It still uses the image's toolchains.
4. **Build the image yourself** from this repository:

   ```bash
   docker build -f infrastructure/container/Dockerfile -t riscfree-starter .
   ```

   The Dockerfile pins the base image by digest; the toolchains come from
   their official installers, at the versions `rust-toolchain.toml` and
   `lean-toolchain` pin.
5. **Native installation.** Follow [native-install.md](native-install.md),
   with no container at all, then run `just verify` and `just kernel-check`.

## The statement approval

`just approve-statement` records a digest of the elaborated statement and of
every definition of this project it reaches, including the instruction table.
Editing the statement or a definition it uses makes `just prove` fail until a
person reviews and approves again; comments do not change the digest. Editing
the Rust code makes the linked bytes differ from the table, so `just prove`
fails; updating the table to match changes the digest, which again needs a
new approval.
