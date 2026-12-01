# Assurance

What a passing `just verify` means, what it trusts, and how to check the
prebuilt container independently.

## What is proved

For each registered routine, Lean's kernel checks a theorem that the routine's
linked instruction words, run on the pinned Sail RISC-V model, meet a
statement a person reviewed and approved. `just prove` also checks that:

- the executable holds exactly those words, and every control transfer
  resolves;
- the behavioral specification and input coverage still have the approved
  digest for this symbol (`proof/Routines/approved-statements.txt`);
- the correctness and decoding theorems name the exact registered table;
- the input coverage theorem establishes that the reviewed domain is
  realizable, and a nonvacuity theorem applies correctness to concrete machines;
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
   gh attestation verify oci://ghcr.io/carlkcarlk/riscfree-starter:dev --owner CarlKCarlK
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

A reviewer reads `Spec.lean` and its shared definitions, then runs
`just approve-statement SYMBOL Routines.<Name>.Spec`. The record binds the
symbol to the specification and coverage predicates. SHA-256 covers a
versioned structural encoding of their elaborated Lean declarations and
dependencies, plus the Lean toolchain and Lake dependency pins.
`just statement-digest SYMBOL Routines.<Name>.Spec` computes the same
digest for review.

The linked table is an argument of the reviewed predicates. Replacing an
implementation requires a matching table, Sail decoding, correctness proof,
and coverage proof. The existing approval applies when the reviewed
predicates and their dependencies have the same digest.

`just approve-statement` refuses to run without an interactive terminal and
asks the reviewer to type the routine's symbol, so an approval cannot be
recorded by accident, for example by a coding agent running commands. The
repository's CI also flags every commit that changes an approval.

The digest establishes correspondence with a trusted approval record.
Review changes to the approval record, checker, dependency pins, and proof
build in a trusted checkout. Someone with write access to both the workspace
and its checks can replace those inputs. Keep the approval record under
human review and compare it to the trusted Git revision during verification.

`FirstReturn` requires at least one retired instruction and an exterior
return address. Before return, each instruction fetches and decodes a word
from its verified image and preserves the bytes of that image. The split
between code bytes and data bytes allows a future memory-writing spec to
describe its permitted writes. The current `popcount128` contract uses a
single image and preserves all data memory. To support a verified call
in a behavior trace, the caller's contract must identify the approved callee,
and the checker must bind its table and placement to the linked call target.
