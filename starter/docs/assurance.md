# Assurance

What a passing `just verify` means, what it trusts, and how to check the
prebuilt container independently.

## What is proved

For each registered routine, Lean's kernel checks a theorem that the routine's
linked instruction words, run on the pinned Sail RISC-V model, meet a
statement a person reviewed and approved. `just prove` also checks that:

- the executable holds exactly those words, and every control transfer
  resolves;
- the behavioral specification, which includes input coverage, still has the approved
  digest for this symbol (`proof/Routines/approved-statements.txt`);
- the correctness and decoding theorems name the exact registered table;
- the proof realizes every input under the same stack bound it uses for
  correctness, and a nonvacuity theorem applies correctness to witness machines;
- no source uses `sorry`, new axioms, or tactics that trust compiled code,
  and every declaration uses only Lean's three standard axioms and the Sail
  model's reviewed extern stubs. A separate audit follows the execution paths
  of the verified instruction table and checks a smaller list.

QEMU runs the tests as an independent cross-check.

## What is trusted

The proof relies on the pinned Lean kernel, the Sail model and its Lean
translation, the Lean libraries, and the reviewed source of the checker.
The checker binds the proof to the linked ELF and audits the allowed axioms.
The Rust compiler and linker produce the bytes that the checker compares.
The reviewer judges whether the approved Lean statement captures the
intended behavior.

The result describes uninterrupted execution on the pinned Sail model under
the call premises. QEMU, hardware, operating systems, interrupts, and
hardware counters are outside this guarantee. The checker compares the
QEMU harness ELF. A different deployment artifact needs its own byte and
placement checks.

## What the prebuilt container adds

The container image (`ghcr.io/carlkcarlk/riscfree-starter:<version>`) holds
the toolchains and the compiled Lean libraries. On first use they are copied
into your checkout's `.lake`. Lake reuses a compiled module when the hashes of
its inputs match, without recompiling or rechecking it. So, compared with a
native installation, you also trust that the image's compiled modules came
from their sources and that its toolchain binaries are the official ones.

The statement approval, linked-byte checks, source scan, and axiom audit run
on your machine every time. Lake recompiles modules whose sources you change.

## Checking the container

From strongest convenience to strongest independence:

1. **Provenance.** Each image is built and published by this repository's
   `Container image` workflow, with a signed build-provenance attestation.
   With the GitHub CLI:

   ```bash
   gh attestation verify oci://ghcr.io/carlkcarlk/riscfree-starter:0.1.1 --owner CarlKCarlK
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
symbol to the specification. SHA-256 covers a versioned structural encoding
of the elaborated specification and its transitive dependencies, including
coverage and the shared call contract, plus the Lean toolchain and Lake
dependency pins.
`just statement-digest SYMBOL Routines.<Name>.Spec` computes the same
digest for review.

The linked program is an argument of the reviewed specification. Replacing
an implementation requires matching tables, Sail decoding for every image,
and a proof of correctness and coverage for its chosen stack size. The existing approval
applies when the specification and its dependencies have the same digest.
Changes to shared definitions or the dependency pins require renewed approval.

`just approve-statement` refuses to run without an interactive terminal and
asks the reviewer to type the routine's symbol, so an approval cannot be
recorded by accident, for example by a coding agent running commands. The
repository's CI also flags every commit that changes an approval.

The digest establishes correspondence with a trusted approval record.
Review changes to the approval record, checker, dependency pins, and proof
build in a trusted checkout. Someone with write access to both the workspace
and its checks can replace those inputs. Keep the approval record under
human review and compare it to the trusted Git revision during verification.

`CallResult` requires a positive, finite trace ending at the caller address.
Each retired instruction fetches and decodes a word from one of the linked
program images. For `popcount128`, each data load is within the stack and
input bytes, and each store is within the stack. The trace checks every
access across the full byte range, including stores that leave the bytes
unchanged. The input and program text lie outside the stack, so the proof
preserves both. The stack pointer stays within the proven stack range
throughout the call, including helper calls. The routine restores the stack
pointer and all registers outside the specified call-clobbered set at return.

The caller must own the bytes it grants as stack. The model checks stack
permissions and separation from the verified program and input. It has no
allocation inventory for caller code, globals, or device memory. The trace
ends when control reaches the return address, before the next instruction
fetch, so the caller is responsible for a valid continuation.

The contract checks stack alignment at entry and bounds stack depth
throughout execution. The level-0 regression proof also checks the child
entry alignment it uses. Continuous stack alignment, a minimum stack bound,
and a bound on program size are outside the contract. Each declared helper
image adds placement requirements. Coverage certifies every input value
at one layout, and correctness applies to every layout satisfying the
stated premises.
