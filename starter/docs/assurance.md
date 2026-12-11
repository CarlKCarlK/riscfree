# Assurance

What a passing `just verify` means, what it trusts, and how to check the
prebuilt container independently.

## What is proved

For each registered routine, Lean's kernel checks a theorem that the routine's
linked instruction words, run on the pinned Sail RISC-V model, meet a
statement a person reviewed and approved. `just prove` also checks that:

- the ELF maps the exact code and constant bytes at their checked addresses,
  and every control transfer resolves;
- the behavioral specification and the shared machine contract have the approved
  digest for this symbol (`proof/Routines/approved-statements.txt`);
- the correctness and decoding theorems use the exact registered image;
- the certificate realizes every admitted input under the same stack bound
  and entry predicate it uses for correctness;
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
the toolchains and the compiled Lean libraries. On first use, `.lake/packages`
is linked to the image's prebuilt dependencies (using container copy-on-write if
modified) and `.lake/build` (about 550 MB) is copied into your checkout's
`.lake`. Lake reuses a compiled module when the hashes of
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
   gh attestation verify oci://ghcr.io/carlkcarlk/riscfree-starter:0.1.14 --owner CarlKCarlK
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

A reviewer runs `just review-statement SYMBOL` to compare the current
specification and shared machine contract against the working sources
captured at the last approval. After reading the specification against the intended Rust
behavior, the reviewer runs `just approve-statement SYMBOL`. Both commands
resolve the specification through the registry, and both accept an explicit
Lean module name or `.lean` path after the symbol.

The record binds the symbol to the specification. SHA-256 covers a versioned
structural encoding of the elaborated specification and its transitive dependencies, including
any shared specification definitions under `proof/Riscfree/Spec/`, coverage and the shared call contract, plus the Lean toolchain and Lake
dependency pins. Formal specification composition theorems under
`proof/Routines/Composition/` are kernel-checked consequences of the
specifications and stay outside the approval digest; `just check-specs` and
`just kernel-check` audit and replay them independently of machine-code proofs.
`just statement-digest SYMBOL` computes the same digest for review and
accepts the same optional module or path. The source diff is a reading aid.
Lean's elaborated digest determines whether the recorded approval applies.
Review checks the snapshot's SHA-256 checksum against a comment beside the
recorded approval, regardless of which source files were committed. CI
flags changes to the record and snapshot. If the snapshot is missing or
inconsistent, review displays the complete current contract.

The checked ELF image and the reviewed behavior are separate inputs to the
certificate. Replacing an implementation requires matching tables, Sail
decoding and a proof of correctness and coverage at its chosen stack size.
The existing approval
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

`VerifiedCall` ties human-approved behavior to one checked fixed-address
image and a proven stack bound. Lean checks an inhabited abstract input
domain and a witness for every value in that domain under the same entry
predicate used in the universal correctness theorem. The executable does
not define the abstract result or restrict the caller's placement.

`CallResult` requires a positive, finite trace ending at the caller address
with the specified registers preserved. Each retired instruction fetches and
decodes a word from a checked image. Each access needs the width and byte
range authorized by the shared policy and must succeed in Sail. This checks
stores that leave the bytes unchanged and those a later store undoes.
For `popcount128`, the caller grants read-only input, the image may grant
reads from its dedicated constant pool, and only the stack is writable.

ELF program headers determine the image's physical load ranges, classified by
their ELF segment flags (`R E` and `R` as protected `reserved` segments;
non-executable `R W` `.data`/`.bss` segments as `writableStatic`; writable
executable segments are rejected). The stack must be disjoint from every load
range (both `reserved` and `writableStatic`). Writable and owned caller regions
must be disjoint from protected `reserved` memory (code and read-only data),
and may reside in `writableStatic` (`.data` or `.bss`), including static
storage whose contents changed since program initialization. The ELF check
compares the exact instruction and constant bytes and their absolute addresses
to the file-backed load mappings. Sail still checks actual memory permissions.
The model assumes the stated loader and machine mode, exclusive control of
granted memory during the call, and a valid caller continuation after return.

### Image-owned and other memory

The contract classifies memory into overlapping roles:

- **Protected image memory (`ExecutableImage.reserved`)** is every byte of
  every executable or read-only ELF load segment: code, constants, and
  read-only data. `MachineEntry.stackOwned` requires the stack to be disjoint
  from all ELF load ranges (`allLoadRanges`), and `callerOwned` / `allocations`
  require every writable or owned caller region to be disjoint from protected
  image memory. A routine may fetch its own code and read its own constant
  pool, but it can never be authorized to store to protected image memory.
- **Writable static storage (`ExecutableImage.writableStatic`)** is every byte
  of every non-executable `R W` ELF load segment (`.data` and `.bss`).
  `MachineEntry.stackOwned` still keeps the stack disjoint from it—preventing a
  routine from writing a global such as a canary by treating it as stack—while
  permitting callers to pass owned or writable references to statically
  allocated buffers. Any static bytes outside the routine's write grants stay
  unchanged under `MemoryFrame`.
- **Caller-granted memory** is the regions the specification lists, with the
  read and write permissions it states. A read-only region (`owned = false`,
  `write = false`) may overlap protected image memory, for example a caller's
  pointer to a static constant.
- **Caller-owned allocations** are the listed regions marked `owned`: memory
  the caller holds exclusively as valid mutable storage under the supported
  machine model. `MachineEntry.allocations` requires each to be disjoint from
  every protected ELF load range (`reserved`) and to be readable and writable
  memory at every naturally aligned access of width 1, 2 or 4
  (`ByteRange.Accessible`), and `allocationsSeparate` keeps them pairwise
  disjoint. `callerOwned` also separates them from the stack. Ownership grants
  no access: `callPolicy` reads only `read` and `write`, so a routine may touch
  an owned byte only through a grant, and `MemoryFrame` keeps every byte
  outside the write grants unchanged. Validity is stated at each access width
  because a word whose bytes are each mapped can still span two PMA regions.
  A specification with no owned region and no writable static segment means
  exactly what it meant before those fields existed (`LegacyContract.lean`).
- **Other memory** is everything else: RAM outside the image, the caller's
  frames at and above the stack pointer, and device registers. The only
  part a routine may use is the stack the caller supplies below the stack
  pointer; the rest is never authorized. A proof must
  hold for every admissible stack placement, so it cannot treat a fixed
  address outside the image as stack unless every admissible stack
  contains it. `maxStackBudget` and `noCommonStackAddress` rule that out
  when no address range is reserved. With reserved load ranges, the same
  argument needs those ranges to miss the lowest and the highest stack
  placements that `noCommonStackAddress` uses. The starter's linker script
  confines them to the 16 MiB of RAM at `0x80000000`, which misses both
  for every budget up to `maxStackBudget` minus 16 MiB (`popcount128`'s
  budget is 64 bytes). No kernel-checked lemma restates
  `noCommonStackAddress` with reserved ranges.

The initial stack pointer is 16-byte aligned and remains within the
proven byte budget across all steps, including helper calls.
`VerifiedCall.forBudget` gives every caller that supplies the reviewed
budget the same guarantee as one that supplies only the proven requirement,
with stores confined to the smaller stack. Each helper's
actual instructions and control transfers are included in the trace.
Machine-specific concurrency, interrupts, MMIO and dynamic relocation
require additional models. A fixed-image certificate applies at the
checked addresses. Relinking requires checking the resulting image again.
