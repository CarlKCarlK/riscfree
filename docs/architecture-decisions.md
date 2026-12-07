# Architecture decisions

riscfree is a prototype for a Medium article. Its goal is to show that a
person can approve a behavioral specification once, and that an AI can then
produce different implementations, each with a machine-checked proof against
that same approved specification. These decisions keep the design open to
later growth while implementing only what the demonstration needs.

## Decisions

1. **Memory-access and ABI contracts.** Shared Lean definitions describe a
   call under the RV32 ILP32 calling convention: the entry state, the stack
   region below `sp`, the first return, and the registers a routine may
   change. Every instruction the routine executes may write only inside the
   stack region: the rule restricts the addresses of the writes themselves,
   so a write outside the region is excluded even if it stores the value
   already there. A read-only routine needs nothing more. The input words lie
   outside the callee's stack region, which the calling convention gives to
   the callee. Routines that write output buffers
   are a later extension.
2. **Stack use belongs to the implementation.** An approved statement says
   that some stack size suffices; each proof chooses its own size. A
   stack-using implementation therefore needs no new approval, and needing no
   stack at all is a property of one implementation, not of the contract.
3. **One ISA.** RV32IM, with Sail's decoding and semantics and the shared
   step lemmas. Words outside the supported instructions cannot be proved.
   Compressed, floating-point, and other extensions are out of scope.
4. **Mandatory coverage.** Every approved statement includes a coverage
   condition: every input in its abstract domain is realizable under its
   machine-level premises, with the stack size the proof chose. This rules
   out vacuous proofs and premises that quietly narrow the inputs.
5. **Total correctness.** A routine returns to its caller after finitely many
   instructions and meets its contract. Instruction counts are optional,
   separate theorems, never part of the approved contract.
6. **Linked machine code.** Proofs are about the exact words in the linked
   executable. Compilers and linkers are untrusted code producers; `just
   prove` compares the proved words to the linked bytes.
7. **Automated proof acceptance.** Lean's kernel checks every proof. `just
   prove` rejects `sorry` and any axiom outside a short reviewed list,
   including axioms reached transitively. People review statements, not
   implementation proofs.
8. **Transitive statement digest with interactive approval.** The approval
   record is a SHA-256 digest of the statement and everything it depends on,
   including shared definitions and the toolchain pins, so a change in
   meaning through a dependency is detected. A person records approval with
   `just approve-statement`, which needs a terminal and a typed
   confirmation.
9. **Explicit verification boundary.** The guarantee holds under the pinned
   Sail RISC-V model. It does not cover physical hardware, QEMU, or the
   operating system; emulator tests are complementary evidence.
10. **English and Lean specifications.** Each statement carries an English
    explanation next to its authoritative Lean definition. Reusable machinery
    lives in shared modules so that routine statements stay short.
11. **Prototype scope.** `popcount128` is the first demonstration. The checks
    work on linked symbols, not on Rust source, so routines written later in
    Rust, C, Zig, or assembly fit the same design.

## Trust assumptions and limitations

- **Approval is confirmation, not enforcement.** `just approve-statement`
  prevents accidental approvals, and CI flags changes to the approval file.
  A coding agent working as the same user could still edit the approval file,
  fake a terminal, or set the test-only bypass. The trusted record is the Git
  history of the approval file, reviewed by a person.
- **One digest covers framework and routine.** A change to a shared
  definition, the Sail model, or a dependency pin changes every routine's
  digest and asks for new approvals. There is no separate framework approval.
- **The checker is trusted.** The scripts that compare bytes, compute digests,
  and audit axioms are reviewed code that the proofs do not verify.

## Deferred

- Cryptographic signing of approvals, hardware keys, and protected approval
  infrastructure.
- Separate approval of the shared framework.
- Output buffers and other writable regions besides the stack.
- Calls to other routines, routines that do not return, and traps.
- Data dependencies such as `.rodata` and relocations.
- Checking deployment artifacts other than the QEMU harness.
- Harnesses for C, Zig, and assembly.
- Worst-case and input-independent instruction-count theorems.
