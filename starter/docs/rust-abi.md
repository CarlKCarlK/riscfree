# Verify an ordinary Rust ABI entry

Use the ordinary Rust type and calling convention where the Rust API calls
for them. Give a method the stable exported name used by the verification
registry with `#[unsafe(export_name = "…")]`. Native tests and the Cargo
QEMU harness call the library directly. Inspect `just disasm NAME` to
confirm that the caller reaches the exported body whose code is being
checked. If it inlines the method, inspect which body and call path the
verification task needs before adjusting the fixture.

Document the compiler version, RV32IM target, and release profile. Derive
entry registers, result representation, field layout, alignment, and any
callee stack use from the actual compiled code. The normal Rust ABI and
layout can vary with the toolchain, types, or optimization profile. A
symbol name alone supplies no layout or calling-convention guarantee.

Check the final linked image, including relocations, compiler helpers,
their cumulative stack use, and the checked constant-data section. The
shared contract grants access to checked constant data and the declared
stack range. Review how those implicit permissions interact with the
routine's input-dependent caller permissions. Rerun the exact ELF check and
review any affected statement before trusting a changed build. See
[Specification review](proof-guide.md#specification-review). The
[reader workflow guide](reader-workflow.md#ask-an-outside-agent-for-advice)
shows how to share a selected disassembly and matching verification log.
