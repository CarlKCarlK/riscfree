# riscfree starter

Prove that the machine code the Rust compiler produces meets a
specification, using Lean and the Sail RISC-V model.

You write a Rust function and an English specification. With a coding agent,
you write a Lean statement of the specification, have a person review it, and
prove it about the exact linked bytes of the compiled function. `just verify`
checks the proof, the axioms it uses, the reviewed statement, and that the
executable contains exactly the verified bytes, and then runs the function
under QEMU.

The included example verifies `add_wrapping_u32`, which returns
`left + right` modulo 2³². A good first exercise is a 128-bit population
count:

```rust
#[unsafe(no_mangle)]
pub extern "C" fn popcount128(words: &[u32; 4]) -> u8 {
    let mut total = 0u32;
    for word in words {
        total += word.count_ones();
    }
    total as u8
}
```

Coding agents should start with [`AGENTS.md`](AGENTS.md). People should also
read [`docs/proof-guide.md`](docs/proof-guide.md).

## Set up

On x86-64 Ubuntu, or Ubuntu under WSL 2, install the build tools, Rust, and
Lean. The pinned versions come from `rust-toolchain.toml` (Rust 1.100.0 with
the RV32 targets and `llvm-tools`) and `lean-toolchain` (Lean 4.28.0-rc1).

```bash
sudo apt-get update
sudo apt-get install -y git curl ca-certificates build-essential python3 binutils time qemu-system-misc
curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain none
curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
rustup toolchain install --profile minimal --no-self-update
cargo install just --locked --version 1.58.0
```

Allow 16 GB of RAM and 16 GiB of free disk space. The first `just prove`
downloads Mathlib's precompiled cache and builds the Sail model, Pico FV, and
the shared RV32 proofs, which takes tens of minutes; later runs take a few
minutes.

## Commands

```bash
just verify          # everything CI checks: just prove, then just emulate
just prove           # proofs, axioms, approved statements, linked bytes of both harnesses
just emulate         # run the test cases under QEMU
just kernel-check 2  # replay every proof through Lean's kernel, two workers
just disasm SYMBOL   # a routine's linked words and disassembly
just draft-table SYMBOL          # draft a routine's Lean instruction table
just statement NAME              # print a statement for review
just approve-statement NAME      # reviewers only: approve a statement
just run-esp32       # optional: flash the ESP32-C3 firmware and show its results
```

## Optional ESP32-C3 hardware

QEMU is enough for every exercise. To also run the routines on an ESP32-C3
board, install `espflash` (`cargo install espflash --locked --version 4.5.0`),
connect the board, and run `just run-esp32`. Each case prints a line, then
`PASS`.

The firmware links the same `routines` object as the QEMU harness, and
`just prove` checks its bytes too. `esp-hal` requires the
`riscv32imc-unknown-none-elf` target, which allows compressed instructions,
but the firmware's own code is compiled without them, so each call of a
verified routine leaves the word-aligned return address the theorems
assume. `scripts/check_call_sites.py` checks every call site in the linked
firmware, and rejects any routine whose address is taken, because an
indirect call cannot be checked statically.

## How it works

- `routines/` is an ordinary `no_std` Cargo crate. The QEMU harness's build
  script compiles it straight to an object for `riscv32im` (no compressed
  instructions, as the pinned Sail model requires) and links it.
- Each routine's proof starts from its instruction table, which
  `decode_table` checks against Sail's decoder in Lean's kernel. `just prove`
  checks that the table's words are exactly the linked bytes and that every
  control transfer resolves, and it rejects corrupted copies.
- Each statement lives in its own `Spec.lean`. A person approves it, and
  `just prove` fails if the statement, or any definition it uses, changes
  afterwards. A machine-checked nonvacuity proof shows that its premises can
  all hold.
- The proofs may use only Lean's three standard axioms and the Sail model's
  extern stubs. A source scan rejects `sorry`, `native_decide`, `bv_decide`,
  and other shortcuts.

The proofs trust the pinned Lean toolchain, the Sail model and its
translation, Pico FV, and Mathlib's official build artifacts. Interrupts and
hardware counters are outside the model. QEMU runs the code as a cross-check,
not as part of the proof.

## Layout

| Path | Contents |
| --- | --- |
| `routines/` | the Rust functions under verification |
| `cases/` | test cases shared by the QEMU harness and the firmware |
| `emulator/` | the QEMU harness |
| `proof/Routines/` | each routine's table, statement, proof, and nonvacuity |
| `proof/Routines.lean` | the registry of verified routines |
| `proof/Riscfree/` | the shared RV32 proof infrastructure |
| `scripts/` | the checks |
| `RISCFREE_EXPORT.toml` | the riscfree commit this starter was exported from |

## Credits

- The [Sail RISC-V model](https://github.com/riscv/sail-riscv), the formal
  specification of the processor, through its Lean translation
  [sail-riscv-lean](https://github.com/NethermindEth/sail-riscv-lean) and the
  [lean-sail](https://github.com/NethermindEth/lean-sail) library.
- [Pico FV](https://github.com/NethermindEth/pico-fv) by Nethermind, whose
  per-instruction equivalence theorems give the effect of each instruction.
- [Lean 4](https://lean-lang.org) and
  [Mathlib](https://github.com/leanprover-community/mathlib4).
- [riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm) by Verified
  zkEVM, whose axiom sweep and forbidden-tactic scan inspired the axiom audit
  and source scan.
- [ship-your-interpreter](https://github.com/BasisResearch/ship-your-interpreter)
  by Basis Research, whose decoder partial-evaluation technique inspired the
  kernel-checked Sail decoder.
- [Rust](https://www.rust-lang.org) and its `llvm-tools`,
  [QEMU](https://www.qemu.org), [just](https://github.com/casey/just), and
  [GitHub Actions](https://docs.github.com/en/actions).
- [riscfree](https://github.com/CarlKCarlK/riscfree), the research project
  this starter is exported from.

Licensed under either the [MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE)
license, at your option.
