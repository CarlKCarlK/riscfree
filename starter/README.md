# riscfree starter

Prove that the machine code the Rust compiler produces meets a
specification, using Lean and the Sail RISC-V model.

The starter holds one Rust function, `popcount128`, which counts the one bits
in four 32-bit words:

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

The starter ships it fully verified: a reviewed Lean statement of its
specification, and a proof, checked by Lean's kernel, that the exact linked
machine code of the compiled function meets that statement on the Sail RISC-V
model. Start by checking that everything works, then remove the proof and
rebuild it yourself with a coding agent:

```bash
just verify                   # every check passes
just reset-proof popcount128  # remove the statement, proof, and approval
just prove                    # now fails: popcount128 is not verified yet
```

With the agent, you write a new statement of the specification, review and
approve it, and prove it. `git restore proof` brings back the original.

You work in `routines/` (Rust and test cases) and `proof/Routines/` (Lean).
Coding agents should start with [`AGENTS.md`](AGENTS.md). People should also
read [`docs/proof-guide.md`](docs/proof-guide.md). You should not need to
open `infrastructure/`.

## Set up

The starter needs Rust, Lean, Python 3, QEMU, and a few build tools. These
instructions have been tested on x86-64 Ubuntu, including Ubuntu under WSL 2.
Other Linux distributions should work with equivalent packages. macOS and
native Windows are untested (the recipes use `bash` 4 and GNU `time`); on
Windows, use WSL 2. The steps are safe on an everyday development machine:
they install only what is missing, and change no global Rust or Lean
defaults.

1. Install the system packages (on Debian or Ubuntu):

   ```bash
   sudo apt-get update
   sudo apt-get install -y git curl ca-certificates build-essential \
       python3 binutils time qemu-system-misc
   ```

2. Install the Rust and Lean toolchain managers, if you do not have them:

   ```bash
   if ! command -v rustup >/dev/null; then
       curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain none
   fi
   if ! command -v elan >/dev/null; then
       curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
   fi
   export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
   ```

3. Clone the repository into your Linux home directory and change into it.
   (Under WSL 2, avoid `/mnt/c`, which is much slower.) To keep your work in
   your own GitHub repository, first make a copy with GitHub's
   **Use this template** button and clone that instead.

   ```bash
   cd ~
   git clone https://github.com/CarlKCarlK/riscfree-starter.git
   cd riscfree-starter
   ```

4. From inside the repository, install the pinned Rust toolchain, and `just`
   if you do not have it. `rust-toolchain.toml` and `lean-toolchain` select
   Rust 1.100.0 (with the RV32 targets and `llvm-tools`) and Lean 4.28.0-rc1
   for this directory only, so these commands fail with "no default is
   configured" if run anywhere else.

   ```bash
   rustup toolchain install --profile minimal --no-self-update
   if ! command -v just >/dev/null; then
       cargo install just --locked --version 1.58.0
   fi
   ```

   If `just --version` reports a version older than 1.58, run the
   `cargo install` line anyway. Lean's toolchain installs itself on first use.

5. Build and check the infrastructure:

   ```bash
   just setup
   ```

   Then check everything, including the `popcount128` proof:

   ```bash
   just verify
   ```

Allow 16 GB of RAM and 16 GiB of free disk space. The first `just setup`
downloads Mathlib's precompiled cache and builds the Sail model, Pico FV, and
the shared RV32 proofs, which takes tens of minutes; later commands take a
few minutes.

## Three kinds of success

| Command | What passing means |
| --- | --- |
| `just setup` | The tools, the proof infrastructure, and the QEMU executable build and pass their own checks. It verifies no routine, and lists any that have no proof. |
| `just emulate` | The test cases pass under QEMU. Tests are evidence, not a proof. |
| `just prove` | Every routine is verified: each has an approved statement, a proof of it about the linked bytes, and a nonvacuity proof, and every check passes. |

After `just reset-proof`, `just prove` and `just verify` fail, and so does
the proof step of the repository's CI, until the routine is proved again.

## Commands

```bash
just setup                    # build and check the infrastructure; verifies no routine
just emulate                  # run the test cases under QEMU
just disasm popcount128       # a routine's linked words and disassembly
just draft-table popcount128  # draft a routine's Lean instruction table
just statement NAME           # print a statement for review
just approve-statement NAME   # reviewers only: approve a statement
just reset-proof popcount128  # remove a routine's proof, to rebuild it
just prove                    # verify every routine
just verify                   # everything CI checks: just prove, then just emulate
just kernel-check 2           # replay every proof through Lean's kernel, two workers
```

## How it works

- `routines/` is an ordinary `no_std` Cargo crate. The QEMU harness's build
  script compiles it straight to an object for `riscv32im`, with no
  compressed instructions, as the pinned Sail model requires, and links it.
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

Where you work:

| Path | Contents |
| --- | --- |
| `routines/src/lib.rs` | the Rust functions to verify |
| `routines/cases.rs`, `routines/cases/` | their test cases, which `just emulate` runs |
| `proof/Routines/` | each routine's table, statement, proof, and nonvacuity, and the approved statements |
| `proof/Routines.lean` | the registry of verified routines |
| `docs/` | the proof guide |

What supports it:

| Path | Contents |
| --- | --- |
| `proof/Riscfree/` | the shared RV32 proof infrastructure |
| `infrastructure/` | the QEMU harness, the compilation helper, the checks, and `RISCFREE_EXPORT.toml` |
| `justfile` | the commands |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `rust-toolchain.toml` | the pinned Lean project and toolchains |

The starter's version is in `lakefile.toml`.
`infrastructure/RISCFREE_EXPORT.toml` records the version and commit of
riscfree it was exported from.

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
