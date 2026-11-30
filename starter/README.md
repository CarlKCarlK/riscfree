# riscfree starter

Prove, with Lean, that the machine code the Rust compiler produced is
correct: not the Rust source, but the exact linked bytes, run on a formal
model of a RISC-V processor.

The starter comes with one fully verified function, `popcount128`, which
counts the one bits in four 32-bit words:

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

Check that it works, then delete the proof and rebuild it with your own AI
coding agent.

## Start

Everything you need is in a prebuilt container: the pinned Rust and Lean
toolchains, QEMU, and the Lean libraries, already compiled. Pick one way to
run it.

**GitHub Codespaces** (nothing to install):
[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/CarlKCarlK/riscfree-starter)
Choose a 4-core machine. When the terminal opens, run `just verify`.

**VS Code with Dev Containers** (needs Docker; on Windows, the experimental
[WSL Containers](docs/wsl-containers.md) may also work): install the Dev
Containers extension, clone this repository (or your copy of it, made with
**Use this template**), open the folder, and choose **Reopen in Container**.
Then run `just verify` in the terminal.

**Command line** (needs Docker):

```bash
git clone https://github.com/CarlKCarlK/riscfree-starter.git
cd riscfree-starter
docker run --rm -it --user "$(id -u):$(id -g)" -v "$PWD:/workspace" \
    ghcr.io/carlkcarlk/riscfree-starter:0.1.0
just verify   # inside the container
```

The first start downloads about 4 GB once and copies 8 GB of compiled Lean
libraries into the checkout's `.lake` folder; then `just verify` takes a few
minutes. Your files stay in your checkout, owned by you. To install the tools
yourself instead, see [docs/native-install.md](docs/native-install.md).

## What `just verify` checks

- The Lean proof shows that the 28 linked instructions of `popcount128`,
  run on the Sail RISC-V model, return the number of one bits, write no
  memory, and return to the caller.
- The statement of that theorem is the one a person reviewed and approved;
  any change to it needs a new approval.
- The executable holds exactly the proved bytes.
- The proof uses only Lean's standard axioms and the model's declared stubs,
  and the theorem's premises can all hold.
- The function passes its tests under QEMU.

## Rebuild the proof with AI

```bash
just reset-proof popcount128   # remove the statement, proof, and approval
just prove                     # now fails: popcount128 is not verified yet
```

Then ask your coding agent (Claude Code, Codex, or another) to verify
`popcount128`. It follows [`AGENTS.md`](AGENTS.md): it drafts a Lean statement
of the specification and stops for you to review and approve it with
`just approve-statement`, then writes the proof until `just verify` passes.
`git restore proof` brings back the original.

## Commands

| Command | What it does |
| --- | --- |
| `just verify` | Everything: `just prove`, then the tests under QEMU |
| `just prove` | Verify every routine; fails while any is unproved |
| `just emulate` | Run the tests under QEMU (tests are not a proof) |
| `just setup` | Build and check the infrastructure; verifies no routine |
| `just disasm popcount128` | Show a routine's linked machine code |
| `just draft-table popcount128` | Draft a routine's Lean instruction table |
| `just statement NAME` | Print a statement for review |
| `just approve-statement NAME` | Reviewers only: approve a statement |
| `just reset-proof popcount128` | Remove a routine's proof, to rebuild it |
| `just kernel-check` | Replay every proof through Lean's kernel |

## Learn more

- [docs/proof-guide.md](docs/proof-guide.md): how the proofs work.
- [docs/assurance.md](docs/assurance.md): what is trusted, what the prebuilt
  container means for that, and how to rebuild and check everything yourself.
- [docs/native-install.md](docs/native-install.md): installing without a
  container.
- [AGENTS.md](AGENTS.md): instructions for coding agents.

You work in `routines/` (Rust and tests) and `proof/Routines/` (Lean);
`infrastructure/` holds the build, the checks, and the container.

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
  [QEMU](https://www.qemu.org), [just](https://github.com/casey/just),
  [GitHub Actions](https://docs.github.com/en/actions),
  [GitHub Codespaces](https://github.com/features/codespaces), the
  [GitHub Container Registry](https://docs.github.com/en/packages),
  [Docker](https://www.docker.com), and
  [Dev Containers](https://containers.dev).
- [riscfree](https://github.com/CarlKCarlK/riscfree), the research project
  this starter is exported from.

Licensed under either the [MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE)
license, at your option.
