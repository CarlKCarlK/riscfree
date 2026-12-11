# riscfree starter

Prove, with Lean, that the machine code the Rust compiler produced is
correct: not the Rust source, but the exact linked bytes, run on a formal
model of a RISC-V processor.

The starter comes with one fully verified function, `popcount128`, which
counts the one bits in four 32-bit words:

```rust
#[unsafe(no_mangle)]
pub extern "C" fn popcount128(words: &[u32; 4]) -> u8 {
    let mut total = 0u8;
    for word in words {
        total += word.count_ones() as u8;
    }
    total
}
```

At most 128 one bits contribute to the count, so it fits in a byte.

Check that it works, then delete the proof and rebuild it with your own AI
coding agent.

## Start

Pick one way to get the pinned Rust and Lean toolchains, QEMU, and the
compiled Lean libraries. The first three use a prebuilt container image, so
there is nothing to compile; your files stay in an ordinary Git checkout.

| Way | You need | Status |
| --- | --- | --- |
| [GitHub Codespaces](docs/codespaces.md) | a GitHub account and a browser | untested |
| [Docker](docs/docker.md) | Docker, Git | tested on Linux (CI) |
| [WSL Containers](docs/wsl-containers.md) | Windows with WSL 3 | experimental (tested on one desktop) |
| [Native installation](docs/native-install.md) | Linux (or WSL 2), about 30 minutes of building | tested on Ubuntu and WSL 2 |

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/CarlKCarlK/riscfree-starter)

Every way ends the same: a terminal in which you run

```bash
just verify
```

It takes a few minutes. Look for `verify: PASS` at the end. Each stage
reports its result, and the final line gives the location of the full logs
under `target/checks/logs/`. Run `just verify verbose` to see the diagnostics
in the terminal, including unrestricted axiom paths. See
[docs/updating.md](docs/updating.md) to update later.

If you already use Docker, this is all you need:

```bash
git clone https://github.com/CarlKCarlK/riscfree-starter.git
cd riscfree-starter
docker run --rm -it --user "$(id -u):$(id -g)" -v "$PWD:/workspace" ghcr.io/carlkcarlk/riscfree-starter:0.1.14
```

**We recommend VS Code** with any of these: it gives you Lean's and Rust's
editor support and a terminal inside the container, on your checkout. See
[docs/vscode.md](docs/vscode.md); Codespaces is VS Code already.

**Resources:** with a container, allow about 20 GB of free disk space (a 4 GB
download that unpacks to about 13 GB, about 550 MB per checkout for the
starter's compiled build while sharing the ~8.6 GB of Lean dependencies from the
image, and working space) and give the container at least 12 GB of
memory. Rebuilding everything from source, as a native installation does the
first time, needs 16 GB.

## What `just verify` checks

- The Lean proof shows that the 28 linked instructions of `popcount128`,
  run on the Sail RISC-V model, return the number of one bits and return to
  the caller. The statement allows the routine to read only the four input
  words and its stack, and to write only within a reviewed stack budget of
  64 bytes below the stack pointer. A separate theorem proves this
  implementation's own stack requirement, 0 bytes, which `just verify`
  reports beside the budget. The caller must leave the budget free.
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
An implementation change can reuse the same approval.
`git restore proof` brings back the original.

See the [reader workflow guide](docs/reader-workflow.md) to retire an
obsolete approval, ask an outside advisor, or start a separate Git project.

## Other experiments

Each release also publishes proof-free experiments: other routines with
approved specifications, each in its own single-commit Git repository.

```bash
just experiment                  # list them
just experiment popcount         # a proof-free popcount128 workspace in ../popcount
```

See [docs/experiments.md](docs/experiments.md), including how to keep an
independent attempt away from existing proofs.

## Start each experiment from the same baseline

Once, in a clean checkout where `just verify` passes, record it as the
baseline:

```bash
just mark-baseline   # runs just verify, then tags this commit experiment-baseline
```

(A checkout of a release tag `v<version>` matching `VERSION` uses that
tag when there is no `experiment-baseline`.) After each experiment, return to
it:

```bash
just reset-experiment           # archive this experiment locally, then reset
just reset-experiment discard   # reset without an archive, for throwaway runs
```

It shows what changed, asks you to type `reset` (or `discard`), archives the
experiment as the local Git ref `refs/experiments/<date-time>` (unless you
discard it), and restores the baseline's Rust code,
proofs, instruction tables, statements, approvals, and infrastructure. Files
the experiment added are removed; Git-ignored build output (`.lake`,
`target/`) stays, so only what differs is rebuilt, and `just verify` passes
without a new approval. It works offline. It neither archives nor removes
hidden files and directories at the top of the checkout that Git does not
track, such as `.vscode/`, `.env`, and coding agents' project settings, which
can hold credentials; it keeps your working copy of
`.devcontainer/`; and it leaves everything outside the checkout alone,
including your extensions, agent sign-ins, and conversation history.

An archive is not a branch, so `git push` (even `--all` or `--tags`) never
sends it. List archives with `git for-each-ref refs/experiments`, inspect one
with `git log -p refs/experiments/<date-time>`, keep one as a branch with
`git branch <name> refs/experiments/<date-time>`, and delete one with
`git update-ref -d refs/experiments/<date-time>`.

Both commands are for you to run at your own terminal; coding agents are told
never to run them. The typed confirmation protects against accidents; it is
not a security boundary.

Start a new AI conversation for each independent experiment, so that what the
agent learned earlier does not carry over.

## Commands

| Command | What it does |
| --- | --- |
| `just verify` | Verify the proofs and run QEMU tests, with concise stage results |
| `just verify verbose` | Run the same checks and print all diagnostics |
| `just prove` | Verify every routine; fails while any is unproved |
| `just test` | Run the tests natively with `cargo test` (tests are not a proof) |
| `just emulate` | Run the same tests on the RISC-V code, under QEMU |
| `just setup` | Build and check the infrastructure; verifies no routine |
| `just disasm popcount128` | Show a routine's linked machine code |
| `just draft-table popcount128` | Draft a routine's Lean instruction table |
| `just check-specs` | Check specifications, `proof/Riscfree/Spec/`, and `proof/Routines/Composition/` without machine-code proofs |
| `just review-statement popcount128` | Show specification and shared contract changes since approval |
| `just statement NAME_OR_PATH` | Print the specification and shared contract for review |
| `just approve-statement popcount128` | Reviewers only: approve behavior and input coverage |
| `just reset-proof popcount128` | Remove a routine's proof, to rebuild it |
| `just experiment [name]` | List experiments, or create a proof-free experiment checkout |
| `just reset-experiment [discard]` | You only: archive (or discard) this experiment and restore the baseline |
| `just mark-baseline` | You only: verify this clean commit and make it the baseline |
| `just kernel-check` | Replay every proof through Lean's kernel |

## Learn more

- [docs/specification-metaprompter.md](docs/specification-metaprompter.md): give this prompt to a conversational AI to guide you through developing English and Lean specifications and generating prompts for your coding agents.
- [docs/proof-guide.md](docs/proof-guide.md): how the proofs work.
- [docs/compiler-helpers.md](docs/compiler-helpers.md): citing reusable compiler-helper certificates (such as `memmove`) in non-leaf routines.
- [docs/assurance.md](docs/assurance.md): what is trusted, what the prebuilt
  container means for that, and how to rebuild and check everything yourself.
- [docs/native-install.md](docs/native-install.md): installing without a
  container.
- [docs/container.md](docs/container.md): how the container image is built,
  and how to change it.
- [Supported instructions](docs/supported-instructions.md) lists the RV32IM subset and its execution assumptions.
- [AGENTS.md](AGENTS.md): instructions for coding agents.

You work in `src/lib.rs` (Rust), `tests/integration.rs` (its tests), and
`proof/Routines/` (Lean); `infrastructure/` holds the build, the checks, and
the container.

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
