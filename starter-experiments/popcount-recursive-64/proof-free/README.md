# Recursive popcount128 proof experiment (64-byte stack budget)

This workspace holds a recursive implementation of `popcount128` in
`src/lib.rs` and the starter's approved Lean specification, with its 64-byte
stack budget, in `proof/Routines/Popcount128/Spec.lean`, but no proof. The registry in
`proof/Routines.lean` starts empty.

Preserve the Rust code, the specification, and the approval record during
the experiment.

- `just setup` checks the infrastructure and builds the RV32IM harness.
- `just test` runs the native tests; `just emulate` runs them in QEMU.
- `just verify` requires a registered, linked certificate for each export.
  Until one exists, it reports that the approval for `popcount128` is unused.
- `just --list` shows the other commands.

The [proof guide](docs/proof-guide.md) describes correctness certificates,
counterexample certificates, and the verification workflow.
[AGENTS.md](AGENTS.md) gives the rules for coding agents.

This workspace's single commit is its baseline: `just reset-experiment`
returns to it without `just mark-baseline`.
