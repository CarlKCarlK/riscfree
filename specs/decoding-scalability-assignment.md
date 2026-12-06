# Assignment: scalable Sail decoding proofs

<!-- TODO0 consider deleting this assignment once the work below is reviewed and integrated or abandoned. -->

Baseline: `624ff1c` on `starter-cargo-linking` (current shared
infrastructure, including allocation ownership). Branch
`decoding-scalability`, worktree
`../worktrees/riscfree-decoding-scalability`.

## Goal

Make Sail decoding proofs scale to large instruction tables and to
arbitrary future programs. The independent reader's 246-instruction memmove
table took 605 s to build its decoding proof. The canonical checklist item
is "Investigate decoding-proof scalability for large instruction tables"
under "Proof tooling and build time"; read it and the neighboring
`DecoderNormalForm` build-time item first.

## Investigate existing infrastructure first

- `proof/Riscfree/RV32/Decode.lean`, `DecoderNormalForm.lean`,
  `DecodeExamples.lean`, `Supported.lean`, `Fetch.lean`, and how
  routine instruction tables use them (for example the `RangeInsert`
  delete and insert tables and the RawVec instruction tables).
- `docs/supported-instructions.md`, `docs/build-performance.md`, and
  the `slowest-replays` notes in `justfile` and `verify.just`.
- `~/.cache/riscfree-decoder/` may hold earlier decoder build results.

Record which instruction types and fields already have parameterized
decoding results, and what per-word work a new program still needs.

## Questions

- Chunked tables: independently checked chunks composed into the full
  decoding fact, elaborated in parallel as separate Lake modules.
- Reusable decoding certificates for unchanged words or tables.
- A general verified decoder: parameterized theorems covering every
  encoding of each supported RV32IM (uncompressed) instruction type under
  the pinned machine configuration, proved once against Sail and reused.
- For each option: incremental cost per instruction, completeness over
  supported encodings, one-time cost, elaboration time, and kernel replay
  time.

Benchmark on a synthetic table of about 250 words drawn from the supported
instruction set, or a published routine's table of similar size.

## Rules

- Work only in this worktree, on this branch. Commit freely here; push the
  branch when useful. Do not merge, rebase onto, or push to `main`,
  `starter-cargo-linking`, release branches, or tags. Integration into the
  canonical candidate happens only after the owner and the maintainer
  (Chat 1) review a proposal.
- Do not modify any other worktree, including
  `../riscfree-starter-cargo-linking` and the primary checkout.
- Do not inspect or access the independent reader (CChat) workspace, its
  containers or volumes, or any BoundedVec solution, including the archived
  fixture under `starter-experiments/bounded-vec/`. Use
  separate benchmarks: published routines in this repository or synthetic
  goals.
- Do not change approved specifications (`Spec.lean` files,
  `approved-statements.txt`, approval snapshots) or the shared call
  contract, and never run `approve-statement`.
- Never grow the trusted base: no new axioms, `native_decide`, unchecked
  tables, or `sorry`. Report elaboration time and independent kernel
  replay time separately.
- Follow `AGENTS.md` and `~/.codex/AGENTS.md`. Read the canonical
  checklist with `git show origin/main:specs/todo.md`; this branch's copy
  is stale.

## Computational resources

The desktop (32 CPUs, 62 GB) is shared with the independent reader
experiment, the maintainer's approval and alpha work, and another research
agent. Do not use the laptop or its build queue.

- Run every Lean build, replay, and benchmark at low priority on your CPU
  slice: `nice -n 19 ionice -c3 taskset -c 16-23 <command>`. Use `-j 8` or
  fewer for `just kernel-check`.
- Build only the modules you need (`lake build <Module>`); avoid full
  `just prove` runs unless a result depends on it, and never run two heavy
  builds at once.
- This worktree has its own `.lake`, copied from `main` with the same Lake
  manifest and toolchain (Lean 4.28.0-rc1). Packages are prebuilt; Lake
  rebuilds only changed project modules. Do not share `.lake` with another
  worktree.
- Keep logs and scratch results under `~/deldir/riscfree-decoding-scalability/` and large outputs
  under `~/.cache/riscfree-decoding-scalability/`.

## Deliverables

1. A findings report in `experiments/riscfree-decoding-scalability/README.md`: what exists, what
   was measured (with exact commands and revisions), and options with costs.
2. A proposal for review before any substantial implementation. Prototypes
   are fine on this branch when they answer a measurement question.
3. Stop and report status, remaining work, and the recommended next step.

