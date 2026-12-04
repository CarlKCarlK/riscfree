# Checked continuations and snapshot boundaries

This increment follows the [approved reader design](https://github.com/CarlKCarlK/riscfree/blob/6c87449/docs/symbolic-reader-findings.md).
It uses pinned Lean 4.28.0-rc1 and ordinary checked Sail steps.

## Reproduced failures

- Simplifying the stack decrement's entire `toNat` expression before
  `omega` hit kernel deep recursion in 1.60 s. It still failed with
  `--tstack=400000`, taking 108.97 s through Lake. Naming the immediate's
  natural value explicitly passed in 0.37 s with the default thread stack.
- The original `symbolic_alu` reported an opcode or update mismatch for
  ADDI with an unknown snapshot. The new fallback identifies the
  unresolved endpoint. Giving the existential its snapshot witness passes.
- Restoring the unsuccessful tactic order in both exits of the reader's
  entry block reproduced two elaborator recursion-depth errors after
  81.86 s. Simple chains of 10, 24 and 40 writes with a direct observation
  all passed. The first isolated snapshot control hit its 90 s cutoff.
  A rerun with a 180 s cutoff passed in 83.29 s.
- The archived 128-bit shift failure involved an inserted 32-bit
  coercion. A minimal two-word example passed with and without a width
  ascription, so it does not reproduce the archived failure.

The times include startup and imports where used. Logs are under
`~/deldir/riscfree-symbolic-execution-research/`.

## Findings

- `Reaches` composes a checked fixed-count prefix with a continuation
  whose length becomes known later. `Reaches.bindSnapshot` transports
  the endpoint equality when naming the memory and registers. The first
  integration attempt failed on the equivalent dependent pattern.
- The second integration attempt left the intermediate machine
  unresolved with `refine`. Use `apply Reaches.prepend (count := n)` with
  a literal and prove the `symbolic_run` block first.
- `Symbolic.withNamedRegisters` works on any proposition about a
  synchronized machine. Its pointwise agreement describes the actual
  register file at the same PC and memory. The two immediate bridges
  convert encoded RV32 offsets to natural addresses given a closed
  immediate equation and explicit representability bounds.
- The reader adaptation groups ten shift/OR edges and six mixed ascent
  edges into fixed blocks. The byte-store, byte-load, and jump retain the
  same explicit proof evidence. The outer return guard, induction,
  specification and coverage theorem are the archived reader's.

This experiment compares failure modes and bookkeeping on an existing
proof. An independent construction trial is still needed to measure
the impact on fresh proof attempts. The insertion experiments stay held
out.

## Measured changes

Three paired single-core attempts at the immediate proof failed 3/3 with
a median of 1.21 s. The explicit natural-value control passed 3/3 at
a median of 0.23 s. The new checked immediate bridge passed 3/3 at
a median of 0.20 s, including the import. Compare success and failure
before interpreting the short elapsed times.

In the exact reader proof, individual prefix applications fell from 44
to 28, with two fixed-count blocks replacing the remaining 16
applications. The correctness modules went from 1,227 to 1,160 lines.
The complete proof passed `just verify verbose` in 59.759 s and replayed all 54 modules
independently. The
verified ELF was byte-identical to the baseline, and the approval,
statement, code table, and coverage source were unchanged. The
declaration audit reached the existing 72 axioms.

The construction log includes the failed prototype and integration
attempts. In particular, snapshot and intermediate-state inference
still failed until their parameters were fixed in the proof. The
loop test proves induction over checked back-edge and exit blocks, and
the existing linked fixtures witness both branch outcomes. The
exploratory single-proof countdown hit the default recursion limit
when Lean tried to elaborate its branch endpoint through a synchronized
machine. Its scratch attempts are retained in the local diagnostics.
The regressions reject stale word contents after an overlapping byte store,
an unproved no-wrap address, and a false register observation. Changing
the ascent jump endpoint in a scratch proof was rejected. A separate
wrong child return probe hit its 150 s timeout, so it is inconclusive as
a diagnostic test. The counts measure fewer handoffs and a reproduced failure removed under
controlled conditions. The elapsed times from the branch build and
archive verification are not a matched construction-time comparison.

## Reproduction

From the research checkout:

```bash
lake build InstructionTests.SymbolicBlocks
lake env lean --tstack=400000 --run scripts/KernelCheck.lean \
  Riscfree.RV32.Address Riscfree.RV32.Symbolic Riscfree.RV32.SymbolicContinuation \
  InstructionTests.SymbolicBlocks
```

Set `archive` to a built, unmodified clone of reader archive `51d2a53`
and `probes` to a new directory. The extractor reads Lean text from
Git objects without executing archived commands.

```bash
python3 -B experiments/symbolic-execution/continuations/probe_failures.py "$archive" "$probes"
lean "$probes/ImmediateFailure.lean"  # expected kernel recursion error
lean "$probes/ImmediateControl.lean"
(cd "$archive" && lake env lean "$probes/ReaderSnapshotFailure.lean")  # expected recursion errors
(cd "$archive" && lake env lean "$probes/ReaderSnapshotControl.lean")
lake env lean experiments/symbolic-execution/continuations/UnknownEndpoint.lean  # expected endpoint error
```

Run `just verify` in a second disposable clone of `51d2a53` and save its
baseline log. With `trial` set to that clone, run:

```bash
set -euo pipefail
python3 -B experiments/symbolic-execution/continuations/adapt_reader.py "$trial"
for module in Address Symbolic SymbolicContinuation; do
  cp "proof/Riscfree/RV32/$module.lean" "$trial/proof/Riscfree/RV32/"
done
(cd "$trial" && just verify verbose && just kernel-check 2)
```
