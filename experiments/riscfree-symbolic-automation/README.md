# Symbolic automation follow-up

This experiment starts from assignment commit `1ff8e0a8fd6e2a984f00a5ac5e2bde8ccdcc8f60`
on `symbolic-automation`, using Lean 4.28.0-rc1. The previous
[continuation milestone](../symbolic-execution/continuations/README.md)
replaced 16 of 44 single-edge handoffs in an existing recursive popcount
proof. It hit separate problems in endpoint inference, register projection,
and large sign-extension terms. Fresh proof construction remains unmeasured.

## What the shared layer covers

`symbolic_run` composes one-instruction proofs into a finite
`LinkedTrace`. `WordContext` supplies checked fetch and decode facts.
`symbolic_alu` applies existing Sail step lemmas and accepts an explicit
`Writes` proof for a custom snapshot. `symbolic_pure` specializes this
to a concrete snapshot and leaves the two stack bounds as premises.
`Reaches` composes a finite prefix with branch, loop, or recursive
continuations. It leaves invariants and induction measures to the routine
proof. Word and byte edges also leave policy and memory facts for callers.

The RangeInsert DeleteExtra proof has handwritten AND, SUB, and XORI
edges. SortedMap and RangeInsert have handwritten AUIPC edges. Each
instruction already has a shared Sail rule. The prototype exposes these
four rules through the existing tactics. It keeps the AUIPC value in
Sail's form, including both the linked base and relative PC, and lets
the caller rewrite the value separately if necessary.

`symbolic_regs` uses two projection lemmas for snapshot writes. It
discharges comparisons between literal register indices by decision and
uses an available disequality for symbolic indices. Keeping this
normalization local gives the caller control over which register
observations are exposed to arithmetic tactics.

## Benchmark design

- The three paired trace goals use the SUB/XORI/ADD sequence and an AND
  from [RangeInsert DeleteTable](../../proof/RangeInsert/DeleteTable.lean),
  and AUIPC at a nonzero relative PC from
  [SortedMap Insert Table](../../proof/SortedMap/Insert/Table.lean).
  The small images use the published words and decode entries, with
  addresses rebased to isolate the measured edges. Each pair has the
  same statement and checked context. The manual baseline already reuses
  the generic Sail rules and concrete snapshot writes.
- Five conversion and address goals and two register goals compare explicit
  proofs, default `grind`, a small locally registered rule set, and
  explicit `grind only` lists. Where a baseline ends in `omega`, a
  second control changes only that final tactic to `grind only`.
  A second environment removes the registered `BitVec.toNat_add` rule.
- The runner records discovery failures and times successful proof bodies
  with warm imports and deterministic shuffled order. The elaboration
  timer measures the declaration command, including Lean's initial
  checking. Independent replay checks the exported declaration and its
  local dependencies in a fresh environment of the same imports. Replay
  timing excludes import loading and axiom collection. The module checker
  and repository axiom audit run separately. Proof size is the number of
  nonempty lines and characters in each tactic body, including local
  preparation.

## Results

Median times in milliseconds over seven trials with the normal rule set.

| Trace | Proof lines, manual → symbolic | Elaboration, manual → symbolic | Kernel replay, manual → symbolic |
| --- | ---: | ---: | ---: |
| RangeInsert SUB, XORI, ADD | 22 → 3 | 236.40 → 506.31 | 17.85 → 20.66 |
| RangeInsert AND | 5 → 2 | 98.11 → 167.83 | 11.33 → 9.29 |
| SortedMap AUIPC | 5 → 2 | 55.93 → 132.24 | 5.27 → 6.41 |

Across the three matched statements, proof bodies went from 32 to 7
lines. Automated elaboration took 1.7–2.4× as long. Kernel replay cost
varied by 1–3 ms in either direction. Each trace pair reached the same
72 axioms, Lean's three standard axioms and the 69 existing Sail extern
stubs. The witness checks decode each concrete table, supply an actual
machine and stack configuration, invoke the measured symbolic proof,
and check the destination register. All three witnesses passed
independent kernel replay.

All 413 successful timed declarations passed independent kernel replay.
The benchmark modules also passed the repository module replay and
axiom audit. `InstructionTests.SymbolicBlocks` built successfully and
replayed with `Symbolic` and `SymbolicContinuation` in 35.47 s.

| Method | Goals closed | After removing `BitVec.toNat_add` from the default rule set |
| --- | ---: | ---: |
| Explicit bridge or register projection | 7/7 | 7/7 |
| Default `grind` | 4/7 | 0/7 |
| `grind` with six local rules | 6/7 | 5/7 |
| Goal-specific `grind only` | 6/7 | 6/7 |
| Same preparation with `grind only` in place of `omega` | 4/4 | 4/4 |
| `symbolic_regs` | 2/2 | 2/2 |

The local rules added snapshot write observations and preserved five
successes after removing the default rule. The signed popcount stack
decrement remained sensitive to that removal. Its explicit immediate
bridge and `omega` took 15.08 ms to elaborate and 21.01 ms to replay.
The same preparation with `grind only` took 68.28 ms and 16.22 ms.
The direct `grind only` list for that goal failed in both environments.

The offset-23 stack spill was the one goal that the local rule set
missed in both environments. An explicit list using
`!StackRange.fits` closed it in one line, compared with five for the
explicit normalization. Elaboration grew from 20.66 ms to 269.09 ms
and replay fell from 31.75 ms to 9.89 ms. The register examples took
4.56–10.54 ms with explicit projections and 5.19–11.16 ms with
`symbolic_regs`. Each has one proof line. The tactic reduces their
bodies from 45 and 52 characters to 13.

The measurements cover selected obligations and one rule-database
perturbation. Full-routine build time and fresh reader construction
time remain unmeasured. The first calibration exposed
invalid uses of `decide` in the handwritten controls and the second
exposed an axiom-array parsing error in the runner. Both diagnostics
are retained alongside the final discovery, timing, replay, and audit
logs under `~/deldir/riscfree-symbolic-automation/`.

## Integration proposal

Keep the opcode additions and the local register simplifier small enough
to review independently. For the next proof, try the shared tactic before
generating per-instruction wrappers. Use explicit address bridges and
`omega` as the default. Choose an explicit `grind only` list when the
shorter proof justifies the added elaboration cost. Keep the curated
rules local to experiments. Keep policy, alignment, and no-wrap facts
visible at the block boundaries.

The historical RangeInsert generator combines opcode parsing with the
routine's snapshot record fields, platform facts, and memory-policy
premises. Generalize the production of checked fetch/decode facts first,
using the existing table drafter's `facts` mode. Draft proof summaries
from those facts only where a routine needs a custom register view or an
instruction outside the shared tactic. Independent modules can split
future large sets of generated facts at block boundaries. The existing
RangeInsert proof modules are outside this prototype.

A fresh construction trial is needed to measure proof-authoring time,
failed attempts, and the cost of adapting custom register views.

For coverage, `Concrete.Initial.Layout` already bundles layout and
allocation separation, and `Initial.admissible` turns those facts and
the routine's input binding into a concrete admissible call.
`WitnessOverlay` supplies hit and miss lemmas for a fixed run of words.
The published popcount coverage still splits arbitrary inputs into
words and proves that the memory view reconstructs the original input.
That binding proof is a candidate for comparison in the separate
full-domain coverage analysis.

## Whole-routine follow-up

The published SWAR popcount module supplies a matched full-proof
comparison, including build and independent replay timings.
[Whole-routine benchmark](whole-routine/README.md)

## Reproduction

Run from the assigned worktree after applying this prototype.

```bash
set -euo pipefail
logs="$HOME/deldir/riscfree-symbolic-automation/results"
mkdir -p "$logs"
nice -n 19 ionice -c3 taskset -c 24-31 lake build InstructionTests.SymbolicBlocks
nice -n 19 ionice -c3 taskset -c 24-31 lake env lean --tstack=400000 --run \
  scripts/KernelCheck.lean Riscfree.RV32.Symbolic Riscfree.RV32.SymbolicContinuation \
  InstructionTests.SymbolicBlocks
nice -n 19 ionice -c3 taskset -c 24-31 python3 -B \
  experiments/riscfree-symbolic-automation/benchmark.py --trials 7 \
  --work "$HOME/.cache/riscfree-symbolic-automation/benchmark" --logs "$logs"
```
