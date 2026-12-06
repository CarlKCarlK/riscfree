# Whole-routine SWAR popcount benchmark

The published `popcount128_swar` certificate checks the full 76-step
machine trace, including setup, four word iterations, return, memory
preservation, and the register frame. The baseline is
`proof/PopcountSwar.lean` at
`618791153ca2b3ca03feecaf994cd3909feef4ed`. The source matches the file
on `origin/main` at `376e0e6cb616326604226e31e27f699da548d507`.
[Published Lean proof](../../../proof/PopcountSwar.lean)

The candidate imports `Riscfree.RV32.Symbolic` and uses `symbolic_alu`
in 20 of its 28 instruction proofs. A local adapter passes each indexed
fetch and decode proof together with the routine's existing
`advance [viewPc, atPC]` update. Four ANDs and one SUB require the new
opcode support. The other 15 use cases already supported by
`symbolic_alu`. LUI, load, multiply, branch, and return retain their
explicit step rules. The custom snapshot, instruction table, and every
theorem statement are identical. The full setup, loop, exit, and correctness
proofs after the per-instruction section are identical.
[Exact candidate patch](PopcountSwar.patch)

## Proof size

| Measure | Handwritten | Symbolic | Reduction |
| --- | ---: | ---: | ---: |
| Entire module lines | 719 | 698 | 2.9% |
| Instruction proof section code lines | 153 | 129 | 15.7% |
| Instruction proof section code characters | 10,491 | 7,673 | 26.9% |

Section counts include theorem statements and the new adapter. They
exclude comments and blank lines. The character count also excludes
leading and trailing whitespace. The whole-module count includes the
new import and every unchanged line.

## Timing method

Each sample builds all declarations in the routine's Lean module from
source, including its decoder and the mathematical proof. Each sample
then independently replays all declarations in that module against its
imports. These are elapsed times, including startup and import loading.
The two cases have the same module name and use separate output
directories with the same pinned Lean 4.28.0-rc1 dependency cache.
Three paired trials run sequentially with alternating case order on the
assigned desktop CPUs 24–31 at low priority. The runner also compares
the final correctness declaration's printed axiom sets.

The measurements cover a complete proof module build with warm
dependencies. Clean dependency builds, linking, and fresh proof-authoring
time are outside the timing scope. This is an adaptation of an existing
proof and uses the checked source instruction table in both cases.

## Timing results

| Phase | Handwritten median | Symbolic median | Change |
| --- | ---: | ---: | ---: |
| Full routine module build | 108.43 s | 101.88 s | −6.55 s (−6.0%) |
| Independent module kernel replay | 39.47 s | 41.95 s | +2.48 s (+6.3%) |

| Trial | Build, handwritten / symbolic | Replay, handwritten / symbolic |
| --- | ---: | ---: |
| 1 | 115.36 / 101.88 s | 37.49 / 36.89 s |
| 2 | 108.35 / 101.44 s | 39.47 / 41.95 s |
| 3 | 108.43 / 124.67 s | 67.24 / 48.27 s |

The direction of the difference varied across the three pairs. These
samples establish the code-size savings and bound the observed runtime
tradeoff on this desktop. A consistent speedup or slowdown would need
more trials. Median peak build RSS increased from 8.39 to 8.74 GiB, and
median replay RSS increased from 7.20 to 7.55 GiB.

All six builds and module replays passed. The correctness
theorems reach the same 72 axioms. The guide example compiled with
warnings treated as errors. The initial scratch build selected an
incompatible Lean binary because it was outside the pinned worktree.
The benchmark copies the pinned toolchain file into both working
directories. Logs and CSV data are under
`~/deldir/riscfree-symbolic-automation/whole-routine/`.

## Reader guide

The guide includes a type-checked two-edge example over
`Concrete.Snapshot`. It composes AND and SUB, then uses `symbolic_regs`
to expose the actual destination value and the preserved stack pointer.
It also shows the call form for an existing custom `RegisterView`.
[Reader proof guide](../../../starter/docs/proof-guide.md#symbolic-blocks)

## Reproduction

From the assigned worktree with the prepared Lean cache:

```bash
set -euo pipefail
folder=experiments/riscfree-symbolic-automation/whole-routine
work="$HOME/.cache/riscfree-symbolic-automation/whole-routine"
logs="$HOME/deldir/riscfree-symbolic-automation/whole-routine/results"
mkdir -p "$logs"
nice -n 19 ionice -c3 taskset -c 24-31 bash "$folder/benchmark.sh" "$work" "$logs" 3 |
  tee "$logs/runner.log"
```

The runner saves individual build and replay logs, source hashes, timings,
peak resident memory, and axiom audit output under the supplied log path.
