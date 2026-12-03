# Lean proof automation pilot

The pilot uses the pinned Lean 4.28.0-rc1 toolchain
(`3b0f2862196c6a8af9eb0025ee650252694013dd`) on the
`lean-automation-pilot` branch based on main `14a00a15`. It covers nine
extracted obligations. The experimental files sit outside the production
Lake targets. The starter proof guide and reusable lemmas are recommendations
for a later change.

## Obligations

| Goal | Source and extraction |
| --- | --- |
| `outsideCode` | `proof/RawVec/Insert.lean:168`, `outsideCode.narrow`. An access contained in a wider access also misses the code. |
| `slotSucc` | `proof/RawVec/Insert.lean:207`, `Call.slotSucc`. Scaling an increment by the generic element width. |
| `slotMono` | `proof/RawVec/Insert.lean:213`, `Call.slotMono`. Existing proof exposes a multiplication monotonicity fact. |
| `slotFits` | `proof/RawVec/Insert.lean:248`, `slotFits`. Existing proof obtains both the slot ordering and the buffer bound before invoking arithmetic. |
| `headerOffset` | `proof/RawVec/Insert.lean:159`, `headerOffset`. Existing proof projects the header bound and removes two moduli. |
| `frameAddress` | `proof/SortedMap/Remove.lean:138`, `frameAddress`. Existing proof represents the wrapped RV32 addition as a bounded subtraction to avoid a documented kernel recursion failure. |
| `deniedStore` | `proof/InstructionTests/CounterexampleAccess.lean:53` at `1e92829`. The concrete address is outside the approved stack grant. |
| `recursiveStack` | `proof/InstructionTests/ConcreteOriginalRecursiveRun.lean:28` at `1e92829`. The two observed register reads are modeled as equalities for the same `Option (BitVec 32)`, preserving the register-value and full-budget lower-bound contradiction. |
| `disjointBelow` | `proof/Riscfree/RV32/CallContract.lean:135` at `1e92829`. The smaller stack range remains disjoint, used when transferring a full-budget caller to the budget in a hypothetical certificate. |

## Method

- The correctness pack imports the existing RawVec and sorted-map modules.
  The counterexample pack imports the existing starter specification from
  the concrete-witness worktree at
  `1e92829fdefaffa88a7f435ce5deb25c88a089fe`. Both worktrees use the same
  pin and byte-identical Lake manifests. The 14 package HEADs matched the
  lock in both caches. The counterexample cache had tracked changes to two
  Mathlib benchmark scripts and a Batteries README. The experiment reused
  cached imports, so clean rebuilding and replaying the entire import
  closure are outside these measurements.
- Every tactic starts from the extracted statement. The common
  `simp only` recipe for a goal is visible in `cases.py`. It exposes
  definitions or address representations. Named hints and explicit-bound
  proofs are counted separately. Baselines reuse the repository proof
  bodies or the corresponding extracted subproof.
- `lia` is the pinned standalone linear-integer tactic. The pinned
  syntax marks `cutsat` as its deprecated alias. `grind` also has
  normalization, E-matching and other solvers. The comparison uses Lean's
  default tactic limits, the repository's larger thread stack, and
  warning-as-error mode. See
  [the Lean tactic reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/).
- Discovery checks every attempt. The timing pass compiles each successful
  body under a fresh theorem name in seven seeded orders with asynchronous
  elaboration disabled. Reported elaboration measures the theorem command,
  including tactic execution and its synchronous kernel check, excluding
  imports and process startup. Proof length counts body lines and Unicode
  characters, including internal whitespace and excluding common
  indentation, signature, and `:= by`.
- A separate Lean process loads imports and replays each exported theorem
  with all of its same-module dependencies using the project's
  `LeanChecker.Replay` kernel API. Replay timing excludes imports,
  dependency collection and the axiom audit. The audit allows only
  `propext`, `Quot.sound`, and `Classical.choice` for these proofs and
  checks that a copied obligation does not depend on the original theorem
  it is benchmarking. The repository's unmodified `scripts/KernelCheck.lean`
  additionally replayed both complete generated modules.
- The run was serial on logical CPU 4 of an AMD Ryzen 9 7950X under WSL2.
  The sample was chosen to cover hard cases and memory representations.
  Timings compare extracted proof bodies under warm shared imports; the
  pilot provides no estimate of a project-wide build speedup.

## Results

The main matrix and its extra variants closed 33 of 108 attempts.
All 231 timed declarations replayed. The table gives the median across
the successful goals for each method, using each goal's median of seven
timing trials. Rows solve different subsets. Use the per-goal results for
timing comparisons.

| Method | Closed | Median body lines / characters | Elaboration (ms) | Replay (ms) |
| --- | ---: | ---: | ---: | ---: |
| Repository baseline | 9/9 | 3 / 71 | 6.14 | 12.57 |
| `simp only` alone | 0/9 | | | |
| Bare `omega`, `lia`, `grind`, or `grind only` | 0/9 each | | | |
| `simp only` then `omega` | 4/9 | 2 / 55.5 | 10.54 | 21.14 |
| `simp only` then `lia` | 3/9 | 2 / 49 | 12.76 | 19.60 |
| `simp only` then `grind` | 3/9 | 2 / 51 | 36.96 | 21.57 |
| `simp only` then `grind only` | 3/9 | 2 / 56 | 37.61 | 17.69 |
| `grind` with goal-specific hints | 5/9 | 1 / 26 | 125.03 | 17.73 |
| `grind only` with a tested suggestion, correctness pack | 3/3 | 1 / 24 | 104.36 | 17.59 |

After simplification, `outsideCode`, `slotSucc`, and `disjointBelow`
closed with all three solvers. `frameAddress` also closed with `omega`
after expressing it as a bounded subtraction and normalizing the literal.
The unnormalized goals retain operations behind definitions, bitvector
conversions and structure projections. `slotMono` needed the existing
multiplication monotonicity fact. The recursive counterexample still used
the existing Option equality and concrete arithmetic proof.

| Goal and variant | Body lines / characters | Elaboration (ms) | Replay (ms) |
| --- | ---: | ---: | ---: |
| `slotFits`, repository baseline | 3 / 107 | 12.76 | 13.73 |
| `slotFits`, `slotSucc` and `slotMono` followed by the buffer bound | 2 / 85 | 7.58 | 0.55 |
| `headerOffset`, repository baseline | 3 / 147 | 12.39 | 12.68 |
| `headerOffset`, project the bound, simplify, then `omega` | 3 / 79 | 29.20 | 23.30 |
| `headerOffset`, `grind [Header.fits]` | 1 / 19 | 360.82 | 24.31 |
| `headerOffset`, suggested `grind only` | 1 / 67 | 173.93 | 23.93 |
| `frameAddress`, repository baseline | 5 / 216 | 18.84 | 15.13 |
| `frameAddress`, bounded subtraction and explicit no-wrap side condition | 4 / 215 | 19.05 | 14.81 |
| `deniedStore`, repository `unfold` and `decide` | 2 / 33 | 3.01 | 0.48 |
| `deniedStore`, `grind` with range definitions | 1 / 45 | 203.32 | 2.35 |

The preliminary wrapped-frame attempt kept addition modulo `2 ^ 32`:

```lean
simp only [frameBase, BitVec.toNat_add,
  show (0xfffffff0#32).toNat = 4294967280 from rfl]
omega
```

At the same default limits Lean reported `(kernel) deep recursion detected`
after 61.6 s in the theorem command. This single failed trial is recorded
in `refined/Discovery_correctness.log` and excluded from the timed matrix.
Directly unfolding `frameBase` without the `toNat` rewrite left the goal
open with each bare solver.

## Stability and proof-guide recommendations

`grind?` suggested plain `grind only` after simplification and named
dependencies for `outsideCode`, `slotSucc`, and `headerOffset`. For
`disjointBelow` it emitted both case-anchor and anchor-free versions. Both
compiled and replayed, as did the named suggestion for `deniedStore`.
The header-offset stability test removed the registered
`BitVec.toNat_add` rule. Its before-removal control used
`grind [Header.fits]`. After removal that call failed, while
`grind only [!Header.fits, = BitVec.toNat_add, = BitVec.toNat_ofNat]`
still closed and replayed. This tests one specific change to the default
E-matching database on the pin. Restricted proofs still rely on Lean's
normalization, solver behavior, and the statements of the named lemmas.

- Add an arithmetic subsection to `starter/docs/proof-guide.md`. Name
  the memory-layout fact that supplies the bound, expose just the address
  arithmetic with `simp only` or `rw`, and try `omega` for the resulting
  natural-number side conditions. Use `decide` for closed concrete
  inequalities. Present `lia` as an alternative for normalized linear
  goals and `grind` as a tool for combining equalities, projections,
  and arithmetic.
- Show `grind?` as a discovery tactic. When a successful proof is worth
  keeping, re-elaborate and replay the suggested `grind only` form. Prefer
  a short named lemma list to case-anchor hashes where both work. Retain
  the measured elaboration and replay costs for proofs that run often.
- Reuse `Call.slotSucc`, `Call.slotMono`, and `Buffer.fits` directly in
  slot-bound proofs. The tested two-line proof uses the existing API
  without extending the automation database:

  ```lean
  rw [← Call.slotSucc]
  exact (call.slotMono (Nat.succ_le_succ bound)).trans buffer.fits
  ```

- Investigate a shared no-wrap address helper for the repeated RawVec
  insertion and removal `headerOffset` and `slotOffset` proofs. Build it on
  `BitVec.toNat_add_of_lt` with a natural-number sum bound. For repeated
  stack-frame proofs, expose subtraction with `BitVec.toNat_sub_of_le`
  before applying the no-wrap addition lemma. Check zero offsets and
  widths at their existing bounds and the highest valid address. Keep the
  branch-specific disjointness and slot ordering lemmas available by name.
- Before a broader comparison, select held-out obligations across modules
  and record tactic budgets before looking at results. Include matched
  context normalization and check full-module time separately. Sample
  additional changes to imported `@[grind]` rules before drawing a
  general conclusion about stability.

## Rerun

From the experimental worktree, use already-built caches for the two source
revisions above:

```bash
PYTHONDONTWRITEBYTECODE=1 taskset -c 4 python3 experiments/lean-automation/pilot.py \
  --correctness-cache ../../riscfree \
  --counterexample-cache ../riscfree-concrete-witness-construction \
  --work "$HOME/.cache/riscfree-lean-automation-pilot" \
  --logs "$HOME/deldir/riscfree-lean-automation-pilot/rerun"
```

`summary.csv` records all variants and per-goal medians. `trials.csv`
records individual durations and axiom sets. The discovery, suggestion
and replay logs preserve the outcomes. The main matrix applies the
repository checker as part of the run. The supplementary `Stability.lean`
and `SuggestedCounterexamples.lean` use the correctness and
counterexample import paths respectively. Compile each to an object file
on the relevant `LEAN_PATH` and replay it with `Replay.lean`.
