# Independent recursive symbolic execution trial

December 4, 2026. The proof-free desktop export `36eaa9b` included the
symbolic infrastructure from `9998e2d`. A fresh reader proved
`VerifiedCall Spec linkedImage 4128` in 63 minutes, including verification
and independent kernel replay. The reader archive is `51d2a53` in
`~/riscfree-saved/popcount128-proof-2026-12-04.bundle` (SHA-256
`36973dd0e2488c00dced37225a916553f1e08f48df1bded6b79ddf497f16c13f`).
The original correctness proof is `f538f3a` in
`~/riscfree-saved/riscfree-experiments.bundle`. Both bundles are retained.
The new clone is under
`~/deldir/riscfree-symbolic-execution-research/reader-2026-12-04/`.
It contains the report, numbered build log, and final scratch files under
`experiments/popcount128-2026-12-04/`.

## What changed in the proof

The Rust source, Lean specification, and human approval record match byte
for byte. The 40 machine words and their Sail instruction entries match.
Both certificates use the same linked entry and two reserved load ranges.
Both proofs induct on a bound for significant input bits with room for
one more 32-byte frame, then instantiate the induction at 128 bits. Both
preserve one outer return guard across the recursive call and prove the
callee preserves the caller's live frame. Both prove coverage for every
input and weaken their local access policy to the approved call policy.

| Measure | Original `f538f3a` | Reader `51d2a53` |
| --- | ---: | ---: |
| Correctness source lines, excluding table, spec and coverage | 1,631 | 1,227 |
| Nonblank lines in that source | 1,465 | 1,123 |
| Coverage and its witness source lines | 275 | 146 |
| Final `just verify`, archived seconds | 31.119 | 26.4 |
| Independent kernel replay, archived seconds | 244.756 (50 modules) | 240.6 (53 modules) |

The reader's 1,227 lines sum the main proof, `Frame.lean`, and
`Recursion.lean`. Its 404-line reduction is about 25%. Different proof
organization, coverage construction, starter revisions, and execution
environments limit attribution. Treat the archived timing measurements
as descriptive. The original attempt index includes inspection commands
and missing durations, including a censored build exceeding 600 seconds.
The new log reports 102 build commands and 59 failures. Tool wall time
was 1,715.6 seconds total, including 826.2 seconds in failed commands.
These totals include tool overhead. They measure a different population
from the original index and do not establish a construction speedup.

The original author wrote 40 individual step theorems and chained fixed
phases over a custom record of nine registers. The reader used the full
symbolic register file in `Concrete.Snapshot`. All 23 arithmetic edges
were handled with `symbolic_pure`, seven in `Frame.lean` and 16 in
`Recursion.lean`. Policy and memory evidence stayed explicit. The reader
built local edge wrappers for loads, stores, conditional branches, direct
and indirect jumps, and return, and used the existing `WordContext`
AUIPC rule. Its policy admits aligned word accesses so the context can
provide word permissions. The recurring low-byte store still needs
byte permissions and initialized contents after the store.

The reader read the guide and implemented its own continuation predicate
`Reach`. No recorded command attempted `symbolic_run`. Its fixed-count
goal shape does not directly fit `Reach`, which hides the step count of
the remainder. This is a plausible adoption obstacle, not a measured
failure of the block tactic.

## What the continuation proof teaches

- `Reach` packages a positive-length `LinkedTrace` and an endpoint
  postcondition over a snapshot and its memory. `step` prepends an edge,
  `last` supplies a final edge, and `bind` appends a continuation after
  a separately proved child. Both traces use the same image list, stack
  range, policy, and outer stop, even though the child returns to an
  internal PC. An arbitrary `Machine → Prop` endpoint can express this,
  with a separate adapter to unpack a synchronized snapshot and memory.
- `Reach.rename` asks the continuation proof to work with a fresh
  register function and pointwise equalities to the old one. Its proof
  instantiates that function with the original registers. This changes
  elaboration at the proof boundary without changing the machine or
  treating register facts as assumptions about a different execution.
  The reader uses five cuts, at offsets 136 and 44 after branching, 84
  after the shifts, 0 on recursive entry, and 112 after the child returns.
  The proof still repeats register projection chains and `fin_cases`
  preservation arguments. Separating the renaming lemma from `Reach`
  would let fixed blocks and other continuation proofs use it.
- Address failures recur in both generations. Attempts 20–24 include
  four kernel deep-recursion failures. Increasing Lean's thread stack in
  attempt 21 took 126.9 seconds and reproduced the failure. The session
  transcript distinguishes literal normalization from the expensive
  combined goal. The isolated sign-extension equality succeeded.
  A small proof simplifying `BitVec.toNat_add` and `BitVec.toNat_ofNat`
  before `omega` still failed in the kernel. Introducing an explicit
  `rfl` fact for the immediate's natural value passed in the isolated
  proof and the larger scratch file moved past those errors. The shared
  `Address` lemmas supply the no-wrap argument after immediate and
  source-register normalization.
- Growing snapshot expressions are a distinct elaboration problem.
  Attempts 31, 33, 42 and 43 hit elaborator recursion limits, and attempt
  48 hit a default-heartbeat `whnf` timeout. The first rename attempt
  itself timed out, and later failures printed nested snapshot records
  when a projected register differed from the expected value. The working
  proof named projections before rewriting dependent address goals.
  The final proof still has local heartbeat overrides.
- The first `symbolic_alu` attempt reported a generic opcode or update
  error on the supported ADDI. Replaying the explicit rule in the next
  scratch edit exposed an unconstrained final `Snapshot` metavariable in
  the `Writes` goal. The reader got the explicit step working after
  changing the existential introduction. Give an endpoint that is still
  unknown a specific diagnostic, independent of the opcode.
- A wide shift elaborated with an inserted 32-bit `setWidth` and an
  extension back to 128 bits. A subsequent edit exposed a stuck
  `HShiftRight` instance. The successful bit proof used explicit
  128-bit ascriptions and named bit lemmas. The popcount recurrence and
  cross-word shift identity remain routine mathematics.
- The early scratch commands often truncated diagnostics through shell
  pipelines, and some successful scratch runs still had placeholders.
  Count these as successful exploratory checks. Count a proof only
  after the source audit and kernel acceptance. For comparable trials
  preserve each tool's exit status and full diagnostics, and record the
  first fully checked block and first linked-accepted routine separately.

These findings were cross-checked against the private session transcript.
The repository records only technical findings. The transcript remains
outside Git and reader exports.

## Proposed next increment for design review

1. **Compose checked blocks and recursive continuations.** Prototype
   a small positive-length endpoint wrapper over `LinkedTrace` with
   introduction from an already checked trace, fixed-count prefix
   composition, and bind. Use an endpoint adapter for
   `sync base { frame with mem := memory } snapshot`. An already checked
   zero-step prefix can leave an existing positive trace positive. Keep
   the positivity obligation when introducing a completed endpoint.
   Show how to use the current `symbolic_run` on the fixed subgoal. Keep
   the branch split and recursive induction explicit. Do not change
   `LinkedTrace`, `CallResult`, `composeCall`, or the outer guard.
2. **Give block boundaries stable names.** Start with a theorem for
   introducing a named PC and register file with proved observations
   about the current snapshot. Reuse `syncRead`, `syncFrame`, and
   `syncSync` when crossing between a snapshot and a concrete machine.
   In the first experiment retain pointwise agreement, including for
   registers the caller later observes. Provide named preservation
   facts for untouched registers when justified by the update rules.
   Report a still-unresolved endpoint or an incompatible named register
   observation at the failing table index and PC. Keep symbolic memory in its actual machine frame and require the
   existing byte-range, permission, and initialization proofs. A later
   tactic may introduce the names if the theorem-level pattern first pays
   for itself.
3. **Normalize the immediate once.** Add narrowly scoped bridges from
   signed RV32 immediates to `Address.addOffsetToNat` and
   `Address.frameOffsetToNat`. Prove or supply the immediate interpretation
   as a small closed equality. Use explicit bounds for nonnegative
   offsets, negative offsets, full access widths, and alignment.
   Keep the modular address where no no-wrap premise is available.
   Document a short `simp only` followed by `omega` example, explicit
   bitvector widths, and how to inspect the first unsupported premise.
   Avoid global simp rules that expand a whole machine or decide a large
   symbolic arithmetic expression.
4. **Replay the observed failures before broader automation.** First
   reproduce the address recursion failure and the nested snapshot
   failure in small fixtures at the pinned toolchain and default limits.
   Capture the first error, timeout if any, and separate elaboration and
   replay timings. Include the ADDI existential endpoint and the
   128-bit shift as focused elaboration controls. Then compare the unchanged reader proof with the
   same proof using a fixed block at indices 11–20, the existing mixed
   ascent at 28–33, and the child boundary at 27/28. Add a zero-path
   check and reject an overlapping spill with stale word contents, a
   wrapping address, a false register observation, and an incorrect
   return PC. Preserve the exact accepted certificate, linked bytes,
   coverage and permitted axiom footprint.

Record changes in routine-specific lines, proof attempts, first-error
quality, failed-build wall time, and time to a kernel-checked and
linked-accepted proof. A fresh reader comparison with balanced prompts
and no archived solutions is needed before claiming less construction
effort. Keep the independent 0.1.8 insertion trial held out. Defer
reflection and release integration. This is a proposal awaiting review.
