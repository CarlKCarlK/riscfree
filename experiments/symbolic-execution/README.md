# Symbolic execution pilot

The pilot follows the approved design in
[Kernel-checked symbolic execution research plan](../../specs/symbolic-execution-research-spec.md).
It lives on `symbolic-execution-research`. The independent 0.1.8 RawVec trial
is held out. Its workspace, proofs, and diagnostics were outside this pilot.

## Reproduced baseline

The isolated checkout was archive commit
`f538f3a7617be33ff3d4462f225197260b5c97d4`. Lean 4.28.0-rc1 and Rust
1.100.0 matched the archive. The 4,128-byte approved statement and the
linked harness were byte-identical to the archive. The harness SHA-256 is
`7ca5c7fa6ed4f49d6b4c891e375c7abe1c78203f3cce6ccdb542ffff9314ab28`.

- A seeded `just verify verbose` passed in 381.680 s, including Lake
  rebuilding infrastructure, the table, nonvacuity, and the 34 s main
  proof build.
- Warm `just verify` passed in 30.044 s. The archive recorded 31.119 s.
- `just kernel-check 2` replayed all 50 modules. Main proof replay took
  10.85 s, decode table replay 58.71 s, and nonvacuity replay 66.74 s.
  The corresponding archive measurements were 9.47 s, 49.01 s, and
  63.53 s.

Local logs are in `~/deldir/riscfree-symbolic-execution-research/`. The
seed duplicates the already available starter cache rather than rebuilding
all dependencies. Lake rehashes inputs during verification. The cache
includes unrelated tracked edits to two Mathlib benchmark scripts and a
Batteries README. The pinned Lean modules and lockfiles were used throughout.

## What works

- The block driver composes ordinary checked `LinkedTrace` edges and
  reports a failing edge's table index and relative PC. It preserves
  symbolic register values. It provides an explicit checked-edge form at
  control-flow boundaries and for custom snapshots.
- Checked examples automate the OR chain and both possible BEQ exits, the
  byte spill/reload, and a word save/reload. These use the real instruction
  words from the archive at local block addresses. They check bound and
  aliasing facts, including the offset-23 byte overlapping the word that
  starts at offset 20. The exact archived phase comparison below uses the
  original image and PCs.
- The automatic memory rules require an existing policy grant. The proof
  author supplies the loaded value, its initialization proof, byte
  permissions, and the updated context after a store. Word permissions
  come from `WordContext`. The pilot uses shared address lemmas for bounds.
- The [reader guide](../../starter/docs/symbolic-execution.md) explains
  short block goals, common failure modes, and the explicit fallback.
  Use a separate research export for a reader trial.

The pilot exposed two practical elaboration limits. With an unknown
intermediate state, Lean needs the starting snapshot supplied explicitly
before applying a step rule. Trying several memory rules against an unknown
loaded value caused a 200,000-heartbeat `whnf` failure. The current tactic
requires a memory opcode and a value on loads, so the side goals concern
the intended instruction and address.

## Paired exact-phase comparison

The generator extracts the prologue, ascent, and epilogue from the archived
proof and checks the full source hash before using it. The two modules use
identical theorem statements, apart from declaration names. Both use the
archived one-instruction proofs. The explicit-edge form replaces repeated
applications of `prepend` and reports which edge fails. The test measures
trace composition rather than the automatic opcode handlers.

| Variant | Generated source lines | Median elaboration and object write (s) | Median kernel replay (s) |
| --- | ---: | ---: | ---: |
| Manual | 91 | 5.81 | 4.24 |
| Explicit-edge `symbolic_run` | 94 | 6.01 | 4.00 |

Each median covers three serial trials with the same imports, alternating
the order on CPU 8. Wall times include startup and import loading. Peak
RSS ranged from 7,735,808 to 7,781,084 KiB during elaboration and from
7,657,480 to 7,669,916 KiB during replay across both variants. This
comparison shows no proof-size improvement and does not establish a
speedup. In particular, an explicit edge list still requires the
per-instruction proofs. The automatic sub-block examples show where
those proofs can be removed. The automatic examples still leave stack
bounds after each edge, BEQ target alignment, the load's initialized
contents, and the policy and byte permission goals described above. The
examples include concrete witnesses for both exits and both memory paths.
The exact recursive replacement below evaluates automatic
execution on more than one stretch of the archived image. Loop
induction and automatic recursive call framing remain separate
evaluation steps.

Keep theorem-backed execution for the next increment. Before adding
reflection, test whether the forward rules eliminate hand-written steps
across a full mixed block, improve failing obligations, and make proofs
easier to assemble in a fresh reader trial. Compare actual proof effort
before setting a numerical adoption threshold.

## Exact recursive proof replacement

The [archive patch](archived-popcount-blocks.patch) removes all six
per-instruction lemmas for the ascent (offsets 112–132), including the
byte spill, reload, and final jump to offset 140. It also removes ten
individual shift and OR lemmas in the descent (offsets 44–80). Both
replacements keep the archived snapshot, stack policy, phase statements,
and outer trace guard. The population-count argument, recursive
composition, and `VerifiedCall Spec linkedImage 4128` are the archived
ones. The standalone instruction test runs the six ascent instructions
using the standard snapshot and uses a concrete witness to check both the
result register and the outgoing PC. In the isolated archive checkout,
`just verify verbose` passed in 85.092 s, including statement approval,
typed coverage, linked-byte verification, both axiom audits, and QEMU.
The linked executable and approval record matched the reproduced baseline
byte for byte.

| Proof measure | Archive | Replacement |
| --- | ---: | ---: |
| Single-instruction theorems in `Steps` | 40 | 24 |
| Nonblank lines in `Steps` and `Phases` | 538 | 478 |
| Main proof file lines | 1,631 | 1,560 |

Counts include the archive adapter, snapshot update proof, and new block
callbacks in the routine file. The adapter reuses the existing frame
rules to discharge the original policy. The ascent still spells out the
spill address, initialization, and alignment evidence. The descent
still has explicit word stores and link-register evidence at the call.

Seven archive-integration builds failed before this result, consuming
283.80 seconds of Lean wall time. The first failure was exposing a
constant PC through the custom snapshot. Isolating the phase also
exposed unused section parameters and jump-target normalization. Full
integration uncovered a global tactic-keyword collision with the
archive's `writes` binders. Two attempts at changing the prologue then
hit the default elaboration heartbeat limit even after moving the cut
past the initial loads. The accepted patch leaves the prologue in its
archived form and builds with its original limits. Regression-fixture
development also needed one correction for jump-target normalization and
one for the concrete result witness. This was an assisted, iterative
rewrite using the available solution. It measures removed mechanical
work and observed debugging costs. An independent reader comparison
still has to establish a reduction in construction effort.

To reproduce the replacement, create a disposable checkout of archive
`f538f3a7617be33ff3d4462f225197260b5c97d4` in a separate directory. From
the research worktree, run the following with `trial` set to the absolute
path of that disposable checkout. Leave the baseline checkout and the
original bundle intact.

```bash
set -euo pipefail
test "$(git -C "$trial" rev-parse HEAD)" = f538f3a7617be33ff3d4462f225197260b5c97d4
git -C "$trial" diff HEAD --exit-code
git -C "$trial" apply --unidiff-zero "$PWD/experiments/symbolic-execution/archived-popcount-blocks.patch"
cp proof/Riscfree/RV32/Symbolic.lean "$trial/proof/Riscfree/RV32/"
(cd "$trial" && just verify && just kernel-check 2)
```

The next measurement is a fresh proof-construction trial. Use a new
non-held-out routine or a separately selected experiment. Record the
first build and replay that pass, failed attempts and their diagnostics,
manual proof lines, and human interventions. Keep reflection deferred.
RawVec insertion remains held out.

## Rerun

Use a private checkout of the archive and build it with its pinned Lean
and Rust using `just verify`. Build and independently replay the pilot
modules from the research checkout:

```bash
lake build InstructionTests.SymbolicBlocks
lake env lean --tstack=400000 --run scripts/KernelCheck.lean \
  Riscfree.RV32.Symbolic InstructionTests.SymbolicBlocks
```

With both builds present, run the paired benchmark using a new output
directory. It writes generated Lean files and artifacts only to that
directory.

```bash
bash experiments/symbolic-execution/benchmark.sh \
  "$HOME/.cache/riscfree-symbolic-execution-research/baseline" \
  "$HOME/.cache/riscfree-symbolic-execution-research/paired-rerun" \
  "$HOME/deldir/riscfree-symbolic-execution-research/paired-rerun"
```
