# Scalable Sail decoding

Chat 2 experiment on branch `decoding-scalability`. Inputs are pinned to
`89c777b1f8da5c9791b1b047c5d944b59f26f805` (shared infrastructure from
`624ff1c86d5a3adcfad2c800968b2bbd5da7a7a2`). The canonical checklist was
read from `origin/main` at `376e0e6cb616326604226e31e27f699da548d507`.
The compiler is Lean `v4.28.0-rc1` with the branch's pinned Lake manifest.

## Existing coverage

| Component | What it proves | Work left for a new table |
| --- | --- | --- |
| [DecoderNormalForm](../../proof/Riscfree/RV32/DecoderNormalForm.lean) | One equality for a symbolic 32-bit word and symbolic state, conditional on machine privilege and the landing-pad register action returning false. It preserves Sail's entire decision tree and any remaining state reads. | Reduce the normal form to each exact AST. Each encoding class still needs its own reduction or theorem. |
| [Decode](../../proof/Riscfree/RV32/Decode.lean) | `decode_word_normal_form` adds one checked reduction per concrete word. `decode_word` first prechecks the reduction, then falls back to a Sail simplification when it cannot finish. | Provide the complete word/AST pair and the state facts. M instructions use the fallback with a readable `misa` and an enabled M bit. |
| [DecodeExamples](../../proof/Riscfree/RV32/DecodeExamples.lean) | Nine concrete results for store, jump, upper immediate, comparison, branch, shift, and load. | Every tested operand field remains a literal. |
| [Supported](../../proof/Riscfree/RV32/Supported.lean) and [Supported tests](../../proof/InstructionTests/Supported.lean) | The classifier and AST conversion cover the named 45 mnemonics. `Supported.ast` relates a matching table entry to the classifier. The tests have one concrete Sail decode per mnemonic. | Prove that Sail agrees for each word. The classifier itself supplies no such theorem. |
| [Fetch](../../proof/Riscfree/RV32/Fetch.lean) | Fetching and preservation of the state facts used by decoding. | Supply agreement on the exact instruction table and verify the linked bytes. |

Published RangeInsert tables handle the fixed trap marker separately.
Ordinary entries use `decode_word_normal_form`. RawVec tables use
`decode_table_normal_form`. Existing step theorems take successful decoding
as a premise.

## Exact decoding and overlapping encodings

Sail's pattern order matters. Both words below match the base classifier
and decode to extension instructions in Sail. The Lean examples also check
that both state premises hold on the same concrete machine. [Alias proofs](Aliases.lean)

| Word | Base classifier | Sail |
| --- | --- | --- |
| `0x00006013` | `ori x0, x0, 0` | `prefetch.i 0(x0)` |
| `0x00200033` | `add x0, x0, x2` | `ntl.p1` |

A theorem
`Supported word ast → ext_decode word state = .ok ast state` would need
additional restrictions or a classifier that takes Sail's higher-priority
patterns into account. The existing table decoding check is the part of
verification that detects a mismatched AST. The experiments keep that check.

## Reproduce

Run from the assigned worktree with the existing Lean artifacts for
`Riscfree.RV32.Decode` and its imports. The runner uses
`nice -n 19 ionice -c3 taskset -c 16-23`, writes generated files under
`~/.cache/riscfree-decoding-scalability/`, and leaves timings and logs under
`~/deldir/riscfree-decoding-scalability/`.

```sh
bash experiments/riscfree-decoding-scalability/benchmark.sh baseline
bash experiments/riscfree-decoding-scalability/benchmark.sh chunks
bash experiments/riscfree-decoding-scalability/benchmark.sh edit
bash experiments/riscfree-decoding-scalability/benchmark.sh aliases
bash experiments/riscfree-decoding-scalability/benchmark.sh families
bash experiments/riscfree-decoding-scalability/benchmark.sh audit
```

The generator uses 250 distinct alternating LUI and ADDI encodings, 125 of
each, with varying registers and immediates. The small baseline takes the first
10. The mix isolates the same two dispatch paths for all benchmark modes and
is narrower than a compiler-generated routine. The chunk run checks eight
modules of at most 32 entries on four workers. The driver runs the Lean
compiler directly on those modules using the worktree's Lake import path.
An aggregate imports the checked theorems and verifies the order and contents of the resulting list.
The edit changes one destination register and its encoded bits, then rebuilds
one chunk and the aggregate. Separate replays use the repository's
`scripts/KernelCheck.lean`. The edit benchmark records replay of the affected
modules only.

Compilation timings include imports, tactic elaboration, the kernel checks
during compilation, and object-file output. Independent replay timings
include imports and rechecking the named module without tactic elaboration.
Chunk phase totals are elapsed wall time. Module timings include CPU time
and peak resident memory. Normal-form bootstrap is outside these incremental
runs. Historical measurements in the canonical checklist put its clean build
at 949 s and its replay near 210 s.

## Measurements

| Proof for the same 250 words | Compilation | Independent replay |
| --- | ---: | ---: |
| Monolithic normal-form proof | 436.00 s | 352.65 s |
| Eight chunk modules and aggregate, four workers | about 134.2 s | 117.44 s |
| Cached edit, one chunk and aggregate | 49.29 s | 46.78 s |
| LUI/ADDI agreement lemmas, one-time cost with cached dependencies | 5.40 s | 4.29 s |
| 250-word table reusing the agreement lemmas | 6.81 s | 5.51 s |

The monolithic compilation took 417.61 s user CPU, 19.51 s system CPU, and
7,688,512 KiB peak RSS. Kernel replay took 348.72 s user CPU and 3.80 s
system CPU. The 10-word smoke run took 156.15 s to compile during other
desktop work, including 67 s of system CPU time, and replayed in 19.44 s.
The smoke compilation time is unsuitable for extrapolating per-word cost.

The initial baseline was generated before wrapping each table in its own
namespace. Its words, ASTs, and proof tactic match the checked-in generator.
It ran from the scratch directory with the worktree's `lake env` import
path and pinned toolchain.

```sh
nice -n 19 ionice -c3 taskset -c 16-23 /usr/bin/time \
    lean --tstack=400000 -o Baseline.olean Baseline.lean
```

The eight chunks compiled in two waves. The longest module in each wave took
68.92 s and 59.66 s. The aggregate compiled in 5.60 s and its equality with the
expected complete table checked. Including the small scheduling overhead,
compilation took about 134.2 s across the two invocations, 3.25× faster than the
monolithic baseline. The first aggregate attempt failed because Lean parses
`++` left-associatively. After making the grouping explicit, the successful
aggregate check reused the same eight chunk artifacts. The sum excludes the
failed aggregate attempt and the time spent correcting it.

Independent replay of all eight chunks and the aggregate took 117.443 s wall
time, with 418.377 s user CPU and 26.710 s system CPU. Each chunk ran the same
kernel checks as its sequential counterpart. The wall-time gain comes from
parallel scheduling. The chunked replay used more total CPU time in this trial.
The one-word edit reused the seven other chunk artifacts. The aggregate checked the edited
table against its expected ordered list before it exposed the decoding fact.

## Parameterized agreement

The LUI theorem checks opcode `0x37`, with all 20 immediate bits and all five
destination bits symbolic. The ADDI theorem checks opcode `0x13` and function
field zero, with all 12 immediate bits and both five-bit registers symbolic.
Both give the exact returned Sail AST and resulting machine state. A
concrete machine realizes the required state premises for every word in
each class. [Agreement proofs](Families.lean)

The proofs unfold the original pinned Sail decoder. They rule out earlier
patterns with bit-slice equalities, simplify the current state action
before its continuation, and reduce the selected instruction branch.
This keeps simplification from traversing unused decoder branches. A
new table uses the lemmas and computes its small dispatch and operand
equalities in the kernel. `Families.lean` imports the existing state
lemmas directly, which removes the normal-form bootstrap from this path.

The 250-word build and replay were each about 64× faster once the two
lemmas were available. Including the one-time lemma compilation and
replay, the measured totals were 12.21 s and 9.80 s. The 10-word
table using the same lemmas built in 4.73 s and replayed in 3.81 s.
The additional 240 words cost about 2.08 s of compilation in this
single pair of runs, roughly 9 ms per added word. Replay was close
to the import cost. These timings are from one desktop trial on two
early Sail dispatch paths.

## Trust checks

Each proof module passed independent kernel replay. The axiom audit accepted
the three standard Lean axioms and Sail's existing
`sys_enable_experimental_extensions` extern. The 10-word baseline was
audited separately because the two original baseline artifacts used the
same declaration names.

## RV32IM agreement theorems (candidate)

<!-- TODO0 Make every verification and benchmark script stop on a failed build before kernel replay or audit, and never let replay of a stale artifact pass for verification of current source. -->

[DecodeClasses](../../proof/Riscfree/RV32/DecodeClasses.lean) proves one
theorem per supported mnemonic, 45 in all, against the pinned Sail
decoder. Operand fields stay symbolic. Each theorem's conclusion is the
exact `ext_decode` result AST and unchanged state. The premises are
machine privilege, the disabled landing pad, and the dispatch fields. M
mnemonics also need a readable `misa` with M enabled. One `elab` tactic
derives the slice projections and earlier-pattern rejections from a fixed
guard list. The guard list only steers proof search: `simp` still unfolds
Sail's full decoder in its branch order. `decodePrefetch` and `decodeNtl`
give the higher-priority Sail results for the two overlaps above.

[DecodeFast](../../proof/Riscfree/RV32/DecodeFast.lean) adds these tactics:

- `decode_word_class` uses the classifier only to choose a theorem name.
  It applies that theorem to the literal word and closes each premise from
  the supplied facts or with `decide`. It fails if no theorem applies, as
  for the shadowed words and an M word whose `misa` has M disabled.
- `decode_word_fast`, `decode_table_fast`, and
  `decode_table_fast_without_traps` try `decode_word_class` first and fall
  back to the existing checked `decode_word`.

The existing tactics and published tables are unchanged. The drafter
(`just draft-table <symbol> decode`) can now draft the fast proof. It
rejects the Zicbop and Zihintntl hint encodings with a named family. It
keeps `<unknown>` objdump slots so later comments stay aligned. It passes
`--mattr=+m` so M comments disassemble.

### Measurements on the mixed RangeInsert table

`mixed.sh` drafts the published 117-word `RangeInsert.DeleteTable`, which
mixes ALU, memory, branch, jump and trap entries, into scratch modules.
It keeps the original statement and trap premise. Timings use
`nice -n 19 ionice -c3 taskset -c 16-23` on the desktop, from base revision
`68731de` plus this candidate.

| Proof of the 117-word table | Compilation | Independent replay |
| --- | ---: | ---: |
| Existing `decode_word_normal_form` per entry | 143.95 s | 172.63 s |
| Same, after a one-word edit | 140.29 s | 134.75 s |
| `decode_table_fast_without_traps` | 6.16 s | 4.60 s |
| Same, after a one-word edit | 6.33 s | 4.72 s |
| Class theorems only, no fallback (`MixedStrict`) | 5.74 s | 4.11 s |
| One-time `DecodeClasses` (45 theorems + 2 overlaps) | 17.18 s wall, 28.47 s user | 10.34 s |
| One-time `DecodeFast` | 5.22 s | 3.99 s |

Both fast runs prove every ordinary entry through a class theorem. Most of
their remaining time is import cost. The baseline imports
`Riscfree.RV32.Decode`, whose normal-form bootstrap was already built, so
the comparison excludes that one-time cost for both paths.

### Tests

- `InstructionTests.Supported` keeps `encodingsDecode` on the original
  `decode_table` and adds `encodingsDecodeByClass`. (On integration,
  `encodingsDecode` moved to `acceptance/FullAcceptance/SupportedDecode.lean`,
  which only full acceptance builds: `just full-acceptance-decode`.) That theorem proves the
  same 56 encodings, covering all 45 mnemonics, through class theorems
  alone. A concrete machine (`encodingsDecodeOnWitness`) satisfies all the
  premises together. Negative tests check that the class tactic refuses
  the base ORI and ADD ASTs for the shadowed words, and that the checked
  fallback proves the Sail ZICBOP and NTL results. Another test checks that
  the tactic refuses DIV when `misa` disables M. With both table proofs,
  the module compiled in 188.66 s and replayed in 68.17 s. The class
  theorem alone accounts for about 10 s of that.
- `mixed.sh checks` builds and replays an extract of those tests without
  the slow theorem (9.86 s and 4.73 s) and the strict table. It then
  replays `DecodeClasses` and `DecodeFast` and audits six modules: 234
  declarations use Lean's three standard axioms and Sail's one existing
  extern.
- An axiom audit of `InstructionTests.Supported`, `DecodeClasses`,
  `DecodeFast`, and the three mixed tables passed. Its 276 declarations
  use Lean's standard axioms and 69 existing Sail extern stubs, which come
  in through the trap and step imports.
- `scripts/check_proof_sources.py` passed: 193 files have no forbidden
  shortcuts. `scripts/check_instruction_agreement.py` passed: 56 encodings
  and 44 excluded words agree, and on 181,072 generated words the drafter,
  `classify`, and LLVM agree.

The scripts stop at the first failed command (`set -euo pipefail`). They
now delete a module's old `.olean` before rebuilding it, so a failed build
cannot leave a stale artifact for a later replay or audit.

```sh
bash experiments/riscfree-decoding-scalability/mixed.sh baseline
bash experiments/riscfree-decoding-scalability/mixed.sh fast
bash experiments/riscfree-decoding-scalability/mixed.sh checks
```

## Integration proposal for Chat 1

- Use independently checked chunks for routine tables that dominate build and
  replay. Keep the complete ordered table and its existing decoding theorem
  as the interface imported by routine proofs and linked-byte checks.
- Keep chunks stable when practical. A one-word edit can reuse the rest of
  the checked table. Chunking still pays the existing per-word decoder cost
  within each changed chunk and increases the number of imports.
- For reusable certificates across unrelated tables, use named theorems
  about exact words, ASTs, and premises. Test that their transitive imports
  and axioms are audited and that changes to the pinned Sail model invalidate
  affected artifacts. Word-sized modules would multiply the import overhead.
- Expand the two-class approach to a mixed workload after review. Include
  memory and branch formats, later dispatch paths, and all eight M operations
  with an explicit `misa` premise. Use the existing normal-form or
  per-word Sail proof for entries without a reusable agreement lemma.
- Before connecting agreement to the classifier, decide which overlapping
  encodings the supported domain should admit. Keep checking the exact Sail
  AST and linked executable bytes. Audit all new imported proof modules
  and replay every chunk and agreement module through the kernel.

The prototype lives under `experiments/` and uses the same Sail and kernel
interfaces as the production proof pipeline.
