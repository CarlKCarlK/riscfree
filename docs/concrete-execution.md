# Concrete Sail execution proofs

`concrete_run` uses the existing Sail instruction theorems to elaborate a proof of
`run` or `Concrete.Prefix`. The trace author supplies the linked instruction table,
its `TableDecodes` proof, the initial snapshot over a `Witness.machine` frame with an empty argument list,
the table's concrete base address, and the step count. For example, the complete
execution tactic invocation for the four-222 fixture is

```lean
concrete_run 130 from 0x80001bfc using code, decodes
```

The kernel cannot reduce a lookup in Sail's `ExtHashMap` directly, even for a map
with one insertion. The tactic rewrites lookups with `wordMemoryGet` and
`Std.ExtHashMap.getElem?_insert`. This exposes a computation on concrete keys
and bytes. Instruction fetch and data loads use the resulting byte equalities
with Sail's existing PMA and alignment theorems. The next snapshot comes from
the applicable `Step` theorem. Coverage over registers comes from the existing
`RegisterView` abstraction. The proof continues from the exact Sail state,
including the updated memory after a store. The tactic concludes each register
write and branch by checking concrete bit-vector equalities, so later steps
can reuse the resulting literals without recomputing long chains of arithmetic.

The only code selection performed by the tactic is picking a table entry by the
current PC and trying the existing instruction lemmas. The generated proof
checks the loaded bytes, the Sail decoder result, and every retirement. A
missing byte, an unsupported instruction, or unmet PMA or alignment premises
cause proof construction to fail. Sail supplies the execution semantics for the entire trace.

`Prefix` records that every retired instruction starts before the designated
return PC. At a prefix endpoint with that PC, `Prefix.returnUnique` identifies
the final state of any claimed `CallResult` for the same starting machine. An
out-of-range stack pointer at a prefix endpoint contradicts any such claim via
`Prefix.stackViolation`. Both arguments use determinism of the existing
`step`.

`Riscfree.RV32.ConcreteContract` lifts these to the call contract.
`Prefix.rejectVerifiedReturn`, `rejectVerifiedStack`, `rejectVerifiedLoad`,
and `rejectVerifiedStore` use a caller admissible at the full reviewed budget
to derive `IncorrectCall behavior image`. A smaller budget only narrows the
stack range and its permissions. Each candidate certificate must handle that
caller and stay within the reviewed budget.
`System.callEntry` derives the ABI part of `Admissible` from a witness machine's
registers and the caller's loaded-image and stack facts. `CodeImage.slice`,
`left`, and `right` split one packed witness image into the linked symbols'
images. `InstructionTests.ConcretePopcountWitness` builds the rest of
`Admissible` for the starter's approved `popcount128` `Spec`, imported
unchanged from `starter/proof` through the `StarterSpec` library. Each
counterexample then concludes `¬ VerifiedCall Spec image stackBytes` for every
stack budget, so no certificate can exist for that linked executable.

The tactic is scoped to the witness's whole-space PMA and fixed system-register
configuration. It accepts a contiguous table packing the relevant linked
images, tracks x1 through x31, and covers the step lemmas used in the fixtures.
It also covers the `or`, `srli`, and `slli` lemmas that the original recursive
implementation needs. It is suitable for concrete probes on the development branch. Wider platform
or instruction coverage can be added when a concrete proof calls for it.

## Acceptance experiments

- The linked four-222 fixture calls the real `memcmp`. Sail reaches the
  caller's return PC after 130 steps with `a0 = 0`. Lean computes the specified
  population count as 24. The return-determinism proof rules out any claimed
  `CallResult` on that machine with the specified value.
- The recursive fixture reaches `sp = 0x4fb0` after 34 steps from
  `sp = 0x5000`. The 80 bytes used exceed the 64-byte budget by 16 bytes.
  The prefix rules out a `CallResult` within that range.
- Changing only the four-222 execution theorem's claimed `a0` to 24 causes
  Lean to reject the final register-read proof with a type mismatch.
- The original recursive implementation shifts the 128-bit input right by one
  bit per call and recurses until it is zero. On input `[2, 0, 0, 0]` Sail
  reaches `sp = 0x4fa0` after 57 steps, at the third 32-byte frame. The
  96 bytes used exceed the 64-byte budget by 32 bytes. This is the
  57-instruction prefix that the earlier hand-written counterexample
  established instruction by instruction.
- Specification level: `Wrong.noCertificate`, `Recursive.noCertificate`, and
  `OriginalRecursive.noCertificate` each prove
  `∀ stackBytes, ¬ VerifiedCall Spec image stackBytes` against the starter's
  approved `popcount128` `Spec`, with `image` the checked linked executable.

Proof-body line counts include the final register observations and exclude
the statement, fixture data, and separately checked instruction tables.
Proof construction is elapsed time with cached dependencies, including the
ordinary kernel check. Kernel replay checks the saved module independently
and includes import time. Decoder construction is a separate one-time cost.

| Experiment | Steps | Proof body | Proof construction | Independent kernel replay |
| --- | ---: | ---: | ---: | ---: |
| Four-222 return | 130 | 7 lines | 79 s | 17.43 s |
| Recursive stack prefix | 34 | 5 lines | 20 s | 7.03 s |
| False four-222 claim | 130 | 7 lines | 77.68 s to rejection | No proof artifact |
| Original recursive stack prefix | 57 | 5 lines | 42.50 s | 7.50 s |

The original recursive row's construction time covers its whole module: the
57-step prefix, the `Admissible` witness (19 lines), and the
`noCertificate` refutation (12 lines). For the other two fixtures, the
`Admissible` witness takes about 45 lines because their packed image holds two
linked symbols and, for four-222, a constant pool. Each contract module takes
about 6 s to construct and about 4.7 s to replay. The shared
`ConcreteContract` and `ConcretePopcountWitness` modules took 12.58 s and
5.83 s to construct.

Proof-body line counts include the final register observations and exclude
the statement, fixture data, and separately checked instruction tables.
Proof construction is elapsed time with cached dependencies, including the
ordinary kernel check. Kernel replay checks the saved module independently
and includes import time. Decoder construction is a separate one-time cost.

| Experiment | Steps | Proof body | Proof construction | Independent kernel replay |
| --- | ---: | ---: | ---: | ---: |
| Four-222 return | 130 | 7 lines | 79 s | 17.43 s |
| Recursive stack prefix | 34 | 5 lines | 20 s | 7.03 s |
| False four-222 claim | 130 | 7 lines | 77.68 s to rejection | No proof artifact |

The decoder modules took 156 s for the four-222 fixture and 134 s for the
recursive fixture, and 102.89 s for the original recursive fixture. Their
independent kernel replays took 70.33 s, 54.39 s, and 51.27 s,
respectively.

A store-load-return smoke test passed using both `run` and `Prefix`. An untaken
branch with a halfword-aligned target also passed. The source scan accepts
`decide +kernel`, as used to check the population count. The axiom audit found
the three standard Lean axioms and the existing 69 Sail extern stubs.

## Reproduction

The development proof job runs `scripts/build-concrete-fixtures.sh` after
`just prove`. The script registers each fixture in a disposable starter
export and runs `just check-counterexamples` on the linked RV32IM executable
built with the pinned Rust toolchain and locked Cargo settings. The four-222
variant uses
[`starter-popcount128-four-222.patch`](../scripts/fixtures/starter-popcount128-four-222.patch).
The recursive export uses
[`starter-popcount128-recursive.patch`](../scripts/fixtures/starter-popcount128-recursive.patch).
It implements a non-tail-recursive helper around the same population-count
operation. The checker validates the outer certificate and its helper image
and rejects the global helper as an export without its own certificate.
The original recursive export uses
[`starter-popcount128-original-recursive.patch`](../scripts/fixtures/starter-popcount128-original-recursive.patch),
which reconstructs the earlier hand-proved implementation: its 57-step prefix
to the first out-of-budget stack pointer matches that counterexample. Its
recursive call targets `popcount128` itself, which the ELF checker accepts as
a call to the routine's own checked entry. The linked-call regression in
`scripts/check-starter-linked-call.sh` checks that acceptance, and that calls
into the middle of the routine or to an undeclared function are still rejected.

Run the same check locally from the riscfree root. The scratch directory
retains the checked ELFs and logs for inspection. The regression expects
`just verify` to fail on the registered four-222 refutation and checks
rejection of a zero-stack-only theorem, changed instructions, and changed
constant bytes. With the corresponding fixture patch applied,
`just draft-table popcount128` and, for the two fixtures with helpers,
`just draft-table memcmp` or `just draft-table count_words` can reproduce
the source of the fixture tables.

```bash
lake build Riscfree.Linked InstructionTests.ConcreteWrongContract \
    InstructionTests.ConcreteRecursiveContract InstructionTests.ConcreteOriginalRecursiveRun
bash scripts/build-concrete-fixtures.sh "${XDG_CACHE_HOME:-$HOME/.cache}/riscfree/concrete-fixtures"
lake env lean --run scripts/KernelCheck.lean Riscfree.RV32.Concrete \
    Riscfree.RV32.ConcreteContract InstructionTests.ConcretePopcountWitness \
    InstructionTests.ConcreteWrongCode InstructionTests.ConcreteRecursiveCode \
    InstructionTests.ConcreteOriginalRecursiveCode \
    InstructionTests.ConcreteWrongRun InstructionTests.ConcreteRecursiveRun \
    InstructionTests.ConcreteWrongContract InstructionTests.ConcreteRecursiveContract \
    InstructionTests.ConcreteOriginalRecursiveRun
```

The ELF checker verifies the symbol sizes, linked addresses and bytes, the
constant pool, the reserved load ranges, the control-transfer targets, and the
uncompressed instruction requirement. The kernel checks the separate
`TableDecodes` theorems. The wrong-result proof also checks that its initial
Sail memory matches all 16 bytes of the ELF-checked constant pool.

To repeat the negative experiment with the same proof body, change only the
expected register value in a copy of the execution theorem.

```bash
set -euo pipefail
{
  sed '/^def expected/,$d' proof/InstructionTests/ConcreteWrongRun.lean |
    sed 's/Register.x10 = some 0 := by$/Register.x10 = some 24 := by/'
  printf '\nend Riscfree.RV32.Concrete.Wrong\n'
} | lake env lean --tstack=400000 --stdin
```

This command should exit nonzero at the `syncRead` for register x10. The
reported expected type includes `EStateM.Result.ok 24`.
