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
`step`. The fixtures exercise consequences for `CallResult` on the concrete
starting machine. The starter's full `Admissible` witness and registration
process remain separate work for any future starter example.

The tactic is scoped to the witness's whole-space PMA and fixed system-register
configuration. It accepts a contiguous table packing the relevant linked
images, tracks x1 through x31, and covers the step lemmas used in the fixtures.
It is suitable for concrete probes on the development branch. Wider platform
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
recursive fixture. Their independent kernel replays took 70.33 s and 54.39 s,
respectively.

A store-load-return smoke test passed using both `run` and `Prefix`. An untaken
branch with a halfword-aligned target also passed. The source scan accepts
`decide +kernel`, as used to check the population count. The axiom audit found
the three standard Lean axioms and the existing 69 Sail extern stubs.

## Reproduction

From the branch worktree, use `just export-starter` on two disposable directories
outside the repository. The fixture Rust and harness are from riscfree
`867e9feec38e`, using Rust 1.100.0 and the starter's `riscv32im` build.
For the wrong-result export, insert
`if *words == [222; 4] { return 0; }` before `let mut total = 0u8;` in
`src/lib.rs`. The recursive export uses
[`starter-popcount128-recursive.patch`](../scripts/fixtures/starter-popcount128-recursive.patch).
It implements a non-tail-recursive helper around the same population-count
operation. The handover did not identify the sources of the earlier 635-line
attempt, so this experiment uses a new recursive fixture and provides its
source patch.

Build each export without changing its harness tests. Use
`python3 infrastructure/scripts/build_harness.py infrastructure/emulator` to
obtain the executable and object paths. The first path is the linked ELF.
`just draft-table popcount128` and `just draft-table memcmp` or
`just draft-table count_words` reproduce the source of the fixture tables.
From the riscfree worktree, run the independent ELF check after building the
fixture modules.

```bash
lake build Riscfree.Linked InstructionTests.ConcreteWrongRun InstructionTests.ConcreteRecursiveRun
bash scripts/check-concrete-fixtures.sh /path/to/wrong-result-elf /path/to/recursive-elf
lake env lean --run scripts/KernelCheck.lean Riscfree.RV32.Concrete \
    InstructionTests.ConcreteWrongCode InstructionTests.ConcreteRecursiveCode \
    InstructionTests.ConcreteWrongRun InstructionTests.ConcreteRecursiveRun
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
