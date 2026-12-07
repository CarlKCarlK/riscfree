# Supported instructions

Import `Riscfree.RV32.Instructions` for the reusable step theorems. Each
theorem connects a fetched word and its Sail decoding to the next register,
PC, or memory state. Routine proofs compose those steps and show that the
premises are satisfiable on concrete machines.

## Instruction set

The allowlist covers 37 RV32I and eight RV32M instructions. The table gives
the source module under `Riscfree.RV32` for each `Step` theorem.

| Module | Instructions |
| --- | --- |
| `Steps` | `add`, `addi`, `and`, `andi`, `auipc`, `beq`, `bgeu`, `bltu`, `bne`, `jal`, `jalr`, `lui`, `lw`, `mul`, `slli`, `srli`, `sub` |
| `Compare` | `slt`, `slti`, `sltiu`, `sltu` |
| `Divide` | `div`, `divu`, `rem`, `remu` |
| `Logic` | `or`, `ori`, `xor`, `xori` |
| `Multiply` | `mulh`, `mulhsu`, `mulhu` |
| `Shift` | `sll`, `sra`, `srai`, `srl` |
| `SignedBranch` | `bge`, `blt` |
| `Store` | `sw` |
| `Subword` | `lb`, `lbu`, `lh`, `lhu`, `sb`, `sh` |

The usual register-writing lemmas require a tracked, nonzero destination.
`Step.nop` covers canonical `addi x0, x0, 0`. Other arithmetic encodings
that discard their result in `x0` may need a separate step lemma. A load
into `x0` still performs the memory access. `Platform.ret` covers
`jalr x0, 0(ra)`, and `Step.mv` covers `addi rd, rs, 0`. `Step.jalLink`
in `JumpLink` and `Step.jalrLink` in `Steps` cover linking jumps.
M-extension routines need decoding premises that enable M in `misa`.

Import `Riscfree.RV32.DecodeFast` to use the reusable Sail agreement
proofs for all 45 mnemonics. Each theorem checks the exact AST and resulting
state for symbolic operand fields. The fast tactic uses the original
checked decoder whenever it cannot apply a reusable theorem.

Sail gives Zicbop prefetch priority over overlapping `ori x0, rs1, imm`
encodings and Zihintntl priority over overlapping `add x0, x0, rs2` encodings.
The table drafter reports these as extension hints. The Lean decoding proof
checks that the listed AST follows Sail's precedence. An `auipc` encoding
also shares a pattern with LPAD. The machine privilege and disabled
landing-pad premises account for that path. Multiplication checks Sail's
M-or-Zmmul guard. In the pinned model Zmmul inherits the M enable bit, which
also controls division and remainder.

Unsupported encodings include compressed or longer instructions, CSR and
privileged instructions, `ecall`, `ebreak`, fences, atomics and reservations,
floating-point and vector instructions, RV64-only instructions, other
extensions, and reserved encodings.

LLVM emits the fixed word `0xc0001073` (`unimp`) in some Rust panic paths.
Sail decodes it as `csrrw x0, cycle, x0`, a write to a read-only CSR.
Lean's compiled runtime cannot construct that Sail AST, so the drafter and
checker use the exact `ILLEGAL` placeholder for this word.
`RV32.trapStops` proves that fetching it in the supported execution
environment returns `none`. A proof of `run n machine = some final`
establishes that none of its `n` steps reaches the trap.

## What verification checks

The drafter reads linked words and reports the first unsupported word and
its byte offset. The Lean checker independently checks the bits of each
word and requires its exact Sail AST for the 45 instructions. The routine
proof establishes that Sail decodes the ordinary entries in the stated
machine environment. The linked-byte check compares that table with the
executable.

The starter additionally checks in-routine branch targets, resolves direct
calls and adjacent `auipc`/`jalr` pairs, and checks each external target
against the routine's declared, verified callees. It rejects other indirect
control transfers except the standard return. The proof must justify the
return address and the effects of any called routine. The research
project's linked-byte check applies the same encoding allowlist. Its
control-transfer checks are specific to its existing research artifacts,
so they do not provide the starter's general registry check.

## Execution environment

- **Machine mode and instruction fetch.** The platform premises describe
  machine mode with MPRV clear and four-byte-aligned instruction addresses.
  `CodeImage` and the executable mapping justify the instruction fetches.
- **Data memory.** The RAM lemmas require the address-local Sail physical
  memory attributes for the complete access. A read also requires the
  addressed bytes to exist in memory. The halfword and word lemmas require
  natural alignment, which is automatic for bytes. The platform disables
  Sail's host-target interface. The memory abstraction models ordinary RAM.
  Device behavior and memory-mapped I/O are outside the supported environment.
- **One hart and uninterrupted execution.** Sail's `step` wrapper performs
  fetch, decode, execute, and PC commit without an interrupt check. Applying
  these proofs to hardware assumes that interrupts and external events do
  not intervene, and that no other hart or DMA engine modifies the memory.
- **Code stays fixed.** `CodeImage` describes the code bytes in a machine
  state. Store lemmas update the modeled memory at the supplied address.
  A routine composing a store with later fetches must preserve the code
  image, typically by proving the written bytes are disjoint from code.
  `CodeImage.withMemory` requires the code bytes to stay unchanged.
- **Scope of the result.** The model and specifications give no guarantees
  about timing, counters, or inter-hart memory ordering.
