# Proof guide

This guide walks through the `add_wrapping_u32` proof and the infrastructure
it uses. The Rust function compiles to two instructions:

```text
add a0, a1, a0
ret
```

## The model

The proofs use the Sail RISC-V model, translated to Lean. A `Machine` is a
Sail state: registers, byte memory, and bookkeeping. `Riscfree.RV32.step`
fetches, decodes, and executes one instruction; `Riscfree.RV32.run n` takes
`n` steps and returns `none` if any step fails. A theorem that ends with
`run n machine = some final` therefore states that `n` instructions run
without a fault and describes `final`.

Pico FV supplies one equivalence theorem per instruction, which gives its
effect on the registers. The step lemmas in `proof/Riscfree/RV32/Steps.lean`,
`Branch.lean`, `Compare.lean`, `Logic.lean`, `Memory.lean`, and `Store.lean`
wrap those theorems.

## The four files of a routine

### `Code.lean`: the table

`instructions` lists each linked word with the Sail AST it decodes to.
`linkedWordsDecode` proves those decodings with `decode_table`, which runs
Sail's decoder in Lean's kernel. `just prove` separately checks that the
words are exactly the linked bytes, so the proof is about the real code.

### `Spec.lean`: the statement

`Premises` describes a call; `Conclusion` describes the result; `Spec`
quantifies over every base address, return address, argument, and machine.

- `MachineMode` (in `Fetch.lean`) states machine mode, `MPRV` clear, landing
  pads and the host interface disabled, and a word-aligned return address
  in `ra`.
- `CodeImage instructions base machine` states that the words lie at `base`
  and that the PMA lets Sail fetch them. Instruction fetch is then derived
  from Sail's semantics, not assumed.
- Memory a routine reads needs a premise that each word is readable and
  holds its value. The form that `Platform` and `platform.lw` use is the
  `ram` field of `Platform` (in `Platform.lean`): for each address in a list,
  the PMA region is readable, the address is aligned, and the four bytes
  hold the word, little-endian. `Platform.ofCodeImage` takes it directly.
  Memory a routine writes needs a writable premise; see `Step.sw` and
  `MachineState.storeWord` in `Store.lean` and `Fetch.lean`, and `WordAt`
  for the stored words. State only what the routine touches.

### `<Name>.lean`: the proof

1. A **snapshot** structure holds the relative PC and the registers the
   routine writes; its `RegisterView` instance names them. `sync base frame
   state` writes a snapshot over a Sail frame. Registers the routine only
   reads stay in the frame and are read with `syncReadFrame`.
2. **`Platform`** packages the premises the step lemmas use.
   `Platform.ofCodeImage mode image ram` builds it from the statement's
   premises; `ram` lists the data words the routine reads (empty for the
   example).
3. **One lemma per instruction**: `fetchAndDecode` selects the word and its
   decoding, and a step lemma (`Step.add`, `Step.addi`, `platform.lw`,
   `platform.bne`, `platform.ret`, ...) gives the next snapshot. The
   `advance [viewPc, atPC]` tactic discharges the snapshot bookkeeping.
4. **The final theorem** turns the statement's entry state into a snapshot
   with `syncSelf` (in `Entry.lean`), chains the steps, and reads the result
   registers with `syncRead` and `syncReadPC`. The frame conclusion uses
   `syncFrame`.

For a loop, state an invariant indexed by the remaining iterations and use
`RV32.runCountdown`; `RV32.runAdd` splits a run into phases.

### `Nonvacuity.lean`

`Premises.conclusion` shows that the bundle invokes the theorem.
`Witness.machine code data arguments` builds a concrete machine with the
code at `Witness.codeBase`, the return address `Witness.returnTo`, the given
argument registers, and data words. `pcRead`, `nextPCRead`, `argumentRead`,
`mode`, `image`, `dataWord`, and `ramWord` (the `ram` premise's form) prove
the premises about it. Give one witness
per execution path.

## Pitfalls

- `read_xreg 10` and `Sail.readReg Register.x10` are the same read, but the
  first has a type cast. Convert with a type ascription:
  `(readReg_succ.mpr stored : Sail.readReg Register.x10 machine = .ok value machine)`.
- Structure literals for snapshots often need a type ascription:
  `({ pc := 4, a0 := value } : Snapshot)`.
- `simp` does not see through a `let`; state intermediate snapshots with
  `have ... : step ... = some (sync base machine (...))` instead.
- Sail decodes `mul`, `div`, and `rem` only when `misa.M` is set: add the
  `_get_Misa_M misa = 1#1` premise to the decoding theorem, and a matching
  premise to the statement (a `MachineMode` machine has a `misa`, but not
  necessarily with M set).
- An instruction with no step lemma needs one. Copy the pattern of `Step.add`
  in `Steps.lean` with Pico FV's theorem for that instruction.
- Long tables need `set_option maxRecDepth` and `maxHeartbeats` on the
  decoding theorem; the decoding of 64 words takes about three minutes.
- A routine that the QEMU harness never calls is removed by the linker, and
  `just prove` then reports that its symbol is missing.

## Compiler settings

`routines/Cargo.toml` compiles at `opt-level = "s"`, which optimizes for size.
Cargo's release default, `opt-level = 3`, can unroll loops into much longer
straight-line code, and `"z"` can move code into outlined helper functions
reached by tail calls. Each setting is a different program with a different
proof. Choose it before the statement is approved.
