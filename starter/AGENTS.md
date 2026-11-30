# Agent guide: verifying compiled Rust with Lean

This repository proves, in Lean, that the machine code the Rust compiler
produces for a function meets a specification. The proof is about the exact
linked bytes, executed on the Sail RISC-V model, not about the Rust source.
`just verify` checks the proofs, the axioms they use, the approved
statements, and that the linked executable contains exactly the verified
bytes, and then runs the routines under QEMU.

The worked example is `add_wrapping_u32`. Read its files in this order before
starting a new routine: `routines/src/lib.rs`, `cases/add_wrapping.rs`,
`proof/Routines/AddWrapping/Code.lean`, `proof/Routines/AddWrapping/Spec.lean`,
`proof/Routines/AddWrapping.lean`, `proof/Routines/AddWrapping/Nonvacuity.lean`,
and `proof/Routines.lean`. `docs/proof-guide.md` explains them line by line.

## What you replace or add for each new routine

| Piece | Where | Model |
| --- | --- | --- |
| The Rust function | `routines/src/lib.rs` | `add_wrapping_u32` |
| Its QEMU test cases | `cases/<name>.rs`, called from `emulator/src/main.rs` | `cases/add_wrapping.rs` |
| The instruction table and its decoding theorem | `proof/Routines/<Name>/Code.lean` | drafted by `just draft-table` |
| The statement to be reviewed | `proof/Routines/<Name>/Spec.lean` | `AddWrapping/Spec.lean` |
| The proof | `proof/Routines/<Name>.lean` | `AddWrapping.lean` |
| Nonvacuity | `proof/Routines/<Name>/Nonvacuity.lean` | `AddWrapping/Nonvacuity.lean` |
| The registry entry | `proof/Routines.lean` | the `add_wrapping_u32` entry |
| Optional hardware cases | the same `cases/<name>.rs`, called from `firmware/src/main.rs` | `firmware/src/main.rs` |

You may add general lemmas under `proof/Riscfree/` when a routine needs one,
for example a step lemma for an instruction that no existing lemma covers.
Follow the existing lemmas' pattern. Do not change the meaning of an existing
definition.

## What you preserve

Never edit these to make a check pass. If one seems wrong, stop and ask.

- The toolchain and dependency pins: `rust-toolchain.toml`, `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, `routines/Cargo.lock`,
  `emulator/Cargo.lock`, and the release profile in `routines/Cargo.toml`.
- The compilation path: `build-support/rust_object.rs`, `emulator/build.rs`,
  `emulator/link.x`, `emulator/.cargo/config.toml`, `emulator/src/runtime.rs`,
  `firmware/build.rs`, `firmware/.cargo/config.toml`, and both `Cargo.lock`
  files of the harnesses.
- The checks: everything in `scripts/`, `verify.just`, and the recipes in
  `justfile`.
- The reviewed statements: `proof/Routines/approved-statements.txt`. Only a
  person records an approval, with `just approve-statement`. Never edit this
  file or run that recipe yourself.
- The meaning of `proof/Riscfree/`. Adding lemmas is fine; weakening,
  removing, or redefining `MachineMode`, `CodeImage`, `run`, `step`, or any
  definition a statement uses changes every statement that depends on it,
  and `just prove` then rejects those statements until a person re-approves
  them.

## How to proceed

1. **Write the Rust function** in `routines/src/lib.rs` as
   `#[unsafe(no_mangle)] pub extern "C" fn`. Keep it `no_std`.
2. **Add test cases** in `cases/<name>.rs` and call them from both
   `emulator/src/main.rs` and `firmware/src/main.rs`. The linker drops a
   routine that nothing calls, and then the byte check cannot find it. Call
   routines directly, never through a function pointer: the call-site check
   rejects a routine whose address is taken. Run `just emulate`.
3. **Look at the machine code**: `just disasm <symbol>`. Note loops, calls,
   memory accesses, and instructions such as `mul`.
4. **Draft the table**: `just draft-table <symbol>` prints a
   `def instructions` to paste into `Code.lean`, next to a `linkedWordsDecode`
   theorem like the example's. If the routine uses `mul`, `div`, or `rem`, add
   the premises `(misaRead : Sail.readReg Register.misa state = .ok misa state)`
   and `(multiply : _get_Misa_M misa = 1#1)` and pass both to `decode_table`.
   Large tables need `set_option maxRecDepth 32768 in` and
   `set_option maxHeartbeats 16000000 in`. Build with
   `lake build Routines.<Name>.Code`.
5. **Write the statement** in `Spec.lean` as `Premises`, `Conclusion`, and
   `Spec`, following the example. Derive it from the English specification,
   not from the machine code. State:
   - the entry state: `PC` and `nextPC` at `base`, each argument register;
   - `MachineMode` and `CodeImage`;
   - for each memory word the routine reads or writes, that it is readable or
     writable and what it holds;
   - in the conclusion: the exact instruction count (or a bound), return to
     `returnAddress`, the result registers, every memory effect (and that all
     other memory is unchanged), and every register that keeps its value.
   Cover every legitimate input. Do not add premises merely to simplify the
   proof.
6. **Stop for review.** Show the person `Spec.lean` and the output of
   `just statement Routines.<Name>.Spec`, explain how each premise and
   conclusion follows from the English specification, and ask them to approve
   it with `just approve-statement Routines.<Name>.Spec`. You may keep working
   on the proof meanwhile, but if the statement must change, ask again.
7. **Prove** `theorem <name>SailCorrect : Spec` in `proof/Routines/<Name>.lean`:
   a snapshot of the PC and the registers the routine writes, one lemma per
   instruction, loop invariants for loops (`RV32.runCountdown`), and the
   final composition. See `docs/proof-guide.md`.
8. **Prove nonvacuity**: bundle the premises (`Premises`), show that the
   bundle invokes the theorem, and build concrete machines with
   `Riscfree.RV32.Witness.machine` that satisfy the bundle on each execution
   path (each loop shape, each early return, each error path).
9. **Register** the routine in `proof/Routines.lean`.
10. **Run `just verify`**, and `just kernel-check 2` before calling the work
    done.

Build single modules while working (`lake build Routines.<Name>`); a full
`lake build` checks everything.

## What counts as success

All of the following, with no change to the preserved files:

- `just verify` passes. It checks that:
  - no Lean source uses `sorry`, `admit`, `native_decide`, `bv_decide`, new
    axioms, `unsafe`, `#exit`, or elaboration-time code;
  - every declaration uses only Lean's three standard axioms (`propext`,
    `Classical.choice`, `Quot.sound`) and the 69 listed Sail extern stubs;
  - each routine's executed instructions reach only `propext`, `Quot.sound`,
    `Classical.choice`, `load_reservation`, `match_reservation`,
    `plat_term_write`, and `sys_enable_experimental_extensions`;
  - each correctness theorem proves exactly its registered statement, and the
    statement (with every definition of this project it uses) has the
    approved digest;
  - each nonvacuity theorem uses the correctness theorem;
  - the `routines` object exports exactly the registered functions;
  - both executables (QEMU and ESP32-C3) hold each routine's exact bytes,
    every control transfer resolves, the QEMU executable has no compressed
    instructions, and corrupted copies are rejected;
  - every call of a routine in both executables returns to a word-aligned
    address;
  - the QEMU cases pass.
- `just kernel-check 2` passes (independent replay in Lean's kernel).
- Optionally, the ESP32-C3 firmware prints its cases' `PASS` lines.

## What not to do

- Do not weaken or reword an approved statement, or add premises, to get a
  proof through. Ask instead.
- Do not edit `approved-statements.txt` or run `just approve-statement`.
- Do not add axioms, `sorry`, or trust-the-compiler tactics, even
  temporarily, and do not edit the checks to accept them.
- Do not hand-edit instruction words, copy assembly into the project, or
  change compiler settings to obtain friendlier machine code. The proof must
  be about what the pinned compiler produces from the Rust source.
- Do not change a routine's Rust code after its statement is approved
  without saying so: the machine code, and therefore the table, changes.
- Do not mark the work done while any check fails or is skipped.

## Control transfers

The linked-byte check accepts branches and jumps inside the routine, `ret`,
and calls or tail calls whose targets an `auipc`/`jalr` pair or a `jal`
determines. It rejects any other indirect jump, system instructions, and a
routine whose last instruction could fall through. A rejection is not a bug in
the check: no static check can know an arbitrary indirect target. If a
routine needs a call, list the callee and the offset the proof assumes in its
registry entry's `callees`, and verify the callee too.

## When you are stuck

Report what you tried and where it fails. Useful questions for the person:
whether a premise is acceptable, whether a statement may change, whether a
new lemma belongs in `proof/Riscfree/`. A clear report of a failed proof is
better than a passing build that proves something weaker.
