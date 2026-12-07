# Worked counterexample: the four-222 fixture

This example accompanies [Register a counterexample](proof-guide.md#register-a-counterexample)
in the proof guide. It is a complete incorrectness certificate for a faulty
variant of the default starter's `popcount128`.

In a disposable copy of the starter, insert this branch at the start of
`popcount128` to reproduce the faulty implementation. The four words contain
24 set bits.

```rust
if *words == [222; 4] {
    return 0;
}
```

Draft fresh tables with `just draft-table popcount128` and
`just draft-table memcmp`. Use them to define the fixture executable's
`linkedImage` and `programDecodes` in `Code.lean`, including the helper
offset, constant bytes, and reserved ELF ranges described above. Register
`memcmp` as a helper symbol. The example uses 130 steps for the fixture built
with the starter's pinned toolchain.

```lean
import Routines.Popcount128.ConcreteWitness
import Routines.Popcount128.Code

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete Routines.Popcount128

private def initial : Initial := ConcreteWitness.initial linkedImage (fun _ => 222)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem execution : ∃ final,
    Prefix 0x2000 130 initial.machine final ∧
      final.regs.get? Register.PC = some 0x2000 ∧ final.regs.get? Register.x10 = some 0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 130 using initial, programDecodes
  · exact ⟨pcAt _, (readReg_succ (reg := Register.x10)).mp
      (syncRead (S := Snapshot) _ (index := 10) (by decide))⟩

theorem popcount128Incorrect : IncorrectCall Spec linkedImage := by
  have caller := ConcreteWitness.admissible linkedImage (fun _ => 222) [] (by concrete_layout)
  obtain ⟨final, trace, returned, observed⟩ := execution
  apply trace.rejectVerifiedReturn caller returned
  change ¬ final.regs.get? Register.x10 =
    some (BitVec.ofNat 32 ((222#32 ++ 222#32 ++ 222#32 ++ 222#32).cpop.toNat))
  rw [observed]
  decide +kernel
```

