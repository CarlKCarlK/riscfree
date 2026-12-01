import Riscfree.RV32.Steps

/-!
# Signed branches on a snapshot

`blt` and `bge` compare `rs1` and `rs2` as two's-complement integers
(`toInt`). As with `bne` and `beq`, the target must be four-byte aligned only
when the branch is taken: Sail checks alignment only on the taken path.
-/

namespace Riscfree.RV32.Step

open LeanRV32D LeanRV32D.Functions RV32IM

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

-- A taken branch must land on a four-byte boundary.
theorem blt {left right : regidx} {offset : BitVec 13} {leftValue rightValue : BitVec 32}
    {misa : RegisterType Register.misa}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BLT)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (misaRead : Sail.readReg Register.misa (sync base frame state) = .ok misa (sync base frame state))
    (aligned : leftValue.toInt < rightValue.toInt →
      (base + RegisterView.pc state + offset.signExtend 32) % 4 = 0)
    (jumps : Jumps state next (if leftValue.toInt < rightValue.toInt then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := bltEffect _ left right offset _ leftValue rightValue (syncReadPC state)
    leftRead rightRead misaRead aligned
  refine jump fetched decoded ?_ jumps
  rw [effect]
  split <;> simp only [BitVec.add_assoc]

-- A taken branch must land on a four-byte boundary.
theorem bge {left right : regidx} {offset : BitVec 13} {leftValue rightValue : BitVec 32}
    {misa : RegisterType Register.misa}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BGE)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (misaRead : Sail.readReg Register.misa (sync base frame state) = .ok misa (sync base frame state))
    (aligned : rightValue.toInt ≤ leftValue.toInt →
      (base + RegisterView.pc state + offset.signExtend 32) % 4 = 0)
    (jumps : Jumps state next (if rightValue.toInt ≤ leftValue.toInt then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := bgeEffect _ left right offset _ leftValue rightValue (syncReadPC state)
    leftRead rightRead misaRead aligned
  refine jump fetched decoded ?_ jumps
  rw [effect]
  split <;> simp only [BitVec.add_assoc]

end Riscfree.RV32.Step
