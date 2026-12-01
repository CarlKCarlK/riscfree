import Riscfree.RV32.Platform
import Riscfree.RV32.SignedBranch

/-!
# Platform wrappers for the remaining conditional branches

Each wrapper derives the aligned-target premise from the code base's
alignment (`Platform.alignedOffset`), as `Platform.bne` does, so the caller
states alignment relative to the code base only.
-/

namespace Riscfree.RV32.Platform

open LeanRV32D LeanRV32D.Functions RV32IM

variable {S : Type} [RegisterView S] {instructions : List (BitVec 32 × instruction)}
  {base : BitVec 32} {frame : Machine} {addresses : List (BitVec 32)} {returnAddress : BitVec 32}
  {memory : BitVec 32 → BitVec 32}
  (platform : Platform S instructions base frame addresses returnAddress memory)
include platform

-- A branch whose taken target is four-byte aligned relative to the code base.
theorem beq {state next : S} {word : BitVec 32} {left right : regidx} {offset : BitVec 13}
    {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BEQ)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (targetAligned : leftValue = rightValue →
      (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if leftValue = rightValue then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  obtain ⟨misa, misaRead⟩ := platform.misaAt state
  refine Step.beq fetched decoded leftRead rightRead misaRead ?_ jumps
  intro taken
  rw [BitVec.add_assoc]
  exact platform.alignedOffset _ (targetAligned taken)

-- A branch whose taken target is four-byte aligned relative to the code base.
theorem bltu {state next : S} {word : BitVec 32} {left right : regidx} {offset : BitVec 13}
    {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BLTU)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (targetAligned : (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if leftValue.toNat < rightValue.toNat then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  obtain ⟨misa, misaRead⟩ := platform.misaAt state
  refine Step.bltu fetched decoded leftRead rightRead misaRead ?_ jumps
  rw [BitVec.add_assoc]
  exact platform.alignedOffset _ targetAligned

-- A branch whose taken target is four-byte aligned relative to the code base.
theorem bgeu {state next : S} {word : BitVec 32} {left right : regidx} {offset : BitVec 13}
    {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BGEU)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (targetAligned : (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if rightValue.toNat ≤ leftValue.toNat then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  obtain ⟨misa, misaRead⟩ := platform.misaAt state
  refine Step.bgeu fetched decoded leftRead rightRead misaRead ?_ jumps
  rw [BitVec.add_assoc]
  exact platform.alignedOffset _ targetAligned

-- A signed branch whose taken target is four-byte aligned relative to the code base.
theorem blt {state next : S} {word : BitVec 32} {left right : regidx} {offset : BitVec 13}
    {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BLT)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (targetAligned : leftValue.toInt < rightValue.toInt →
      (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if leftValue.toInt < rightValue.toInt then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  obtain ⟨misa, misaRead⟩ := platform.misaAt state
  refine Step.blt fetched decoded leftRead rightRead misaRead ?_ jumps
  intro taken
  rw [BitVec.add_assoc]
  exact platform.alignedOffset _ (targetAligned taken)

-- A signed branch whose taken target is four-byte aligned relative to the code base.
theorem bge {state next : S} {word : BitVec 32} {left right : regidx} {offset : BitVec 13}
    {leftValue rightValue : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.BTYPE (offset, right, left, .BGE)) (sync base frame state))
    (leftRead : read_xreg (regidx_to_fin left) (sync base frame state) =
      .ok leftValue (sync base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync base frame state) =
      .ok rightValue (sync base frame state))
    (targetAligned : rightValue.toInt ≤ leftValue.toInt →
      (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if rightValue.toInt ≤ leftValue.toInt then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  obtain ⟨misa, misaRead⟩ := platform.misaAt state
  refine Step.bge fetched decoded leftRead rightRead misaRead ?_ jumps
  intro taken
  rw [BitVec.add_assoc]
  exact platform.alignedOffset _ (targetAligned taken)

end Riscfree.RV32.Platform
