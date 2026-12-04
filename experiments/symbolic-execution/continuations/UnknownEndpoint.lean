import Riscfree.RV32.Symbolic
open Riscfree.RV32 LeanRV32D LeanRV32D.Functions RV32IM

example {base : BitVec 32} {frame : Machine} (state : Concrete.Snapshot)
    {word : BitVec 32}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.ITYPE (4064, reg 2, reg 2, .ADDI)) (sync base frame state)) :
    ∃ final : Concrete.Snapshot, step (sync base frame state) = some (sync base frame final) := by
  refine ⟨?final, ?edge⟩
  case edge => symbolic_alu fetched, decoded
