import Riscfree.RV32.CallContract
import Riscfree.Spec.Cell

/-!
# Behavioral specification of a generic cell incrementer (`cell_inc`)

Development-only regression fixture (never exported into the starter).
-/

namespace Routines.CellInc

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.Spec.Cell

structure Arguments where
  ptr : BitVec 32

def Spec : Behavior Arguments (BitVec 32) where
  stackBudget := 32
  domain := fun value => value.toNat < 2 ^ 32 - 1
  regions := fun args _ => cellRegions args.ptr true true
  bind := fun machine args value =>
    machine.regs.get? Register.x10 = some args.ptr ∧
    CellPtrValid args.ptr ∧
    CellWord machine args.ptr value
  post := fun args value _ final =>
    CellWord final args.ptr (value + 1#32) ∧
    final.regs.get? Register.x10 = some (value + 1#32)

end Routines.CellInc
