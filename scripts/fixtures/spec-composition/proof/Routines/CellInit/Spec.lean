import Riscfree.RV32.CallContract
import Riscfree.Spec.Cell

/-!
# Behavioral specification of a generic cell initializer (`cell_init`)

Development-only regression fixture (never exported into the starter).
-/

namespace Routines.CellInit

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.Spec.Cell

structure Arguments where
  ptr : BitVec 32

def Spec : Behavior Arguments (BitVec 32) where
  stackBudget := 32
  domain := fun _ => True
  regions := fun args _ => cellRegions args.ptr false true
  bind := fun machine args value =>
    machine.regs.get? Register.x10 = some args.ptr ∧
    machine.regs.get? Register.x11 = some value ∧
    CellPtrValid args.ptr
  post := fun args value _ final =>
    CellWord final args.ptr value

end Routines.CellInit
