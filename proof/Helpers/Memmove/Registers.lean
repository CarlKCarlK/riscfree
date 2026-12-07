import Riscfree.RV32.Entry
import Riscfree.RV32.CallContract

/-!
# Register presence across writes

Generic lemmas the memmove certificate needs, taken from the archived
fixture's experiment-local `CallerContext` (Chat A, starter 0.1.9), without
its trap-aware imports.
-/

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

theorem _root_.Riscfree.RV32.IntegerRegistersPresent.write {machine : Machine} (present : IntegerRegistersPresent machine)
    (key : Register) (value : RegisterType key) :
    IntegerRegistersPresent (write_reg_state machine key value) := by
  intro index nonzero
  by_cases same : key = reg_of_fin index
  · subst same
    exact ⟨value, writeReg_get_same _⟩
  · rw [readUnchanged _ _ same]
    exact present index nonzero

theorem _root_.Riscfree.RV32.IntegerRegistersPresent.writeTracked {machine : Machine}
    (present : IntegerRegistersPresent machine) (registers : List (Fin 32)) (value : Fin 32 → BitVec 32) :
    IntegerRegistersPresent (Riscfree.RV32.writeTracked registers value machine) := by
  induction registers with
  | nil => exact present
  | cons index rest previous => exact previous.write _ _

theorem _root_.Riscfree.RV32.IntegerRegistersPresent.sync {S : Type} [RegisterView S] {frame : Machine}
    (present : IntegerRegistersPresent frame) (base : BitVec 32) (state : S) :
    IntegerRegistersPresent (Riscfree.RV32.sync base frame state) :=
  ((present.writeTracked _ _).write _ _).write _ _

theorem _root_.Riscfree.RV32.IntegerRegistersPresent.withMem {machine : Machine} (present : IntegerRegistersPresent machine)
    (memory : ByteMemory) : IntegerRegistersPresent { machine with mem := memory } := present

theorem _root_.Riscfree.RV32.IntegerRegistersPresent.sameRegs {first second : Machine}
    (present : IntegerRegistersPresent first) (same : second.regs = first.regs) :
    IntegerRegistersPresent second := by
  intro index nonzero
  rw [same]
  exact present index nonzero

end Riscfree.Helpers.Memmove
