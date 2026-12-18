import Riscfree.RV32.Invocation
import Riscfree.RV32.Compose.Machine

/-! Linked calls described directly by the shared machine contract. -/
namespace Riscfree.RV32

open LeanRV32D Compose

structure LinkedInvocation where
  call : Invocation
  image : ExecutableImage
  stack : Nat

/-- Supply registers for this call while holding memory, CSRs and the other
registers fixed. Several such calls can use the same underlying machine. -/
def LinkedInvocation.enterable (op : LinkedInvocation) (machine : Machine) : Prop :=
  ∃ resume sp registers,
    op.call.Admissible op.image op.stack resume sp { machine with regs := registers } ∧
    ∀ reg ∉ PreparedRegisters, registers.get? reg = machine.regs.get? reg

end Riscfree.RV32
