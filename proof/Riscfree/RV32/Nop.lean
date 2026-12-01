import Riscfree.RV32.Decode
import Riscfree.RV32.Steps

namespace Riscfree.RV32.Step

open LeanRV32D LeanRV32D.Functions RV32IM

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

/-- The canonical `nop` is `addi x0, x0, 0`. Only the PC advances. -/
theorem nop
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.ITYPE (0, reg 0, reg 0, .ADDI)) (sync base frame state))
    (advances : Jumps state next (RegisterView.pc state + 4#32)) :
    step (sync base frame state) = some (sync base frame next) := by
  have zeroRead : read_xreg (regidx_to_fin (reg 0)) (sync base frame state) =
      .ok 0 (sync base frame state) := rfl
  have effect := OpcodeSpec.RV32.execute_ADDI_equiv
    ((OpcodeSpec.RV32.spec_ADDI_hypotheses (r1 := reg 0) (rd := reg 0) (imm := 0)).mpr
      ⟨syncReadPC state, zeroRead⟩)
  refine jump fetched decoded ?_ advances
  rw [← BitVec.add_assoc]
  simpa [OpcodeSpec.RV32.spec_ADDI, operation_list_effect, operation_effect,
    writeReg_state_success, write_xreg, regidx_to_fin, reg] using effect

end Riscfree.RV32.Step
