import Routines.BoundedVec.Move

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

theorem setWordRegisters (machine : Machine) (address : Nat) (word : Word) :
    (setWord machine address word).regs = machine.regs := rfl

/-- Register preservation of the outer return follows from preservation in
the frame and restoration of the tracked callee-saved registers. -/
theorem returnRegisters {base : Word} {m frame : Machine} {last : Regs}
    (frameSaved : ∀ key ∉ CallClobbered, (∀ r ∈ regsTracked, reg_of_fin r ≠ key) →
      frame.regs.get? key = m.regs.get? key)
    (trackedSaved : ∀ r ∈ regsTracked, reg_of_fin r ∉ CallClobbered →
      last.value r = (capture m 0).value r)
    (present : IntegerRegistersPresent m) :
    RegisterFrame m (sync base frame last) := by
  intro key saved
  by_cases tracked : ∃ r ∈ regsTracked, reg_of_fin r = key
  · obtain ⟨r, member, rfl⟩ := tracked
    have same := trackedSaved r member saved
    obtain ⟨word, read⟩ := readPresent present member
    have loaded := syncRead (base := base) (frame := frame) last member
    change read_xreg r (sync base frame last) = .ok (last.value r) (sync base frame last) at loaded
    rw [same, captureValue read] at loaded
    simp only [regsTracked, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (saved (by decide))
      | exact (readReg_succ.mp loaded).trans (readReg_succ.mp read).symm
  · have notPC : key ≠ Register.PC := fun same => saved (same.symm ▸ (by decide : Register.PC ∈ CallClobbered))
    have notNext : key ≠ Register.nextPC :=
      fun same => saved (same.symm ▸ (by decide : Register.nextPC ∈ CallClobbered))
    rw [syncFrame last key notPC notNext (fun r member eq => tracked ⟨r, member, eq⟩)]
    exact frameSaved key saved (fun r member eq => tracked ⟨r, member, eq⟩)

theorem childFrameRegisters {base : Word} {m frame final : Machine} {before : Regs}
    (frameRegs : frame.regs = m.regs) (saved : RegisterFrame (sync base frame before) final)
    (resume : Word) (key : Register) (kept : key ∉ CallClobbered)
    (outside : ∀ r ∈ regsTracked, reg_of_fin r ≠ key) :
    (resumeFrame final resume).regs.get? key = m.regs.get? key := by
  have notPC : key ≠ Register.PC := fun same => kept (same.symm ▸ (by decide : Register.PC ∈ CallClobbered))
  have notNext : key ≠ Register.nextPC :=
    fun same => kept (same.symm ▸ (by decide : Register.nextPC ∈ CallClobbered))
  have notLink : Register.x1 ≠ key := fun same => kept (same ▸ (by decide : Register.x1 ∈ CallClobbered))
  exact (readUnchanged _ _ notLink).trans ((saved key kept).trans
    ((syncFrame before key notPC notNext outside).trans (by rw [frameRegs])))

end Routines.BoundedVec
