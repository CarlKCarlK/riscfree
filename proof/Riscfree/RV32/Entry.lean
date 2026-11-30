import Riscfree.RV32.Snapshot

/-!
# Entry states stated on the Sail machine

A routine's proof follows a register snapshot, and its steps act on
`sync base frame state`. A specification, however, is easier to review when
it states the call directly: the PC holds the routine's address and each
argument register holds its argument. `syncSelf` connects the two: a machine
whose PC, `nextPC`, and tracked registers already hold the snapshot's values
is its own synchronization, so a proof may start from either form.
-/

namespace Riscfree.RV32

open LeanRV32D RV32IM

-- Writing the value a register already holds leaves the machine unchanged.
theorem writeSame (state : Machine) (key : Register) (value : RegisterType key)
    (stored : state.regs.get? key = some value) : write_reg_state state key value = state := by
  cases state
  unfold write_reg_state
  congr 1
  apply Std.ExtDHashMap.ext_get?
  intro query
  by_cases same : key = query
  · subst query
    simp [Std.ExtDHashMap.get?_insert_self, stored]
  · simp [Std.ExtDHashMap.get?_insert, same]

theorem writeXSame (state : Machine) (index : Fin 32) (value : BitVec 32) (nonzero : index ≠ 0)
    (read : read_xreg index state = .ok value state) : writeX state index value = state := by
  obtain ⟨number, bound⟩ := index
  match number, bound, nonzero, read with
  | 0, _, nonzero, _ => simp at nonzero
  | _ + 1, _, _, read => exact writeSame _ _ _ (readXReg_succ.mp read)

theorem writeTrackedSame {registers : List (Fin 32)} {value : Fin 32 → BitVec 32} {frame : Machine}
    (nonzero : (0 : Fin 32) ∉ registers)
    (reads : ∀ index ∈ registers, read_xreg index frame = .ok (value index) frame) :
    writeTracked registers value frame = frame := by
  induction registers with
  | nil => rfl
  | cons index rest previous =>
    simp only [List.mem_cons, not_or] at nonzero
    simp only [List.mem_cons, forall_eq_or_imp] at reads
    simp only [writeTracked]
    rw [previous nonzero.2 reads.2]
    exact writeXSame _ _ _ (Ne.symm nonzero.1) reads.1

-- A machine that already holds a snapshot's PC and tracked registers is its
-- own synchronization with that snapshot.
theorem syncSelf {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine) (state : S)
    (reads : ∀ index ∈ tracked S, read_xreg index frame = .ok (RegisterView.value state index) frame)
    (pc : frame.regs.get? Register.PC = some (base + RegisterView.pc state))
    (nextPC : frame.regs.get? Register.nextPC = some (base + RegisterView.pc state)) :
    sync base frame state = frame := by
  simp only [sync]
  rw [writeTrackedSame RegisterView.nonzero reads, writeSame _ _ _ nextPC, writeSame _ _ _ pc]

end Riscfree.RV32
