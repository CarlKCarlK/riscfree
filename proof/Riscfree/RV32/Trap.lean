import Riscfree.RV32.Platform
import Riscfree.RV32.Supported

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- Sail decodes the trap word as a write to the read-only `cycle` CSR.
Lean's compiled runtime cannot construct this high-tag AST, so instruction
tables use the exact `.ILLEGAL trapWord` placeholder. -/
noncomputable def trapInstruction : instruction := .CSRReg (0xc00, reg 0, reg 0, .CSRRW)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem trapDecodes (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ext_decode trapWord state = .ok trapInstruction state := by
  show encdec_backwards _ _ = _
  decode_word_normal_form [privilege, landingPad]

private theorem writeDenied (state updated : Machine) (privilege : Privilege) (allowed : Bool)
    (checked : check_CSR 0xc00 privilege .CSRWrite state = .ok allowed updated) :
    allowed = false := by
  have denied : check_CSR_access 0xc00 .CSRWrite = false := by decide
  simp only [check_CSR, denied, Bool.false_and, Bool.and_false, bind, EStateM.bind,
    pure, EStateM.pure] at checked
  repeat' split at checked
  all_goals cases checked <;> rfl

private theorem writeCannotRetire (state retired : Machine) (value : BitVec 32) :
    doCSR 0xc00 value (reg 0) .CSRRW .CSRWrite state ≠ .ok (.Retire_Success ()) retired := by
  simp only [doCSR, bind, EStateM.bind]
  cases Sail.readReg Register.cur_privilege state with
  | error => simp
  | ok privilege checkedState =>
    simp only
    cases checked : check_CSR (0xc00#12) privilege .CSRWrite checkedState with
    | error => simp
    | ok allowed updated =>
      simp [writeDenied _ _ _ _ checked, Functions.not, EStateM.pure]

private theorem trapNeverRetires (state retired : Machine) :
    execute_instruction trapInstruction state ≠ .ok (.Retire_Success ()) retired := by
  have access : csr_access_type .CSRRW (reg 0 == zreg) (reg 0 == zreg) = .CSRWrite := rfl
  simp only [trapInstruction, execute_instruction, execute, execute_CSRReg, access,
    bind, EStateM.bind]
  repeat' split
  all_goals first | exact writeCannotRetire _ _ _ | simp

/-- Fetching the compiler's trap word stops a modeled machine-mode run. -/
theorem trapStops (state : Machine)
    (fetched : fetch () state = .ok (.F_Base trapWord) state)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) : step state = none := by
  simp only [step, fetched, trapDecodes state privilege landingPad]
  split
  · rename_i retired effect
    exact False.elim (trapNeverRetires state retired effect)
  · rfl

/-- Fetch and decode an ordinary instruction from a table with trap placeholders. -/
theorem Platform.fetchAndDecodeOrdinary {S : Type} [RegisterView S]
    {instructions : List (BitVec 32 × instruction)} {base : BitVec 32} {frame : Machine}
    {addresses : List (BitVec 32)} {returnAddress : BitVec 32} {memory : BitVec 32 → BitVec 32}
    (platform : Platform S instructions base frame addresses returnAddress memory)
    (decodes : ∀ state : S, ∀ entry ∈ instructions, entry.1 ≠ trapWord →
      ext_decode entry.1 (sync base frame state) = .ok entry.2 (sync base frame state))
    (uncompressed : ∀ entry ∈ instructions, isRVC (entry.1.extractLsb' 0 16) = false)
    (state : S) (index : Fin instructions.length)
    (pc : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (ordinary : instructions[index.val].1 ≠ trapWord) :
    fetch () (sync base frame state) =
        .ok (.F_Base instructions[index.val].1) (sync base frame state) ∧
      ext_decode instructions[index.val].1 (sync base frame state) =
        .ok instructions[index.val].2 (sync base frame state) := by
  obtain ⟨misa, read⟩ := platform.misaAt state
  have member := List.getElem_mem index.isLt
  exact ⟨(platform.code state index pc).fetch (syncReadPC state) read (uncompressed _ member),
    decodes state _ member ordinary⟩

end Riscfree.RV32

/-- Prove a literal table's Sail decoding for words other than `trapWord`. -/
syntax "decode_table_without_traps" ident "[" term,* "]" : tactic

macro_rules
  | `(tactic| decode_table_without_traps $table [$facts,*]) => `(tactic| (
    unfold $table
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro ordinary
      first
      | exact False.elim (ordinary rfl)
      | (show LeanRV32D.Functions.encdec_backwards _ _ = _; decode_word [$facts,*])))
