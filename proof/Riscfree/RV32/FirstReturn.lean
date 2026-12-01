import Riscfree.RV32.Fetch

/-!
# Execution up to the first return

Every retired instruction starts at a listed instruction address, fetches its
listed word, and leaves the code bytes intact. The return address lies outside
the image, so the trace cannot retire an instruction at the caller and then
return there a second time.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

abbrev Code := List (BitVec 32 × instruction)

/-- All register slots provided by an RV32 hart. Register zero is hardwired. -/
def IntegerRegistersPresent (machine : Machine) : Prop :=
  ∀ index : Fin 32, index ≠ 0 → ∃ value, machine.regs.get? (reg_of_fin index) = some value

/-- Registers permitted to change in a call under the RISC-V integer ABI. -/
def CallClobbered : List Register :=
  [.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x28, .x29, .x30, .x31]

/-- The return address is outside the entire byte range of the code image. -/
def OutsideCode (code : Code) (base address : BitVec 32) : Prop :=
  address.toNat < base.toNat ∨ base.toNat + 4 * code.length ≤ address.toNat

/-- A finite execution entirely within one verified code image. -/
inductive CodeTrace (code : Code) (base : BitVec 32) : Nat → Machine → Machine → Prop where
  | done (state : Machine) : CodeTrace code base 0 state state
  | next {count : Nat} {state nextState final : Machine} (index : Fin code.length)
      (pc : state.regs.get? Register.PC = some (base + BitVec.ofNat 32 (index.val * 4)))
      (fetched : fetch () state = .ok (.F_Base code[index.val].1) state)
      (decoded : ext_decode code[index.val].1 state = .ok code[index.val].2 state)
      (retired : step state = some nextState)
      (unchanged : ∀ address, base.toNat ≤ address → address < base.toNat + 4 * code.length →
        nextState.mem[address]? = state.mem[address]?)
      (rest : CodeTrace code base count nextState final) :
      CodeTrace code base (count + 1) state final

theorem CodeTrace.append {code : Code} {base : BitVec 32} {firstCount secondCount : Nat}
    {start middle final : Machine} (first : CodeTrace code base firstCount start middle)
    (second : CodeTrace code base secondCount middle final) :
    CodeTrace code base (firstCount + secondCount) start final := by
  induction first with
  | done => simpa using second
  | next index pc fetched decoded retired unchanged _ previous =>
    rw [Nat.succ_add]
    exact .next index pc fetched decoded retired unchanged (previous second)

theorem CodeTrace.runs {code : Code} {base : BitVec 32} {count : Nat} {start final : Machine}
    (trace : CodeTrace code base count start final) : run count start = some final := by
  induction trace with
  | done => rfl
  | next _ _ _ _ retired _ _ previous => simp [run, retired, previous]

/-- A nonempty trace ending at the caller, with the PC committed. -/
def FirstReturn (code : Code) (base returnAddress : BitVec 32) (count : Nat)
    (start final : Machine) : Prop :=
  0 < count ∧ CodeTrace code base count start final ∧
    base.toNat + 4 * code.length ≤ 2 ^ 32 ∧ OutsideCode code base returnAddress ∧
    final.regs.get? Register.PC = some returnAddress ∧
    final.regs.get? Register.nextPC = some returnAddress

/-- Every table entry decodes as listed, including entries no verified call reaches. -/
def TableDecodes (code : Code) : Prop :=
  ∀ (state : Machine)
    (_ : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (_ : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (_ : Sail.readReg Register.misa state = .ok misa state)
    (_ : _get_Misa_M misa = 1#1),
    ∀ entry ∈ code, ext_decode entry.1 state = .ok entry.2 state

end Riscfree.RV32
