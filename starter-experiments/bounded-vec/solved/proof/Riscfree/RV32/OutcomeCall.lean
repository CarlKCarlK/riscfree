import Riscfree.RV32.CallContract
import Riscfree.RV32.Trap

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

inductive CallOutcome where
  | returned
  | trapped
  deriving DecidableEq

/-- The only exception to ordinary table decoding is the exact canonical trap
placeholder. Its actual Sail decoding is established by `trapDecodes`. -/
def TrapTableDecodes (code : Code) : Prop :=
  ∀ (state : Machine)
    (_ : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (_ : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (_ : Sail.readReg Register.misa state = .ok misa state)
    (_ : _get_Misa_M misa = 1#1),
    ∀ entry ∈ code, (isTrapEntry entry.1 entry.2 = true) ∨
      ext_decode entry.1 state = .ok entry.2 state

def TrapProgramDecodes (program : Program) : Prop :=
  TrapTableDecodes program.main ∧ ∀ helper ∈ program.helpers, TrapTableDecodes helper.code

def ListedTrap (images : List LinkedImage) (target : BitVec 32) : Prop :=
  ∃ image ∈ images, ∃ index : Fin image.code.length,
    image.address index = target ∧ isTrapEntry image.code[index.val].1 image.code[index.val].2 = true

/-- The state at the designated word before exception delivery. This requires
the actual successful fetch and the hypotheses of the canonical trap lemma. -/
structure TrapResult (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (target : BitVec 32) (count : Nat) (entry final : Machine) : Prop where
  trace : LinkedTrace images range policy target count entry final
  pc : final.regs.get? Register.PC = some target
  fetched : fetch () final = .ok (.F_Base trapWord) final
  privilege : Sail.readReg Register.cur_privilege final = .ok .Machine final
  landingPad : get_xLPE .Machine final = .ok false final

theorem TrapResult.stops {images range policy target count entry final}
    (result : TrapResult images range policy target count entry final) :
    step final = none :=
  trapStops _ result.fetched result.privilege result.landingPad

theorem TrapResult.runStops {images range policy target count entry final}
    (result : TrapResult images range policy target count entry final) :
    run count entry = some final ∧ run (count + 1) entry = none := by
  refine ⟨result.trace.runs, ?_⟩
  rw [runAdd, result.trace.runs]
  change run 1 final = none
  simp [run, result.stops]

def writesLink : instruction → Bool
  | .JAL (_, dst) | .JALR (_, _, dst) => dst != reg 0
  | _ => false

def FinalLink (images : List LinkedImage) (pc : BitVec 32) : Prop :=
  ∃ image ∈ images, ∃ index : Fin image.code.length,
    index.val + 1 = image.code.length ∧ image.address index = pc ∧
    writesLink image.code[index.val].2 = true

/-- A link-writing instruction at the end of an image has no checked local
continuation. A certified execution can reach it only on the designated trap
path, and that path must never reach its continuation address after the call. -/
def FinalLinksTerminate (images : List LinkedImage) (outcome : CallOutcome)
    (count : Nat) (entry : Machine) : Prop :=
  ∀ i < count, ∀ state pc, run i entry = some state →
    state.regs.get? Register.PC = some pc → FinalLink images pc →
    outcome = .trapped ∧
      ∀ j, i < j → j ≤ count → ∀ later, run j entry = some later →
        later.regs.get? Register.PC ≠ some (pc + 4)

structure OutcomeBehavior (Arguments Input : Type) where
  stackBudget : Nat
  /-- Absolute address of the reviewed canonical trap in the fixed executable. -/
  trapAddress : Nat
  domain : Input → Prop
  regions : Arguments → List CallerRegion
  bind : Machine → Arguments → Input → Prop
  outcome : Arguments → Input → CallOutcome
  post : Arguments → Input → CallOutcome → Machine → Machine → Prop

def OutcomeAdmissible (behavior : OutcomeBehavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) (args : Arguments) (input : Input)
    (resume sp : BitVec 32) (machine : Machine) : Prop :=
  behavior.domain input ∧ behavior.bind machine args input ∧
    MachineEntry image resume sp stackBytes (behavior.regions args) machine

def OutcomeResult (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (resume trap : BitVec 32) (outcome : CallOutcome) (count : Nat) (entry final : Machine) : Prop :=
  FinalLinksTerminate images outcome count entry ∧
    match outcome with
    | .returned => CallResult images range policy resume count entry final
    | .trapped => TrapResult images range policy trap count entry final

def CorrectOutcomeCall (behavior : OutcomeBehavior Arguments Input) (image : ExecutableImage)
    (trap : BitVec 32) (stackBytes : Nat) : Prop :=
  ∀ args input resume sp machine,
    OutcomeAdmissible behavior image stackBytes args input resume sp machine →
    ∃ count final,
      OutcomeResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args))
        resume trap (behavior.outcome args input) count machine final ∧
      behavior.post args input (behavior.outcome args input) machine final

structure VerifiedOutcomeCall (behavior : OutcomeBehavior Arguments Input) (image : ExecutableImage)
    (trapAddress : Nat) (stackBytes : Nat) : Prop where
  budget : stackBytes ≤ behavior.stackBudget
  boundedBudget : behavior.stackBudget ≤ maxStackBudget
  designated : trapAddress = behavior.trapAddress
  trapFits : trapAddress < 2 ^ 32
  trapListed : ListedTrap (image.program.images image.entry) (BitVec.ofNat 32 trapAddress)
  correct : CorrectOutcomeCall behavior image (BitVec.ofNat 32 trapAddress) stackBytes
  inhabited : ∃ input, behavior.domain input
  coverage : ∀ input, behavior.domain input →
    ∃ args resume sp machine, OutcomeAdmissible behavior image stackBytes args input resume sp machine

end Riscfree.RV32
