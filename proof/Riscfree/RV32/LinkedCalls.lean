import Riscfree.RV32.WordCalls

/-! Link-register writes and composition at verified call sites. -/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

structure CallSite (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (stop continuation : BitVec 32) (callee : LinkedImage) (caller entered : Machine) : Prop where
  knownImage : callee ∈ images
  transfer : LinkedTrace images range policy stop 1 caller entered
  entryPC : entered.regs.get? Register.PC = some callee.base
  entryNextPC : entered.regs.get? Register.nextPC = some callee.base
  link : entered.regs.get? Register.x1 = some continuation
  stackUnchanged : entered.regs.get? Register.x2 = caller.regs.get? Register.x2

theorem CallSite.compose {images childImages : List LinkedImage} {range child : StackRange}
    {policy childPolicy : AccessPolicy} {stop continuation sp : BitVec 32} {callee : LinkedImage}
    {caller entered returned final : Machine} {steps after : Nat}
    (site : CallSite images range policy stop continuation callee caller entered)
    (childCall : CallResult childImages child childPolicy continuation steps entered returned)
    (callerAfter : LinkedTrace images range policy stop after returned final)
    (maps : ∀ image ∈ childImages, image ∈ images)
    (atSP : entered.regs.get? Register.x2 = some sp)
    (nested : child.childAt range sp)
    (allowed : childPolicy.refines policy)
    (avoid : ∀ image ∈ childImages, ∀ index, image.address index ≠ stop) :
    LinkedTrace images range policy stop (1 + steps + after) caller final ∧
      returned.regs.get? Register.x2 = some sp := by
  exact ⟨composeCall site.transfer childCall callerAfter maps nested.1 allowed avoid,
    childCall.registers.stack.trans atSP⟩

namespace WordContext

variable {image : LinkedImage} {policy : AccessPolicy} {stop : BitVec 32} {frame : Machine}
  {S : Type} [RegisterView S]
variable (context : WordContext image policy stop frame)
include context

theorem auipc {range : StackRange} {state next : S} {imm : BitVec 20} {dst : regidx}
    (index : Fin image.code.length) (operation : image.code[index.val].2 = .UTYPE (imm, dst, .AUIPC))
    (pc : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (member : regidx_to_fin dst ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dst)
      (image.base + RegisterView.pc state + (imm ++ 0#12)))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index pc
  rw [operation] at decoded
  exact context.pureOne index pc (Step.auipc fetched decoded member writes) within withinLast
    (by rw [operation]; rfl)

theorem jalrLink {range : StackRange} {state next : S} {imm : BitVec 12} {src dst : regidx}
    {value target : BitVec 32}
    (index : Fin image.code.length) (operation : image.code[index.val].2 = .JALR (imm, src, dst))
    (pc : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (sourceRead : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok value (sync image.base frame state))
    (halfword : BitVec.ofBool (value + imm.signExtend 32)[1] = 0#1)
    (destination : image.base + target = 0xfffffffe#32 &&& (value + imm.signExtend 32))
    (member : regidx_to_fin dst ∈ tracked S) (pcNext : RegisterView.pc next = target)
    (agree : ∀ other ∈ tracked S, RegisterView.value next other =
      if other = regidx_to_fin dst then image.base + RegisterView.pc state + 4#32
      else RegisterView.value state other)
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index pc
  rw [operation] at decoded
  obtain ⟨_, misaRead⟩ := context.platform.misaAt state
  obtain ⟨_, cfgRead⟩ := context.platform.mseccfgAt state
  have stepped := Step.jalrLink fetched decoded sourceRead misaRead (context.platform.privilegeAt state)
    cfgRead halfword destination member pcNext agree
  exact context.pureOne index pc stepped within withinLast (by rw [operation]; rfl)


end WordContext
end Riscfree.RV32
