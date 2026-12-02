import Riscfree.RV32.LinkedTrace

/-!
# The RV32 integer calling convention

This layer adds what the RISC-V ILP32 calling convention says about a call,
for any source language: the callee is entered at its first instruction with
the return address in `ra`, the stack pointer 16-byte aligned with stack
available below it, and returns to `ra` with the registers the convention
calls callee-saved restored. It does not say what memory a routine may read or
write; each routine's statement chooses an `AccessPolicy`.

Code is a `Program`: the routine's own table and helper images at byte offsets
from the routine's first instruction. Placement is a parameter, so a statement
about a program holds wherever the program is loaded, with each helper at its
offset. The linked-byte checks compare each image with its symbol and each
offset with the symbols' distance.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- Registers permitted to change in a call under the RISC-V integer ABI. -/
def CallClobbered : List Register :=
  [.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x28, .x29, .x30, .x31]

/-- Every modeled register outside `CallClobbered` keeps its value, including
the stack pointer and every CSR. -/
def RegisterFrame (start final : Machine) : Prop :=
  ∀ register ∉ CallClobbered, final.regs.get? register = start.regs.get? register

theorem RegisterFrame.trans {first middle final : Machine}
    (left : RegisterFrame first middle) (right : RegisterFrame middle final) :
    RegisterFrame first final :=
  fun register saved => (right register saved).trans (left register saved)

theorem RegisterFrame.stack {first last : Machine} (frame : RegisterFrame first last) :
    last.regs.get? Register.x2 = first.regs.get? Register.x2 :=
  frame Register.x2 (by decide)

/-- A call returns to `resume`, retiring at least one instruction and never
`resume` itself before returning, with the convention's register frame. -/
structure CallResult (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (resume : BitVec 32) (count : Nat) (entry final : Machine) : Prop where
  positive : 0 < count
  trace : LinkedTrace images range policy resume count entry final
  returnPC : final.regs.get? Register.PC = some resume
  returnNextPC : final.regs.get? Register.nextPC = some resume
  registers : RegisterFrame entry final

theorem CallResult.memory {images range policy resume count entry final}
    (call : CallResult images range policy resume count entry final) : MemoryFrame policy entry final :=
  call.trace.frame

/-- Insert a separately proved callee between caller segments. Every segment
has its original Sail states; no control transfer is modeled as an atomic step. -/
theorem composeCall {images childImages : List LinkedImage} {range child : StackRange}
    {policy childPolicy : AccessPolicy} {stop resume : BitVec 32}
    {first second third fourth : Machine} {before steps after : Nat}
    (callerBefore : LinkedTrace images range policy stop before first second)
    (callee : CallResult childImages child childPolicy resume steps second third)
    (suffix : LinkedTrace images range policy stop after third fourth)
    (mapped : ∀ image ∈ childImages, image ∈ images)
    (nested : child.subrange range) (allowed : childPolicy.refines policy)
    (separate : ∀ image ∈ childImages, ∀ index, image.address index ≠ stop) :
    LinkedTrace images range policy stop (before + steps + after) first fourth :=
  (callerBefore.append (callee.trace.weaken mapped nested allowed separate)).append suffix

/-! ## Call entry and child frames -/

/-- A child may allocate below the current caller SP. The bytes at and above
that SP are still the caller's, except for explicitly delegated objects. -/
def StackRange.childAt (child parent : StackRange) (sp : BitVec 32) : Prop :=
  child.subrange parent ∧ child.high = sp.toNat ∧ sp.toNat % 16 = 0

theorem StackRange.childDisjointLive {child parent : StackRange} {sp : BitVec 32}
    (nested : child.childAt parent sp) {address width : Nat} (inside : child.contains address width) :
    address + width ≤ sp.toNat := by
  rw [← nested.2.1]
  exact inside.2.2

/-- Entry to a call under the RV32 integer ABI with the program loaded at
`base`: machine mode, the return address `resume` in `ra` and outside the
program, and `stackBytes` bytes of accessible stack below a 16-byte-aligned
stack pointer, disjoint from the program's text. -/
structure CallEntry (program : Program) (base resume stackPointer : BitVec 32) (stackBytes : Nat)
    (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  mode : MachineMode machine resume
  registers : IntegerRegistersPresent machine
  loaded : ∀ image ∈ program.images base, image.loaded machine
  disjoint : program.Disjoint base
  resumeOutside : ¬ program.text base resume.toNat
  sp : machine.regs.get? Register.x2 = some stackPointer
  stackAligned : stackPointer.toNat % 16 = 0
  stackFits : stackBytes ≤ stackPointer.toNat
  stackAccessible : StackAccessible (StackRange.below stackPointer stackBytes) machine
  textOutsideStack : ∀ address, program.text base address →
    ¬ (StackRange.below stackPointer stackBytes).contains address 1

/-- No listed instruction of any image is at the return address, so a trace
that stops there returns at its first arrival. -/
theorem CallEntry.beforeResume {program : Program} {base resume stackPointer : BitVec 32}
    {stackBytes : Nat} {machine : Machine}
    (entry : CallEntry program base resume stackPointer stackBytes machine)
    {image : LinkedImage} (member : image ∈ program.images base) (index : Fin image.code.length) :
    image.address index ≠ resume := by
  intro same
  apply entry.resumeOutside
  refine ⟨image, member, ?_⟩
  have fits : image.base.toNat + 4 * image.code.length ≤ 2 ^ 32 := (entry.loaded image member).fits
  have bound := index.isLt
  have small : index.val * 4 < 2 ^ 32 := by omega
  rw [← same]
  unfold LinkedImage.contains LinkedImage.address
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Riscfree.RV32
