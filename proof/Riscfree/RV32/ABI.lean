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

/-- A nonempty Rust stack frame starts above address zero. Empty frames
claim no bytes and can have any aligned stack pointer. -/
abbrev StackFits (bytes top : Nat) : Prop := bytes = 0 ∨ bytes < top

theorem StackFits.le {bytes top : Nat} (fits : StackFits bytes top) : bytes ≤ top := by
  rcases fits with zero | strict <;> omega

theorem StackFits.shrink {small large top : Nat} (fits : StackFits large top)
    (le : small ≤ large) : StackFits small top := by
  unfold StackFits at *
  omega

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
  frameFits : StackFits stackBytes stackPointer.toNat
  stackAccessible : StackAccessible (StackRange.below stackPointer stackBytes) machine
  textOutsideStack : ∀ address, program.text base address →
    ¬ (StackRange.below stackPointer stackBytes).contains address 1

theorem CallEntry.stackFits {program : Program} {base resume sp : BitVec 32}
    {stackBytes : Nat} {machine : Machine}
    (entry : CallEntry program base resume sp stackBytes machine) : stackBytes ≤ sp.toNat :=
  entry.frameFits.le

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

/-- `RegisterFrame` preserves every CSR read by `MachineState`. -/
theorem MachineState.ofRegisterFrame {first last : Machine}
    (state : MachineState first) (frame : RegisterFrame first last) :
    MachineState last := by
  apply state.transfer
  intro key notX notPC notNext
  apply frame key
  intro clobbered
  change key ∈ ([.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
    .x17, .x28, .x29, .x30, .x31] : List Register) at clobbered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at clobbered
  rcases clobbered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact notPC rfl
  · exact notNext rfl
  · exact notX 1 rfl
  · exact notX 5 rfl
  · exact notX 6 rfl
  · exact notX 7 rfl
  · exact notX 10 rfl
  · exact notX 11 rfl
  · exact notX 12 rfl
  · exact notX 13 rfl
  · exact notX 14 rfl
  · exact notX 15 rfl
  · exact notX 16 rfl
  · exact notX 17 rfl
  · exact notX 28 rfl
  · exact notX 29 rfl
  · exact notX 30 rfl
  · exact notX 31 rfl

/-- A `CodeImage` survives any call whose `RegisterFrame` preserves
`pma_regions` and whose `MemoryFrame` writes outside the image's bytes. -/
theorem CodeImage.afterCall {instructions : Code} {base : BitVec 32} {policy : AccessPolicy}
    {first last : Machine}
    (image : CodeImage instructions base first)
    (regs : RegisterFrame first last)
    (mem : MemoryFrame policy first last)
    (immutable : ∀ address width, policy.write address width →
      ∀ byte, base.toNat ≤ byte → byte < base.toNat + 4 * instructions.length →
        byte < address ∨ address + width ≤ byte) :
    CodeImage instructions base last := by
  have sameMem : CodeImage instructions base { first with mem := last.mem } :=
    image.withMemory last.mem fun byte low high =>
      mem byte fun address width allowed le lt => by
        have := immutable address width allowed byte low high
        omega
  exact sameMem.transfer (regs Register.pma_regions (by decide)) rfl

/-- A child stack `[sp - callerBytes - calleeBytes, sp - callerBytes)` is a
valid `childAt` subrange of `[sp - (callerBytes + calleeBytes), sp)`. -/
theorem StackRange.childAtBelow {sp : BitVec 32} {callerBytes calleeBytes : Nat}
    (fits : callerBytes + calleeBytes ≤ sp.toNat)
    (spAligned : sp.toNat % 16 = 0)
    (callerAligned : callerBytes % 16 = 0) :
    (StackRange.below (sp - BitVec.ofNat 32 callerBytes) calleeBytes).childAt
      (StackRange.below sp (callerBytes + calleeBytes))
      (sp - BitVec.ofNat 32 callerBytes) := by
  have small : callerBytes < 2 ^ 32 := by have := sp.isLt; omega
  have subNat : (sp - BitVec.ofNat 32 callerBytes).toNat = sp.toNat - callerBytes := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · simp only [StackRange.below, subNat]; omega
  · simp only [StackRange.below, subNat]; omega
  · rw [subNat]; omega

end Riscfree.RV32
