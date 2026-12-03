import Routines.Popcount128.ConcreteWitness
import Riscfree.RV32.AccessTests

namespace Riscfree.RV32.Concrete.CounterexampleAccess

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

-- Address zero is physically readable and writable in the witness, but it
-- lies outside the reviewed stack, caller input, and constant data.
private def image (code : Code) : ExecutableImage :=
  ⟨0x6000, { main := code }, none, []⟩

private def initial (code : Code) : Initial :=
  ConcreteWitness.initial (image code) (fun _ => 0) [MemoryBlock.word 0 0]

private abbrev Layout (code : Code) :=
  (initial code).Layout Spec.stackBudget (Spec.regions ⟨ConcreteWitness.inputPointer, fun _ => 0⟩)

private theorem admissible (code : Code) (layout : Layout code) :
    Admissible Spec (image code) Spec.stackBudget ⟨ConcreteWitness.inputPointer, fun _ => 0⟩
      0 0x2000 0x5000 (initial code).machine :=
  ConcreteWitness.admissible (image code) (fun _ => 0) [MemoryBlock.word 0 0] layout

private theorem fetchFirst (code : Code) (layout : Layout code) (nonempty : 0 < code.length)
    (uncompressed : isRVC (code[0].1.extractLsb' 0 16) = false) :
    fetch () (initial code).machine = .ok (.F_Base code[0].1) (initial code).machine := by
  have loaded : CodeImage code 0x6000 (initial code).machine :=
    ((initial code).machineEntry layout).call.loaded _ (Program.mainMember (image code).program 0x6000)
  have word := loaded.words 0 nonempty
  exact (initial code).system.fetchWord (initial code).snapshot code[0].1
    (by change (0x6000 : Nat) % 4 = 0; decide)
    (by change (0x6000 : Nat) + 2 ≤ 2 ^ 32; decide)
    (by change (0x6002 : Nat) + 2 ≤ 2 ^ 32; decide)
    (by simpa [Initial.machine, syncMem] using word) uncompressed

private theorem beforeReturn (code : Code) :
    (initial code).machine.regs.get? Register.PC ≠ some 0x2000 := by
  simp only [Initial.machine, pcAt]
  change some (0x6000 : BitVec 32) ≠ some 0x2000
  decide

example : IncorrectCall Spec (image AccessTests.storeGlobal) := by
  have decodes : TableDecodes AccessTests.storeGlobal := by
    intro state privilege landingPad misa misaRead multiply
    decode_table AccessTests.storeGlobal [privilege, landingPad, misaRead, multiply]
  have layout : Layout AccessTests.storeGlobal := by concrete_layout
  apply (Prefix.done _).rejectVerifiedStore (admissible _ layout)
    (beforeReturn _) (fetchFirst _ layout (by decide) (by decide))
    ((initial _).system.decodeEntry (initial _).snapshot decodes (0x0055a023, .STORE (0, reg 5, reg 11, 4))
      (List.mem_cons_self))
    (syncRead (initial _).snapshot (index := 11) (by decide))
  rintro ⟨_, stack | ⟨region, member, writable, _⟩⟩
  · exact (by unfold StackRange.contains; decide : ¬ (StackRange.below 0x5000 64).contains 0 4) stack
  · simp only [Spec, callerRegions, List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    cases writable

example : IncorrectCall Spec (image AccessTests.loadGlobal) := by
  have decodes : TableDecodes AccessTests.loadGlobal := by
    intro state privilege landingPad misa misaRead multiply
    decode_table AccessTests.loadGlobal [privilege, landingPad, misaRead, multiply]
  have layout : Layout AccessTests.loadGlobal := by concrete_layout
  apply (Prefix.done _).rejectVerifiedLoad (admissible _ layout)
    (beforeReturn _) (fetchFirst _ layout (by decide) (by decide))
    ((initial _).system.decodeEntry (initial _).snapshot decodes (0x0005a283, .LOAD (0, reg 11, reg 5, false, 4))
      (List.mem_cons_self))
    (syncRead (initial _).snapshot (index := 11) (by decide))
  rintro ⟨_, caller | ⟨pool, member, _⟩⟩
  · rcases caller 0 (by decide) (by decide) with stack | ⟨region, member, _, inside⟩
    · exact (by unfold StackRange.contains; decide : ¬ (StackRange.below 0x5000 64).contains 0 1) stack
    · simp only [Spec, callerRegions, List.mem_map] at member
      obtain ⟨address, member, rfl⟩ := member
      simp only [inputAddresses, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        exact (by unfold ByteRange.contains; decide : ¬ _) inside
  · simp [image] at member

end Riscfree.RV32.Concrete.CounterexampleAccess
