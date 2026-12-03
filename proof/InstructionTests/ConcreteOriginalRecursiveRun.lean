import InstructionTests.ConcreteOriginalRecursiveCode
import InstructionTests.ConcretePopcountWitness

namespace Riscfree.RV32.Concrete.OriginalRecursive

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

def data : List (Nat × BitVec 32) := [(0x3000, 2), (0x3004, 0), (0x3008, 0), (0x300c, 0)]

def words (address : BitVec 32) : BitVec 32 :=
  if address = PopcountWitness.inputPointer then 2 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem execution : ∃ final, Prefix 0x2000 57
    (sync 0 (Witness.machine code data [] image.entry) (PopcountWitness.snapshot image.entry)) final ∧
    final.regs.get? Register.x2 = some 0x4fa0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 57 from 0x80001bfc using code, decodes
  · apply (readReg_succ (reg := Register.x2)).mp
    exact syncRead (S := Snapshot) _ (index := 2) (by decide)

theorem admissible :
    Admissible Spec image Spec.stackBudget ⟨PopcountWitness.inputPointer, words⟩ 2 0x2000 0x5000
      (sync 0 (Witness.machine code data [] image.entry) (PopcountWitness.snapshot image.entry)) := by
  apply PopcountWitness.admissible image code data image.entry words 64 (by decide) (by decide)
  · intro text member
    simp only [image, Program.images, List.map_nil, List.mem_singleton] at member
    subst text
    exact Witness.image _ _ (by intro entry member; cases member) (by decide)
  · simp [image, Program.Disjoint, Program.images]
  · intro text member
    simp only [image, Program.images, List.map_nil, List.mem_singleton] at member
    subst text
    decide
  · intro reserved member
    simp only [image, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · simp [image]
  · intro address member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

theorem incorrect (stackBytes : Nat) (small : stackBytes ≤ Spec.stackBudget) :
    ¬ CorrectCall Spec image stackBytes := by
  obtain ⟨endpoint, trace, observed⟩ := execution
  apply trace.rejectStack (admissible.shrink small)
  rintro ⟨sp, read, low, _⟩
  have same := Option.some.inj (read.symm.trans observed)
  subst sp
  change 0x5000 - stackBytes ≤ (0x4fa0 : Nat) at low
  change stackBytes ≤ 64 at small
  omega

theorem noCertificate (stackBytes : Nat) : ¬ VerifiedCall Spec image stackBytes :=
  fun certificate => incorrect stackBytes certificate.budget certificate.correct

end Riscfree.RV32.Concrete.OriginalRecursive
