import Riscfree.RV32.ConcreteWitness
import Routines.Popcount128.Spec

/-! A popcount caller for concrete counterexamples using the approved specification. -/

namespace Routines.Popcount128.ConcreteWitness

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Concrete

def inputPointer : BitVec 32 := 0x3000

def initial (image : ExecutableImage) (words : BitVec 32 → BitVec 32)
    (extraMemory : List MemoryBlock := []) : Initial where
  image := image
  registers := [(10, inputPointer)]
  memory := (inputAddresses inputPointer).map
    (fun address => MemoryBlock.word address.toNat (words address)) ++ extraMemory

theorem admissible (image : ExecutableImage) (words : BitVec 32 → BitVec 32)
    (extraMemory : List MemoryBlock := [])
    (layout : (initial image words extraMemory).Layout Spec.stackBudget
      (Spec.regions ⟨inputPointer, words⟩ (inputBits words inputPointer))) :
    Admissible Spec image Spec.stackBudget ⟨inputPointer, words⟩ (inputBits words inputPointer)
      (initial image words extraMemory).resume (initial image words extraMemory).stackTop
      (initial image words extraMemory).machine := by
  let witness := initial image words extraMemory
  refine witness.admissible Spec _ _ layout trivial ⟨?_, ?_, ?_, ?_, rfl⟩
  · exact (readReg_succ (reg := Register.x10)).mp
      (syncRead witness.snapshot (index := 10) (by decide))
  · intro address member
    apply witness.readableWord layout.valid
    · simp [inputAddresses, inputPointer] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    · simp only [witness, initial, Initial.blocks, List.mem_append]
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨address, member, rfl⟩))
  · change inputPointer ≠ 0
    decide
  · change inputPointer.toNat + 16 < 2 ^ 32
    decide

end Routines.Popcount128.ConcreteWitness
