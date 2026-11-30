import Routines.AddWrapping.Spec
import Riscfree.RV32.Entry
import Riscfree.RV32.Platform

/-!
# `add_wrapping_u32` meets its specification

The proof follows a register snapshot of the PC and `a0`, the one register
the routine writes. Each linked instruction gets one step lemma; the final
theorem composes them from the entry state that `Spec` describes.
-/

namespace Routines.AddWrapping

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-! ## Register snapshot -/

-- The relative PC and `a0`. Byte memory and every other register stay in the
-- Sail frame.
structure Snapshot where
  pc : BitVec 32 := 0
  a0 : BitVec 32

instance : RegisterView Snapshot where
  tracked := [10]
  pc state := state.pc
  value state index :=
    match index.val with
    | 10 => state.a0
    | _ => 0
  distinct := by decide
  nonzero := by decide

@[simp] theorem viewPc (state : Snapshot) : RegisterView.pc state = state.pc := rfl

/-! ## One lemma per linked instruction -/

section Steps

variable {base returnAddress : BitVec 32} {frame : Machine}
-- The routine accesses no data memory, so the RAM list is empty.
variable (platform : Platform Snapshot instructions base frame [] returnAddress fun _ => 0)
include platform

theorem fetchAndDecode (state : Snapshot) (index : Fin instructions.length)
    (pc : state.pc = BitVec.ofNat 32 (index.val * 4)) :
    fetch () (sync base frame state) =
        .ok (.F_Base instructions[index.val].1) (sync base frame state) ∧
      ext_decode instructions[index.val].1 (sync base frame state) =
        .ok instructions[index.val].2 (sync base frame state) :=
  platform.fetchAndDecode
    (fun state => linkedWordsDecode _ (platform.privilegeAt state) (platform.landingPadAt state))
    (by decide) state index pc

-- `add a0, a1, a0`. `a1` is not tracked, so its value comes from the frame.
theorem addArguments (state : Snapshot) (atPC : state.pc = 0#32) {right : BitVec 32}
    (rightRead : Sail.readReg Register.x11 frame = .ok right frame) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 4, a0 := right + state.a0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨0, by decide⟩ atPC
  exact Step.add fetched decoded
    (syncReadFrame state Register.x11 (by decide) (by decide) (by decide) rightRead)
    (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `ret`.
theorem returnToCaller (state : Snapshot) (atPC : state.pc = 4#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := returnAddress - base }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨1, by decide⟩ atPC
  exact platform.ret fetched decoded (by decide) (by advance [viewPc])

end Steps

/-! ## The approved statement -/

theorem addWrappingU32SailCorrect : Spec := by
  intro base returnAddress left right machine
    ⟨pc, nextPC, leftStored, rightStored, mode, image⟩
  have platform : Platform Snapshot instructions base machine [] returnAddress fun _ => 0 :=
    Platform.ofCodeImage mode image (by simp)
  let initial : Snapshot := { a0 := left }
  have entry : sync base machine initial = machine :=
    syncSelf base machine initial
      (by
        intro index member
        simp only [RegisterView.tracked, List.mem_singleton] at member
        subst member
        -- `read_xreg 10` unfolds to Sail's read of `x10`.
        exact (readReg_succ.mpr leftStored : Sail.readReg Register.x10 machine = .ok left machine))
      (by simpa [initial] using pc) (by simpa [initial] using nextPC)
  let last : Snapshot := { pc := returnAddress - base, a0 := right + left }
  have first : step (sync base machine initial) =
      some (sync base machine ({ pc := 4, a0 := right + left } : Snapshot)) :=
    addArguments platform initial rfl (readReg_succ.mpr rightStored)
  have second := returnToCaller platform { initial with pc := 4, a0 := right + left } rfl
  refine ⟨sync base machine last, ?_, ?_, ?_, syncMem _, ?_⟩
  · refine (congrArg (run 2) entry.symm).trans ?_
    simp only [run, first, second, Option.bind_some]
    rfl
  · have pcRead := syncReadPC (base := base) (frame := machine) last
    have target : base + RegisterView.pc last = returnAddress := by
      change base + (returnAddress - base) = returnAddress
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rw [target] at pcRead
    exact readReg_succ.mp pcRead
  · have read : Sail.readReg Register.x10 (sync base machine last) =
        .ok last.a0 (sync base machine last) := syncRead last (index := 10) (by decide)
    rw [readReg_succ.mp read]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [last, BitVec.toNat_add, Nat.add_comm]
  · intro register outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨pc, next, x10⟩ := outside
    refine syncFrame last register pc next ?_
    intro index member
    change index ∈ ([10] : List (Fin 32)) at member
    simp only [List.mem_singleton] at member
    subst member
    exact Ne.symm x10

end Routines.AddWrapping
