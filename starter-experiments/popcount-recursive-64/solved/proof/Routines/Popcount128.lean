import Routines.Popcount128.Spec
import Routines.Popcount128.Code
import Riscfree.RV32.ConcreteContract

/-!
# `popcount128` does not meet its specification

The compiled routine recurses on itself once per set bit position (up to
128 times for a 128-bit value with its top bit set): each call's prologue
pushes a 32-byte frame before the routine even inspects whether to recurse
again. The reviewed stack budget is 64 bytes (`Spec.stackBudget`), enough
for only two such frames.

This module builds a concrete admissible call at the input `[2, 0, 0, 0]`
(`bits = 2`), whose recursion needs a third call: `popcount128` is called on
`bits = 2`, which calls itself on `bits = 1`, which calls itself on
`bits = 0`. The third call's very first instruction, `addi sp, sp, -0x20`,
already puts the stack pointer 96 bytes below the entry stack pointer: 32
bytes past the full reviewed budget. `Prefix.rejectVerifiedStack` turns that
stack-range violation into `IncorrectCall`: no stack requirement, reviewed
or not, admits a `VerifiedCall` certificate for this implementation.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

namespace Counterexample

/-! ## The concrete call -/

def inputBase : BitVec 32 := 0x3000

def stackTop : BitVec 32 := 0x5000

-- The input words `[2, 0, 0, 0]`: `bits = 2`.
def data : List (Nat × BitVec 32) :=
  [(0x3000, 2), (0x3004, 0), (0x3008, 0), (0x300c, 0)]

-- At entry: `ra` holds the return address, `sp` the stack top, `a0` the
-- input pointer, and every other register 0.
def entryState : Snapshot :=
  ⟨0x800004a8, fun index =>
    if index = 1 then Witness.returnTo
    else if index = 2 then stackTop
    else if index = 10 then inputBase
    else 0⟩

abbrev frame : Machine := Witness.machine instructions data [] 0x800004a8

abbrev start : Machine := sync 0 frame entryState

theorem noArguments : Witness.Valid ([] : List Witness.Assignment) := by
  intro entry member
  cases member

theorem system : System frame := witnessSystem instructions data 0x800004a8

theorem frameImage : CodeImage instructions 0x800004a8 frame :=
  Witness.image instructions data noArguments (by decide)

def args : Arguments := ⟨inputBase, fun address => if address = inputBase then 2 else 0⟩

-- The four input words, the first least significant: `0x...02 = 2`.
def bits : BitVec 128 := 2

theorem bitsOf : inputBits args.words args.pointer = bits := by decide

/-! ## Admissibility at the reviewed budget -/

theorem inputWords : InputWords start inputBase args.words := by
  intro address member
  have outside : address.toNat + 4 ≤ (0x800004a8 : BitVec 32).toNat ∨
      (0x800004a8 : BitVec 32).toNat + 4 * instructions.length ≤ address.toNat := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    left
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have first : data.find? (fun entry => entry.1 / 4 = address.toNat / 4) =
      some (address.toNat, args.words address) := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have aligned : address.toNat % 4 = 0 := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨regions, region, byte0, byte1, byte2, byte3, pma, matches', readable, aligned', read0,
      read1, read2, read3, value⟩ :=
    Witness.ramWord (base := 0x800004a8) instructions data noArguments address (args.words address)
      aligned (by have := address.isLt; omega) outside first
  exact ⟨regions, region, byte0, byte1, byte2, byte3,
    syncReadFrame entryState _ (by decide) (by decide) (by decide) pma, matches', readable, aligned',
    by rw [syncMem]; exact read0, by rw [syncMem]; exact read1, by rw [syncMem]; exact read2,
    by rw [syncMem]; exact read3, value⟩

theorem bound : Spec.bind start args bits := by
  refine ⟨?_, inputWords, by decide, by decide, bitsOf⟩
  exact (readReg_succ (reg := Register.x10)).mp (syncRead entryState (index := 10) (by decide))

theorem programLoaded : ∀ image ∈ program.images entryState.pc, image.loaded frame := by
  intro image member
  simp only [Program.images, program, List.map_nil, List.mem_singleton] at member
  subst member
  exact frameImage

-- Every byte of the program's text (there is one image, the routine itself)
-- lies in `[0x800004a8, 0x80000548)`.
theorem programText (address : Nat) (text : program.text entryState.pc address) :
    0x800004a8 ≤ address ∧ address < 0x80000548 := by
  obtain ⟨image, member, inside⟩ := text
  simp only [Program.images, program, List.map_nil, List.mem_singleton] at member
  subst member
  change 0x800004a8 ≤ address ∧ address < 0x800004a8 + 4 * 40 at inside
  omega

theorem callEntry :
    CallEntry program entryState.pc (entryState.value 1) (entryState.value 2) Spec.stackBudget start :=
  system.callEntry entryState program Spec.stackBudget programLoaded
    (by simp [Program.Disjoint, Program.images, program])
    (fun text => by
      have := programText _ text
      change 0x800004a8 ≤ 0x2000 ∧ 0x2000 < 0x80000548 at this
      omega)
    (by decide) (by decide)
    (by
      intro address text inside
      have := programText address text
      change 0 < 1 ∧ 0x5000 - 64 ≤ address ∧ address + 1 ≤ 0x5000 at inside
      omega)
    (by decide) (by decide)

theorem admissible :
    Admissible Spec linkedImage Spec.stackBudget args bits Witness.returnTo stackTop start := by
  -- The input words are read grants; no region is an owned allocation.
  have unowned : ∀ region ∈ Spec.regions args, region.owned = false := by
    simp [Spec, callerRegions]
  have allocations := MachineEntry.allocations_of_unowned (image := linkedImage)
    (machine := start) unowned
  refine ⟨trivial, bound, ⟨callEntry, ⟨Witness.misaValue, system.misaAt entryState, by decide⟩,
    ?_, ?_, ?_, allocations.1, allocations.2⟩⟩
  · intro data member
    simp only [linkedImage, Option.mem_def] at member
    cases member
  · intro reserved member
    have top : stackTop.toNat = 0x5000 := rfl
    simp only [ExecutableImage.allLoadRanges, linkedImage, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [ByteRange.disjoint, top, Spec, stackBudget] <;> omega
  · intro region member
    simp only [Spec, callerRegions, args, List.mem_map] at member
    obtain ⟨address, memberAddr, rfl⟩ := member
    change address ∈ inputAddresses inputBase at memberAddr
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at memberAddr
    have below : address.toNat ≤ 0x300c := by
      rcases memberAddr with rfl | rfl | rfl | rfl <;> decide
    have top : stackTop.toNat = 0x5000 := rfl
    refine ⟨?_, ?_, fun impossible => Bool.noConfusion impossible⟩
    · change address.toNat + 4 ≤ 2 ^ 32
      omega
    · simp only [ByteRange.disjoint, top, Spec, stackBudget]
      omega

/-! ## Exceeding the reviewed stack budget -/

-- With `words = [2, 0, 0, 0]`, `bits = 2`: the routine recurses on `bits = 2`,
-- then on `bits = 1`, then enters a third call with `bits = 0`. Each call's
-- prologue (28 instructions, ending in the recursive `jalr`, for the first
-- two calls) descends the stack by 32 bytes before it inspects whether to
-- recurse again, so the third call's very first instruction already puts
-- `sp` 96 bytes below the entry stack pointer: 32 bytes past the reviewed
-- 64-byte budget.
-- A snapshot whose `sp` (register 2) is `0x4fa0` is outside the full
-- reviewed 64-byte budget below `stackTop` (`0x5000`), whichever routine
-- state it otherwise describes.
theorem notWithinBudget {anyFrame : Machine} {state : Snapshot} (sp2 : state.value 2 = 0x4fa0#32) :
    ¬ (StackRange.below stackTop Spec.stackBudget).spWithin (sync (0 : BitVec 32) anyFrame state) := by
  rintro ⟨sp, read, low, high⟩
  have spGet : (sync (0 : BitVec 32) anyFrame state).regs.get? Register.x2 = some (state.value 2) :=
    readReg_succ.mp (syncRead state (index := 2) (by decide))
  rw [sp2] at spGet
  rw [read] at spGet
  injection spGet with eq
  subst eq
  revert low
  simp only [StackRange.below]
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem thirdCallOverrunsBudget : ∃ endpoint,
    Prefix Witness.returnTo 57
      (sync (0 : BitVec 32) (Witness.machine instructions data [] 0x800004a8) entryState) endpoint ∧
    ¬ (StackRange.below stackTop Spec.stackBudget).spWithin endpoint := by
  refine ⟨?endpoint, ?run, ?outside⟩
  case run =>
    concrete_run 57 from 0x800004a8 using instructions, linkedWordsDecode
  case outside =>
    exact notWithinBudget (by decide)

end Counterexample

open Counterexample in
/-- The input `[2, 0, 0, 0]` refutes every certificate: the recursion it
forces makes the third nested call's stack pointer leave the reviewed
64-byte budget before that call even inspects its argument. -/
theorem popcount128Incorrect : IncorrectCall Spec linkedImage := by
  obtain ⟨endpoint, execution, outside⟩ := thirdCallOverrunsBudget
  exact Prefix.rejectVerifiedStack execution admissible outside

end Routines.Popcount128
