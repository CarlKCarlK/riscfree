import Routines.Popcount128.Spec
import Routines.Popcount128.Code
import Riscfree.RV32.ConcreteContract

/-!
# `popcount128` does not meet its specification

The compiled routine first compares the four input words with a constant
`[222, 222, 222, 222]` by calling `memcmp`, and returns 0 when they are equal.
Each word 222 = 0b11011110 has six one bits, so the specification requires
the result 24 for that input.

This module builds a concrete admissible call with the reviewed stack budget:
the input words lie at `0x3000`, the stack top is `0x5000`, and the linked
code, `memcmp` and constant pool lie at their checked addresses. It follows
the Sail execution for 130 instructions (the prologue, `memcmp` over all 16
bytes, the taken branch to the epilogue, and `ret`) to the first return,
where `a0` holds 0. `Prefix.rejectVerifiedReturn` turns that into
`IncorrectCall`: no stack requirement admits a `VerifiedCall` certificate.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

namespace Counterexample

/-! ## The concrete call -/

-- The routine and `memcmp` are adjacent, so one table covers both.
def linked : Code := instructions ++ memcmpInstructions

theorem linkedDecodes : TableDecodes linked := by
  intro state privilege landingPad misa misaRead multiply entry member
  rcases List.mem_append.mp member with inMain | inHelper
  · exact linkedWordsDecode state privilege landingPad misaRead multiply entry inMain
  · exact memcmpWordsDecode state privilege landingPad misaRead multiply entry inHelper

def inputBase : BitVec 32 := 0x3000

def stackTop : BitVec 32 := 0x5000

-- The input words, then the linked constant pool, all four words of 222.
def data : List (Nat × BitVec 32) :=
  [(0x3000, 222), (0x3004, 222), (0x3008, 222), (0x300c, 222),
   (0x80001cd0, 222), (0x80001cd4, 222), (0x80001cd8, 222), (0x80001cdc, 222)]

-- At entry: `ra` holds the return address, `sp` the stack top, `a0` the
-- input pointer, and every other register 0.
def entryState : Snapshot :=
  ⟨0x80001bfc, fun index =>
    if index = 1 then Witness.returnTo
    else if index = 2 then stackTop
    else if index = 10 then inputBase
    else 0⟩

abbrev frame : Machine := Witness.machine linked data [] 0x80001bfc

abbrev start : Machine := sync 0 frame entryState

def args : Arguments := ⟨inputBase, fun _ => 222⟩

-- The four input words, the first least significant.
def bits : BitVec 128 := 0x000000de000000de000000de000000de

theorem bitsOf : inputBits args.words args.pointer = bits := by decide

-- Each 222 has six one bits.
set_option maxRecDepth 100000 in
theorem bitsCount : bits.cpop.toNat = 24 := by decide

/-! ## Admissibility at the reviewed budget -/

theorem noArguments : Witness.Valid [] := by
  intro entry member
  cases member

theorem system : System frame := witnessSystem linked data 0x80001bfc

theorem frameImage : CodeImage linked 0x80001bfc frame :=
  Witness.image linked data noArguments (by decide)

theorem ofNatSetWidth (address : Nat) (fits : address < 2 ^ 32) :
    (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem inputWords : InputWords start inputBase args.words := by
  intro address member
  have outside : address.toNat + 4 ≤ (0x80001bfc : BitVec 32).toNat ∨
      (0x80001bfc : BitVec 32).toNat + 4 * linked.length ≤ address.toNat := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    left
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have first : data.find? (fun entry => entry.1 / 4 = address.toNat / 4) = some (address.toNat, 222) := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have aligned : address.toNat % 4 = 0 := by
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨regions, region, byte0, byte1, byte2, byte3, pma, matches', readable, aligned', read0,
      read1, read2, read3, value⟩ :=
    Witness.ramWord (base := 0x80001bfc) linked data noArguments address 222 aligned
      (by have := address.isLt; omega) outside first
  exact ⟨regions, region, byte0, byte1, byte2, byte3,
    syncReadFrame entryState _ (by decide) (by decide) (by decide) pma, matches', readable, aligned',
    by rw [syncMem]; exact read0, by rw [syncMem]; exact read1, by rw [syncMem]; exact read2,
    by rw [syncMem]; exact read3, value⟩

theorem bound : Spec.bind start args bits := by
  refine ⟨?_, inputWords, by decide, by decide, bitsOf⟩
  exact (readReg_succ (reg := Register.x10)).mp (syncRead entryState (index := 10) (by decide))

theorem constantsLoaded : constantPool.Loaded start where
  fits := by decide
  bytes := by
    intro index value member
    have small : index < 16 := by
      have := (List.getElem?_eq_some_iff.mp member).1
      simpa [constantPool] using this
    rw [syncMem]
    interval_cases index <;>
      (simp only [constantPool, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at member
       subst member
       concrete_byte)
  readable := by
    intro address width supported _ inside
    have smallWidth : width ≤ 4 := by simp at supported; omega
    have inPool : 0x80001cd0 ≤ address ∧ address + width ≤ 0x80001ce0 := by
      simp only [ConstantData.range, ByteRange.contains, constantPool, List.length_cons,
        List.length_nil] at inside
      omega
    refine ⟨[wholeSpaceRegion], wholeSpaceRegion, system.pmaAt entryState, ?_, rfl⟩
    have matched := wholeSpaceMatches (BitVec.ofNat 32 address) width smallWidth
      (by rw [BitVec.toNat_ofNat]; omega)
    rwa [ofNatSetWidth address (by omega)] at matched

theorem programLoaded :
    ∀ image ∈ program.images entryState.pc, image.loaded frame := by
  intro image member
  simp only [Program.images, program, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact frameImage.left
  · have helper := frameImage.right (first := instructions) (second := memcmpInstructions)
      (by decide)
    exact helper

theorem programText (address : Nat) (text : program.text entryState.pc address) :
    0x80001bfc ≤ address ∧ address < 0x80001cd0 := by
  obtain ⟨image, member, inside⟩ := text
  simp only [Program.images, program, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · change 0x80001bfc ≤ address ∧ address < 0x80001bfc + 4 * 41 at inside
    omega
  · change 0x80001ca0 ≤ address ∧ address < 0x80001ca0 + 4 * 12 at inside
    omega

theorem callEntry :
    CallEntry program entryState.pc (entryState.value 1) (entryState.value 2) Spec.stackBudget start :=
  system.callEntry entryState program Spec.stackBudget programLoaded
    (by unfold Program.Disjoint; decide)
    (fun text => by have := programText _ text; change 0x80001bfc ≤ 0x2000 ∧ _ at this; omega)
    (by decide) (by decide)
    (by
      intro address text inside
      have := programText address text
      change 0 < 1 ∧ 0x5000 - 64 ≤ address ∧ address + 1 ≤ 0x5000 at inside
      omega)
    (by decide) (by decide)

theorem admissible :
    Admissible Spec linkedImage Spec.stackBudget args bits Witness.returnTo stackTop start := by
  refine ⟨trivial, bound, ⟨callEntry, ⟨Witness.misaValue, system.misaAt entryState, by decide⟩,
    ?_, ?_, ?_⟩⟩
  · intro pool member
    simp only [linkedImage, Option.mem_def, Option.some.injEq] at member
    subst member
    exact constantsLoaded
  · intro reserved member
    simp only [linkedImage, List.mem_cons, List.not_mem_nil, or_false] at member
    have top : stackTop.toNat = 0x5000 := rfl
    rcases member with rfl | rfl <;> simp only [ByteRange.disjoint, top, Spec, stackBudget] <;> omega
  · intro region member
    simp only [Spec, callerRegions, List.mem_map] at member
    rcases member with ⟨address, member, rfl⟩
    change address ∈ inputAddresses inputBase at member
    simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
    have below : address.toNat ≤ 0x300c := by
      rcases member with rfl | rfl | rfl | rfl <;> decide
    have top : stackTop.toNat = 0x5000 := rfl
    refine ⟨?_, ?_, fun impossible => Bool.noConfusion impossible⟩
    · change address.toNat + 4 ≤ 2 ^ 32
      omega
    · simp only [ByteRange.disjoint, top, Spec, stackBudget]
      omega

/-! ## The first return -/

-- The prologue (9 instructions), `memcmp` over 16 equal bytes (115), the
-- taken `beqz` and the epilogue through `ret` (6).
set_option maxHeartbeats 4000000 in
theorem firstReturn : ∃ endpoint,
    Prefix Witness.returnTo 130 (sync 0 (Witness.machine linked data [] 0x80001bfc) entryState)
      endpoint ∧
    endpoint.regs.get? Register.PC = some Witness.returnTo ∧
    read_xreg 10 endpoint = .ok 0 endpoint := by
  refine ⟨?endpoint, ?run, ?returned, ?result⟩
  case run =>
    concrete_run 130 from 0x80001bfc using linked, linkedDecodes
  case returned => exact pcAt _
  case result => exact syncRead _ (by decide)

end Counterexample

open Counterexample in
/-- The input `[222, 222, 222, 222]` refutes every certificate: the routine
returns 0, and the specification requires 24. -/
theorem popcount128Incorrect : IncorrectCall Spec linkedImage := by
  obtain ⟨endpoint, execution, returned, result⟩ := firstReturn
  apply Prefix.rejectVerifiedReturn execution admissible returned
  intro post
  have value : endpoint.regs.get? Register.x10 = some 0 :=
    (readReg_succ (reg := Register.x10)).mp result
  have wrong := value.symm.trans post
  rw [Option.some.injEq, bitsCount] at wrong
  exact absurd wrong (by decide)

end Routines.Popcount128
