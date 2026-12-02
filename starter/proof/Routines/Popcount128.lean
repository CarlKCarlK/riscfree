import Routines.Popcount128.Nonvacuity
import Riscfree.RV32.Entry
import Riscfree.RV32.Platform

/-!
# `popcount128` meets its specification

The compiled loop counts each word with masks, a subtraction, additions, and
a multiply by `0x01010101` (a "SWAR" count). The per-word identity is proved
by splitting the word into nibbles: every step either acts on each nibble
separately or moves whole nibbles without a carry, and the 16 nibble values
are checked exhaustively. The proof of the linked code follows a register
snapshot through the 10 setup instructions, four iterations of the 16-
instruction loop body, and the 2 return instructions.
-/

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 hiding Platform

abbrev Word := BitVec 32

/-! ## The proof's own call frame

These definitions are internal to this proof and are not part of the
approved statement. `popcount128SailCorrect` derives `Premises` from the
approved `Admissible` and turns `ReturnsIn` into the approved `CallResult`
and postcondition. -/

-- The bytes of the four input words.
def InputBytes (input : BitVec 32) (byte : Nat) : Prop :=
  ∃ address ∈ inputAddresses input, address.toNat ≤ byte ∧ byte < address.toNat + 4

-- The data accesses the routine may make: loads of 1, 2, or 4 bytes, every
-- byte on its stack or in the input words, and stores of 1, 2, or 4 bytes on
-- its stack.
def Policy (stack : StackRange) (input : BitVec 32) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧ ∀ byte, address ≤ byte → byte < address + width →
      stack.contains byte 1 ∨ InputBytes input byte,
    fun address width => width ∈ [1, 2, 4] ∧ stack.contains address width⟩

-- A call of the program at `base` with four words outside the stack.
structure Premises (program : Program) (base returnAddress input stackPointer : BitVec 32)
    (stackBytes : Nat) (memory : BitVec 32 → BitVec 32) (machine : Machine) : Prop where
  entry : CallEntry program base returnAddress stackPointer stackBytes machine
  argument : machine.regs.get? Register.x10 = some input
  words : InputWords machine input memory
  -- The input is at a nonzero address, and its one-past-the-end address is representable.
  nonnull : input ≠ 0
  endRepresentable : input.toNat + 16 < 2 ^ 32
  inputOutsideStack : ∀ address ∈ inputAddresses input, ∀ offset < 4,
    ¬ (StackRange.below stackPointer stackBytes).contains (address.toNat + offset) 1
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1

-- The result and frame at the first return, with the count available for separate theorems.
def ReturnsIn (program : Program) (base returnAddress input stackPointer : BitVec 32)
    (stackBytes : Nat) (memory : BitVec 32 → BitVec 32) (machine : Machine) (count : Nat) : Prop :=
  ∃ final,
    CallResult (program.images base) (StackRange.below stackPointer stackBytes)
      (Policy (StackRange.below stackPointer stackBytes) input) returnAddress count machine final ∧
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 (inputBits memory input).cpop.toNat) ∧
    ∀ byte, ¬ (StackRange.below stackPointer stackBytes).contains byte 1 →
      final.mem[byte]? = machine.mem[byte]?

/-! ## Per-word SWAR identity -/

section Identity

-- The arithmetic of one loop iteration with the masks the setup loads.
def swar (word : Word) : Word :=
  let pairs := word - ((word >>> (1 : Nat)) &&& 0x55555555#32)
  let nibbles := ((pairs >>> (2 : Nat)) &&& 0x33333333#32) + (pairs &&& 0x33333333#32)
  let bytes := (nibbles + (nibbles >>> (4 : Nat))) &&& 0x0f0f0f0f#32
  (bytes * 0x01010101#32) >>> (24 : Nat)

-- The eight nibbles of a word, most significant first.
def join (x : Nat → BitVec 4) : Word :=
  x 7 ++ x 6 ++ x 5 ++ x 4 ++ x 3 ++ x 2 ++ x 1 ++ x 0

theorem appendNat (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem toNatJoin (x : Nat → BitVec 4) : (join x).toNat =
    (x 0).toNat + 16 * (x 1).toNat + 256 * (x 2).toNat + 4096 * (x 3).toNat +
    65536 * (x 4).toNat + 1048576 * (x 5).toNat + 16777216 * (x 6).toNat + 268435456 * (x 7).toNat := by
  simp only [join, appendNat]
  omega

def nibble (word : Word) (index : Nat) : BitVec 4 := word.extractLsb' (4 * index) 4

-- Each nibble's bound, for `omega`.
theorem bounds (x : Nat → BitVec 4) : ∀ index, (x index).toNat < 16 := fun index => (x index).isLt

theorem splitNibbles (word : Word) : word = join (nibble word) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNatJoin]
  have := word.isLt
  simp [nibble, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem andJoin (x y : Nat → BitVec 4) : join x &&& join y = join (fun index => x index &&& y index) := by
  simp only [join]
  rw [BitVec.and_append (w := 28) (v := 4), BitVec.and_append (w := 24) (v := 4),
    BitVec.and_append (w := 20) (v := 4), BitVec.and_append (w := 16) (v := 4),
    BitVec.and_append (w := 12) (v := 4), BitVec.and_append (w := 8) (v := 4),
    BitVec.and_append (w := 4) (v := 4)]

-- A masked right shift equals shifting the correspondingly shifted mask.
theorem shiftMask (word mask : Word) (shift : Nat) :
    (word >>> shift) &&& mask = (word &&& (mask <<< shift)) >>> shift := by
  ext index bound
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft]
  by_cases inside : shift + index < 32
  · simp [BitVec.getLsbD_eq_getElem, inside, bound, show ¬ shift + index < shift by omega]
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ shift + index)]

theorem shiftJoin1 (x : Nat → BitVec 4) (even : ∀ index, (x index).toNat % 2 = 0) :
    join x >>> 1 = join (fun index => x index >>> 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, toNatJoin, Nat.shiftRight_eq_div_pow]
  have := bounds x 0; have := bounds x 1; have := bounds x 2; have := bounds x 3
  have := bounds x 4; have := bounds x 5; have := bounds x 6; have := bounds x 7
  have := even 0; have := even 1; have := even 2; have := even 3
  have := even 4; have := even 5; have := even 6; have := even 7
  omega

theorem shiftJoin2 (x : Nat → BitVec 4) (even : ∀ index, (x index).toNat % 4 = 0) :
    join x >>> 2 = join (fun index => x index >>> 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, toNatJoin, Nat.shiftRight_eq_div_pow]
  have := bounds x 0; have := bounds x 1; have := bounds x 2; have := bounds x 3
  have := bounds x 4; have := bounds x 5; have := bounds x 6; have := bounds x 7
  have := even 0; have := even 1; have := even 2; have := even 3
  have := even 4; have := even 5; have := even 6; have := even 7
  omega

theorem shiftJoin4 (x : Nat → BitVec 4) :
    join x >>> 4 = join (fun index => if index < 7 then x (index + 1) else 0#4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, toNatJoin, Nat.shiftRight_eq_div_pow]
  have := bounds x 0; have := bounds x 1; have := bounds x 2; have := bounds x 3
  have := bounds x 4; have := bounds x 5; have := bounds x 6; have := bounds x 7
  simp
  omega

theorem addJoin (x y : Nat → BitVec 4) (fits : ∀ index, (x index).toNat + (y index).toNat < 16) :
    join x + join y = join (fun index => x index + y index) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, toNatJoin]
  have := fits 0; have := fits 1; have := fits 2; have := fits 3
  have := fits 4; have := fits 5; have := fits 6; have := fits 7
  omega

theorem subJoin (x y : Nat → BitVec 4) (fits : ∀ index, (y index).toNat ≤ (x index).toNat) :
    join x - join y = join (fun index => x index - y index) := by
  have each (index : Nat) : (x index - y index).toNat = (x index).toNat - (y index).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (fits index))
  have whole : (join y).toNat ≤ (join x).toNat := by
    rw [toNatJoin, toNatJoin]
    have := fits 0; have := fits 1; have := fits 2; have := fits 3
    have := fits 4; have := fits 5; have := fits 6; have := fits 7
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr whole), toNatJoin, toNatJoin, toNatJoin]
  simp only [each]
  have := fits 0; have := fits 1; have := fits 2; have := fits 3
  have := fits 4; have := fits 5; have := fits 6; have := fits 7
  omega

-- The four-bit version of the first two SWAR steps.
def pairs4 (value : BitVec 4) : BitVec 4 := value - ((value &&& 0xa#4) >>> 1)
def halves4 (value : BitVec 4) : BitVec 4 := ((value &&& 0xc#4) >>> 2) + (value &&& 0x3#4)

theorem evenHigh : ∀ value : BitVec 4, (value &&& 0xa#4).toNat % 2 = 0 := by decide
theorem highBelow : ∀ value : BitVec 4, ((value &&& 0xa#4) >>> 1).toNat ≤ value.toNat := by decide
theorem evenUpper : ∀ value : BitVec 4, (value &&& 0xc#4).toNat % 4 = 0 := by decide
theorem halvesFit : ∀ value : BitVec 4,
    ((value &&& 0xc#4) >>> 2).toNat + (value &&& 0x3#4).toNat < 16 := by decide
theorem countBound : ∀ value : BitVec 4, (halves4 (pairs4 value)).toNat ≤ 4 := by decide
theorem countCpop : ∀ value : BitVec 4, (halves4 (pairs4 value)).toNat = value.cpop.toNat := by decide
theorem keepLow : ∀ value : BitVec 4, value &&& 0xf#4 = value := by decide

theorem mask1 : 0x55555555#32 <<< 1 = join (fun _ => 0xa#4) := by
  apply BitVec.eq_of_toNat_eq; simp [toNatJoin]
theorem mask2 : 0x33333333#32 <<< 2 = join (fun _ => 0xc#4) := by
  apply BitVec.eq_of_toNat_eq; simp [toNatJoin]
theorem mask2Low : 0x33333333#32 = join (fun _ => 0x3#4) := by
  apply BitVec.eq_of_toNat_eq; simp [toNatJoin]
theorem mask4 : 0x0f0f0f0f#32 = join (fun index => if index % 2 = 0 then 0xf#4 else 0#4) := by
  apply BitVec.eq_of_toNat_eq; simp [toNatJoin]

theorem pairsJoin (x : Nat → BitVec 4) :
    join x - ((join x >>> 1) &&& 0x55555555#32) = join (fun index => pairs4 (x index)) := by
  rw [shiftMask, mask1, andJoin, shiftJoin1 _ (fun index => evenHigh (x index)),
    subJoin _ _ (fun index => highBelow (x index))]
  rfl

theorem countJoin (x : Nat → BitVec 4) :
    ((join x >>> 2) &&& 0x33333333#32) + (join x &&& 0x33333333#32) =
      join (fun index => halves4 (x index)) := by
  rw [shiftMask, mask2, andJoin, shiftJoin2 _ (fun index => evenUpper (x index)), mask2Low,
    andJoin, addJoin _ _ (fun index => halvesFit (x index))]
  rfl

-- Multiplying by 0x01010101 accumulates the byte counts into the top byte.
theorem byteSum (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (b0 : c0 ≤ 4) (b1 : c1 ≤ 4) (b2 : c2 ≤ 4) (b3 : c3 ≤ 4)
    (b4 : c4 ≤ 4) (b5 : c5 ≤ 4) (b6 : c6 ≤ 4) (b7 : c7 ≤ 4) :
    (c0 + c1 + 256 * (c2 + c3) + 65536 * (c4 + c5) + 16777216 * (c6 + c7)) * 16843009 %
        4294967296 / 16777216 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  have expand : (c0 + c1 + 256 * (c2 + c3) + 65536 * (c4 + c5) + 16777216 * (c6 + c7)) * 16843009 =
      ((c0 + c1) + 256 * (c0 + c1 + c2 + c3) + 65536 * (c0 + c1 + c2 + c3 + c4 + c5) +
        16777216 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)) +
      4294967296 * ((c2 + c3) + 257 * (c4 + c5) + 65793 * (c6 + c7)) := by
    omega
  rw [expand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem topByte (value : Word) :
    ((value * 0x01010101#32) >>> 24).toNat = value.toNat * 16843009 % 4294967296 / 16777216 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rfl

theorem reduceJoin (n : Nat → BitVec 4) (bound : ∀ index, (n index).toNat ≤ 4) :
    ((((join n + (join n >>> 4)) &&& 0x0f0f0f0f#32) * 0x01010101#32) >>> 24).toNat =
      (n 0).toNat + (n 1).toNat + (n 2).toNat + (n 3).toNat +
        (n 4).toNat + (n 5).toNat + (n 6).toNat + (n 7).toNat := by
  rw [shiftJoin4, addJoin, mask4, andJoin]
  · rw [topByte, toNatJoin]
    simp [keepLow, BitVec.toNat_add]
    have := bound 0; have := bound 1; have := bound 2; have := bound 3
    have := bound 4; have := bound 5; have := bound 6; have := bound 7
    rw [Nat.mod_eq_of_lt (show (n 0).toNat + (n 1).toNat < 16 by omega),
      Nat.mod_eq_of_lt (show (n 2).toNat + (n 3).toNat < 16 by omega),
      Nat.mod_eq_of_lt (show (n 4).toNat + (n 5).toNat < 16 by omega),
      Nat.mod_eq_of_lt (show (n 6).toNat + (n 7).toNat < 16 by omega)]
    exact byteSum _ _ _ _ _ _ _ _ (bound 0) (bound 1) (bound 2) (bound 3)
      (bound 4) (bound 5) (bound 6) (bound 7)
  · intro index
    have := bound index
    split
    · have := bound (index + 1)
      omega
    · simp
      omega

theorem swarCpop (word : Word) : (swar word).toNat = word.cpop.toNat := by
  rw [splitNibbles word]
  simp only [swar, pairsJoin, countJoin]
  rw [reduceJoin (fun index => halves4 (pairs4 (nibble word index))) (fun index => countBound _)]
  simp only [countCpop, join, BitVec.toNat_cpop_append]
  omega

end Identity

/-! ## Register snapshot -/

section State

-- The relative PC and the nine registers the routine writes: `t0` and
-- `a0`–`a7`. Byte memory and every other register stay in the Sail frame.
structure Snapshot where
  pc : Word := 0
  a0 : Word
  a1 : Word := 0
  a2 : Word := 0
  a3 : Word := 0
  a4 : Word := 0
  a5 : Word := 0
  a6 : Word := 0
  a7 : Word := 0
  t0 : Word := 0

instance : RegisterView Snapshot where
  tracked := [5, 10, 11, 12, 13, 14, 15, 16, 17]
  pc state := state.pc
  value state index :=
    match index.val with
    | 5 => state.t0
    | 10 => state.a0
    | 11 => state.a1
    | 12 => state.a2
    | 13 => state.a3
    | 14 => state.a4
    | 15 => state.a5
    | 16 => state.a6
    | 17 => state.a7
    | _ => 0
  distinct := by decide
  nonzero := by decide

@[simp] theorem viewPc (state : Snapshot) : RegisterView.pc state = state.pc := rfl

end State

/-! ## The platform premises the step lemmas use -/

section Context

-- The shared platform premises, plus the M extension that Sail's `mul`
-- decoder requires.
structure Platform (base : Word) (frame : Machine) (input returnAddress : Word)
    (memory : Word → Word) : Prop where
  common : Riscfree.RV32.Platform Snapshot instructions base frame (inputAddresses input) returnAddress
    memory
  multiply : ∃ value, Sail.readReg Register.misa frame = .ok value frame ∧ _get_Misa_M value = 1#1

variable {base input returnAddress : Word} {frame : Machine} {memory : Word → Word}

theorem fetchAndDecode (platform : Platform base frame input returnAddress memory)
    (state : Snapshot) (index : Fin instructions.length)
    (pc : state.pc = BitVec.ofNat 32 (index.val * 4)) :
    fetch () (sync base frame state) =
        .ok (.F_Base instructions[index.val].1) (sync base frame state) ∧
      ext_decode instructions[index.val].1 (sync base frame state) =
        .ok instructions[index.val].2 (sync base frame state) := by
  obtain ⟨misa, misaRead, multiply⟩ := platform.multiply
  refine platform.common.fetchAndDecode (fun state => ?_) (by decide) state index pc
  exact linkedWordsDecode _ (platform.common.privilegeAt state) (platform.common.landingPadAt state)
    (Riscfree.RV32.Platform.systemRead state (by decide) (by decide) (by decide) misaRead) multiply

end Context

/-! ## One lemma per linked instruction -/

section Steps

variable {base input returnAddress : Word} {frame : Machine} {memory : Word → Word}
variable (platform : Platform base frame input returnAddress memory)
include platform

-- `li a1, 0`
private theorem clearTotal (state : Snapshot) (atPC : state.pc = 0#32) :
    step (sync base frame state) = some (sync base frame { state with pc := 4, a1 := 0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨0, by decide⟩ atPC
  exact Step.addi fetched decoded rfl (by decide) (by advance [viewPc, atPC])

-- `lui a3, 0x55555`
private theorem loadPairsHigh (state : Snapshot) (atPC : state.pc = 4#32) :
    step (sync base frame state) = some (sync base frame { state with pc := 8, a3 := 0x55555000 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨1, by decide⟩ atPC
  exact Step.lui fetched decoded (by decide) (by advance [viewPc, atPC])

-- `addi a2, a0, 16`
private theorem saveEnd (state : Snapshot) (atPC : state.pc = 8#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 12, a2 := state.a0 + 16 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨2, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `lui a4, 0x33333`
private theorem loadNibblesHigh (state : Snapshot) (atPC : state.pc = 12#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 16, a4 := 0x33333000 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨3, by decide⟩ atPC
  exact Step.lui fetched decoded (by decide) (by advance [viewPc, atPC])

-- `addi a3, a3, 0x555`
private theorem completePairsMask (state : Snapshot) (atPC : state.pc = 16#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 20, a3 := state.a3 + 0x555 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨4, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `addi a4, a4, 0x333`
private theorem completeNibblesMask (state : Snapshot) (atPC : state.pc = 20#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 24, a4 := state.a4 + 0x333 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨5, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `lui a5, 0xf0f1`
private theorem loadBytesHigh (state : Snapshot) (atPC : state.pc = 24#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 28, a5 := 0x0f0f1000 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨6, by decide⟩ atPC
  exact Step.lui fetched decoded (by decide) (by advance [viewPc, atPC])

-- `lui a6, 0x1010`
private theorem loadMultiplierHigh (state : Snapshot) (atPC : state.pc = 28#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 32, a6 := 0x01010000 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨7, by decide⟩ atPC
  exact Step.lui fetched decoded (by decide) (by advance [viewPc, atPC])

-- `addi a5, a5, -0xf1`
private theorem completeBytesMask (state : Snapshot) (atPC : state.pc = 32#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 36, a5 := state.a5 + 0xffffff0f }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨8, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `addi a6, a6, 0x101`
private theorem completeMultiplier (state : Snapshot) (atPC : state.pc = 36#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 40, a6 := state.a6 + 0x101 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨9, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `lw a7, 0(a0)`
private theorem loadWord (state : Snapshot) (atPC : state.pc = 40#32)
    (inRam : state.a0 ∈ inputAddresses input) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 44, a7 := memory state.a0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨10, by decide⟩ atPC
  exact platform.common.lw fetched decoded (syncRead state (by decide)) inRam (BitVec.add_zero _)
    (by decide) (by advance [viewPc, atPC])

-- `addi a0, a0, 4`
private theorem advancePointer (state : Snapshot) (atPC : state.pc = 44#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 48, a0 := state.a0 + 4 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨11, by decide⟩ atPC
  exact Step.addi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `srli t0, a7, 1`
private theorem alignPairs (state : Snapshot) (atPC : state.pc = 48#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 52, t0 := state.a7 >>> (1 : Nat) }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨12, by decide⟩ atPC
  exact Step.srli fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `and t0, t0, a3`
private theorem isolatePairHighs (state : Snapshot) (atPC : state.pc = 52#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 56, t0 := state.t0 &&& state.a3 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨13, by decide⟩ atPC
  exact Step.and fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `sub a7, a7, t0`
private theorem countPairs (state : Snapshot) (atPC : state.pc = 56#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 60, a7 := state.a7 - state.t0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨14, by decide⟩ atPC
  exact Step.sub fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `srli t0, a7, 2`
private theorem alignNibbles (state : Snapshot) (atPC : state.pc = 60#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 64, t0 := state.a7 >>> (2 : Nat) }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨15, by decide⟩ atPC
  exact Step.srli fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `and a7, a7, a4`
private theorem keepLowerPairs (state : Snapshot) (atPC : state.pc = 64#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 68, a7 := state.a7 &&& state.a4 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨16, by decide⟩ atPC
  exact Step.and fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `and t0, t0, a4`
private theorem keepUpperPairs (state : Snapshot) (atPC : state.pc = 68#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 72, t0 := state.t0 &&& state.a4 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨17, by decide⟩ atPC
  exact Step.and fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `add a7, a7, t0`
private theorem countNibbles (state : Snapshot) (atPC : state.pc = 72#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 76, a7 := state.a7 + state.t0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨18, by decide⟩ atPC
  exact Step.add fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `srli t0, a7, 4`
private theorem alignBytes (state : Snapshot) (atPC : state.pc = 76#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 80, t0 := state.a7 >>> (4 : Nat) }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨19, by decide⟩ atPC
  exact Step.srli fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `add a7, a7, t0`
private theorem sumNibbles (state : Snapshot) (atPC : state.pc = 80#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 84, a7 := state.a7 + state.t0 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨20, by decide⟩ atPC
  exact Step.add fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `and a7, a7, a5`
private theorem keepByteCounts (state : Snapshot) (atPC : state.pc = 84#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 88, a7 := state.a7 &&& state.a5 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨21, by decide⟩ atPC
  exact Step.and fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `mul a7, a7, a6`
private theorem sumBytes (state : Snapshot) (atPC : state.pc = 88#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 92, a7 := state.a7 * state.a6 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨22, by decide⟩ atPC
  exact Step.mul fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `srli a7, a7, 24`
private theorem extractCount (state : Snapshot) (atPC : state.pc = 92#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 96, a7 := state.a7 >>> (24 : Nat) }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨23, by decide⟩ atPC
  exact Step.srli fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `add a1, a1, a7`
private theorem addCount (state : Snapshot) (atPC : state.pc = 96#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 100, a1 := state.a7 + state.a1 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨24, by decide⟩ atPC
  rw [BitVec.add_comm state.a7 state.a1]
  exact Step.add fetched decoded (syncRead state (by decide)) (syncRead state (by decide)) (by decide)
    (by advance [viewPc, atPC])

-- `bne a0, a2, 40`
private theorem branchOnEnd (state : Snapshot) (atPC : state.pc = 100#32) :
    step (sync base frame state) = some (sync base frame
      { state with pc := if state.a0 = state.a2 then 104#32 else 40#32 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨25, by decide⟩ atPC
  exact platform.common.bne fetched decoded (syncRead state (by decide)) (syncRead state (by decide))
    (by rw [viewPc, atPC]; decide) (by advance [viewPc, atPC])

-- `zext.b a0, a1`
private theorem returnByte (state : Snapshot) (atPC : state.pc = 104#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := 108, a0 := state.a1 &&& 255#32 }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨26, by decide⟩ atPC
  exact Step.andi fetched decoded (syncRead state (by decide)) (by decide) (by advance [viewPc, atPC])

-- `ret`
private theorem returnToCaller (state : Snapshot) (atPC : state.pc = 108#32) :
    step (sync base frame state) =
      some (sync base frame { state with pc := returnAddress - base }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨27, by decide⟩ atPC
  exact platform.common.ret fetched decoded (by decide) (by advance [viewPc])

end Steps

/-! ## Setup, loop body, and exit -/

-- The trace this proof builds: the program's images, the stack range, the
-- routine's access policy, stopping at the return address.
abbrev Run (base returnAddress input stackPointer : Word) (stackBytes : Nat) :=
  LinkedTrace (program.images base) (StackRange.below stackPointer stackBytes)
    (Policy (StackRange.below stackPointer stackBytes) input) returnAddress

section Phases

variable {base input returnAddress stackPointer : Word} {stackBytes : Nat}
  {frame : Machine} {memory : Word → Word}

-- The setup loads the masks and the end pointer and clears the total. Each
-- mask is written as its `lui` and `addi` parts; `setupMasks` evaluates them.
def setupResult (state : Snapshot) : Snapshot :=
  { state with pc := 40, a1 := 0, a2 := state.a0 + 16, a3 := 0x55555000 + 0x555,
               a4 := 0x33333000 + 0x333, a5 := 0x0f0f1000 + 0xffffff0f,
               a6 := 0x01010000 + 0x101 }

theorem setupMasks (state : Snapshot) :
    (setupResult state).a3 = 0x55555555 ∧ (setupResult state).a4 = 0x33333333 ∧
      (setupResult state).a5 = 0x0f0f0f0f ∧ (setupResult state).a6 = 0x01010101 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- One iteration counts the word at `a0` and adds the count to `a1`.
def wordResult (memory : Word → Word) (state : Snapshot) : Snapshot :=
  let word := memory state.a0
  let pairs := word - ((word >>> (1 : Nat)) &&& state.a3)
  let upper := (pairs >>> (2 : Nat)) &&& state.a4
  let nibbles := (pairs &&& state.a4) + upper
  let shifted := nibbles >>> (4 : Nat)
  let count := (((nibbles + shifted) &&& state.a5) * state.a6) >>> (24 : Nat)
  { state with pc := if state.a0 + 4 = state.a2 then 104#32 else 40#32
               a0 := state.a0 + 4, a1 := count + state.a1, a7 := count, t0 := shifted }

variable (platform : Platform base frame input returnAddress memory)
  (stack : frame.regs.get? Register.x2 = some stackPointer)
  (fresh : ∀ index : Fin instructions.length,
    (⟨base, instructions⟩ : LinkedImage).address index ≠ returnAddress)
include platform stack fresh

-- The snapshot leaves `sp` in the frame, at its entry value.
omit platform fresh in
private theorem syncDepth (state : Snapshot) :
    (StackRange.below stackPointer stackBytes).spWithin (sync base frame state) :=
  StackRange.spAtTop ((syncFrame state Register.x2 (by decide) (by decide) (by decide)).trans stack)

-- This phase uses only instructions that cannot write memory.
private theorem traceStep {first second : Snapshot} {count : Nat} {final : Machine}
    (index : Fin instructions.length)
    (retired : step (sync base frame first) = some (sync base frame second))
    (rest : Run base returnAddress input stackPointer stackBytes count (sync base frame second) final)
    (atPC : first.pc = BitVec.ofNat 32 (index.val * 4) := by rfl)
    (noAccess : NoMemoryAccess instructions[index.val].2 = true := by decide) :
    Run base returnAddress input stackPointer stackBytes (count + 1) (sync base frame first) final := by
  have pc := readReg_succ.mp (syncReadPC (base := base) (frame := frame) first)
  rw [viewPc, atPC] at pc
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform first index atPC
  have mode : MachineState frame :=
    ⟨platform.common.privilege, platform.common.misa, platform.common.mseccfg,
      platform.common.landingPad, platform.common.status, platform.common.htif⟩
  exact .next ⟨base, instructions⟩ (program.mainMember base) index pc (fresh index)
    (syncDepth stack first) (mode.atSync base first) fetched decoded retired
    (.pure noAccess (by rw [syncMem, syncMem])) rest

-- `lw a7, 0(a0)` reads one of the four input words, which the statement
-- declares readable.
private theorem traceLoad {state : Snapshot} {count : Nat} {final : Machine}
    (atPC : state.pc = 40#32) (inRam : state.a0 ∈ inputAddresses input)
    (rest : Run base returnAddress input stackPointer stackBytes count
      (sync base frame { state with pc := 44, a7 := memory state.a0 }) final) :
    Run base returnAddress input stackPointer stackBytes (count + 1)
      (sync base frame state) final := by
  have pc := readReg_succ.mp (syncReadPC (base := base) (frame := frame) state)
  rw [viewPc, atPC] at pc
  obtain ⟨fetched, decoded⟩ := fetchAndDecode platform state ⟨10, by decide⟩ atPC
  have mode : MachineState frame :=
    ⟨platform.common.privilege, platform.common.misa, platform.common.mseccfg,
      platform.common.landingPad, platform.common.status, platform.common.htif⟩
  refine .next ⟨base, instructions⟩ (program.mainMember base) (⟨10, by decide⟩ : Fin instructions.length) pc (fresh _)
    (syncDepth stack state) (mode.atSync base state) fetched decoded
    (loadWord platform state atPC inRam) ?_ rest
  show StepAccess (Policy (StackRange.below stackPointer stackBytes) input)
    (.LOAD (0, reg 10, reg 17, false, 4)) _ _
  refine .load (pointer := state.a0) (syncRead state (by decide)) ?_ (by rw [syncMem, syncMem])
  refine ⟨by decide, ?_⟩
  intro byte low high
  right
  have offset : (0 : BitVec 12).signExtend 32 = 0#32 := by decide
  rw [offset, BitVec.add_zero] at low high
  exact ⟨state.a0, inRam, low, high⟩

private theorem setup (state : Snapshot) (atPC : state.pc = 0#32) :
    Run base returnAddress input stackPointer stackBytes 10 (sync base frame state) (sync base frame (setupResult state)) := by
  refine traceStep platform stack fresh ⟨0, by decide⟩ (clearTotal platform state atPC) ?_ atPC
  refine traceStep platform stack fresh ⟨1, by decide⟩ (loadPairsHigh platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨2, by decide⟩ (saveEnd platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨3, by decide⟩ (loadNibblesHigh platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨4, by decide⟩ (completePairsMask platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨5, by decide⟩ (completeNibblesMask platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨6, by decide⟩ (loadBytesHigh platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨7, by decide⟩ (loadMultiplierHigh platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨8, by decide⟩ (completeBytesMask platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨9, by decide⟩ (completeMultiplier platform _ rfl) ?_
  exact .done _ (syncDepth stack _)

private theorem oneWord (state : Snapshot) (atPC : state.pc = 40#32)
    (inRam : state.a0 ∈ inputAddresses input) :
    Run base returnAddress input stackPointer stackBytes 16 (sync base frame state) (sync base frame (wordResult memory state)) := by
  refine traceLoad platform stack fresh atPC inRam ?_
  refine traceStep platform stack fresh ⟨11, by decide⟩ (advancePointer platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨12, by decide⟩ (alignPairs platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨13, by decide⟩ (isolatePairHighs platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨14, by decide⟩ (countPairs platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨15, by decide⟩ (alignNibbles platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨16, by decide⟩ (keepLowerPairs platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨17, by decide⟩ (keepUpperPairs platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨18, by decide⟩ (countNibbles platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨19, by decide⟩ (alignBytes platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨20, by decide⟩ (sumNibbles platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨21, by decide⟩ (keepByteCounts platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨22, by decide⟩ (sumBytes platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨23, by decide⟩ (extractCount platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨24, by decide⟩ (addCount platform _ rfl) ?_
  refine traceStep platform stack fresh ⟨25, by decide⟩ (branchOnEnd platform _ rfl) ?_
  exact .done _ (syncDepth stack _)

private theorem finish (state : Snapshot) (atPC : state.pc = 104#32) :
    Run base returnAddress input stackPointer stackBytes 2 (sync base frame state) (sync base frame
      { state with pc := returnAddress - base, a0 := state.a1 &&& 255#32 }) := by
  refine traceStep platform stack fresh ⟨26, by decide⟩ (returnByte platform state atPC) ?_ atPC
  refine traceStep platform stack fresh ⟨27, by decide⟩ (returnToCaller platform _ rfl) ?_
  exact .done _ (syncDepth stack _)

end Phases

/-! ## The approved statement -/

section Correctness

-- With the setup masks, one iteration adds the SWAR count of the word.
theorem wordCount (memory : Word → Word) (state : Snapshot)
    (pairsMask : state.a3 = 0x55555555) (nibblesMask : state.a4 = 0x33333333)
    (bytesMask : state.a5 = 0x0f0f0f0f) (multiplier : state.a6 = 0x01010101) :
    (wordResult memory state).a1 = swar (memory state.a0) + state.a1 := by
  simp only [wordResult, swar]
  rw [pairsMask, nibblesMask, bytesMask, multiplier, BitVec.add_comm (_ &&& 0x33333333#32)]
  rfl

-- Four word counts of at most 32 fit in the returned byte.
theorem byteTotal (first second third fourth : Word)
    (firstBound : first.toNat ≤ 32) (secondBound : second.toNat ≤ 32)
    (thirdBound : third.toNat ≤ 32) (fourthBound : fourth.toNat ≤ 32) :
    ((fourth + (third + (second + (first + 0#32)))) &&& 255#32).toNat =
      first.toNat + second.toNat + third.toNat + fourth.toNat := by
  rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_add, BitVec.toNat_zero]
  omega

-- Read an ABI integer register to initialize the implementation snapshot.
private theorem integerRead {machine : Machine} (registers : IntegerRegistersPresent machine)
    (index : Fin 32) (nonzero : index ≠ 0 := by decide) :
    ∃ value, Sail.readReg (reg_of_fin index) machine = .ok value machine := by
  obtain ⟨value, stored⟩ := registers index nonzero
  exact ⟨value, readReg_succ.mpr stored⟩

private def stackBytes : Nat := 0

-- This exact instruction count applies to this linked implementation.
theorem popcount128Steps (base returnAddress input stackPointer : Word) (memory : Word → Word) (machine : Machine)
    (premises : Premises program base returnAddress input stackPointer stackBytes memory machine) :
    ReturnsIn program base returnAddress input stackPointer stackBytes memory machine 76 := by
  have platform : Platform base machine input returnAddress memory :=
    ⟨Riscfree.RV32.Platform.ofCodeImage premises.entry.mode
      (premises.entry.loaded _ (program.mainMember base)) premises.words,
      premises.multiply⟩
  obtain ⟨t0, t0Read⟩ := integerRead premises.entry.registers 5
  obtain ⟨a1, a1Read⟩ := integerRead premises.entry.registers 11
  obtain ⟨a2, a2Read⟩ := integerRead premises.entry.registers 12
  obtain ⟨a3, a3Read⟩ := integerRead premises.entry.registers 13
  obtain ⟨a4, a4Read⟩ := integerRead premises.entry.registers 14
  obtain ⟨a5, a5Read⟩ := integerRead premises.entry.registers 15
  obtain ⟨a6, a6Read⟩ := integerRead premises.entry.registers 16
  obtain ⟨a7, a7Read⟩ := integerRead premises.entry.registers 17
  let initial : Snapshot := { a0 := input, a1, a2, a3, a4, a5, a6, a7, t0 }
  have entry : sync base machine initial = machine :=
    syncSelf base machine initial
      (by
        intro index member
        change index ∈ ([5, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        -- `read_xreg n` unfolds to Sail's read of register `xn`.
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (t0Read : Sail.readReg Register.x5 machine = .ok t0 machine)
        · exact (readReg_succ.mpr premises.argument :
            Sail.readReg Register.x10 machine = .ok input machine)
        · exact (a1Read : Sail.readReg Register.x11 machine = .ok a1 machine)
        · exact (a2Read : Sail.readReg Register.x12 machine = .ok a2 machine)
        · exact (a3Read : Sail.readReg Register.x13 machine = .ok a3 machine)
        · exact (a4Read : Sail.readReg Register.x14 machine = .ok a4 machine)
        · exact (a5Read : Sail.readReg Register.x15 machine = .ok a5 machine)
        · exact (a6Read : Sail.readReg Register.x16 machine = .ok a6 machine)
        · exact (a7Read : Sail.readReg Register.x17 machine = .ok a7 machine))
      (by simpa [initial] using premises.entry.pc) (by simpa [initial] using premises.entry.nextPC)
  let seed := setupResult initial
  let first := wordResult memory seed
  let second := wordResult memory first
  let third := wordResult memory second
  let fourth := wordResult memory third
  let last : Snapshot := { fourth with pc := returnAddress - base, a0 := fourth.a1 &&& 255#32 }
  have setupStep := setup (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) initial rfl
  have firstStep := oneWord (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) seed rfl (by simp [seed, setupResult, initial, inputAddresses])
  have secondStep := oneWord (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) first
    (by simp [first, seed, setupResult, wordResult, initial])
    (by simp [first, seed, setupResult, wordResult, initial, inputAddresses])
  have thirdStep := oneWord (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) second
    (by simp [second, first, seed, setupResult, wordResult, initial, BitVec.add_assoc])
    (by simp [second, first, seed, setupResult, wordResult, initial, inputAddresses,
      BitVec.add_assoc])
  have fourthStep := oneWord (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) third
    (by simp [third, second, first, seed, setupResult, wordResult, initial, BitVec.add_assoc])
    (by simp [third, second, first, seed, setupResult, wordResult, initial, inputAddresses,
      BitVec.add_assoc])
  have returned := finish (stackPointer := stackPointer) (stackBytes := stackBytes) platform premises.entry.sp (premises.entry.beforeResume (program.mainMember base)) fourth
    (by simp [fourth, third, second, first, seed, setupResult, wordResult, initial,
      BitVec.add_assoc])
  have trace := setupStep.append (firstStep.append
    (secondStep.append (thirdStep.append (fourthStep.append returned))))
  have target : base + RegisterView.pc last = returnAddress := by
    change base + (returnAddress - base) = returnAddress
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have pcRead := syncReadPC (base := base) (frame := machine) last
  rw [target] at pcRead
  refine ⟨sync base machine last, ⟨by decide, ?_, readReg_succ.mp pcRead, ?_, ?_⟩, ?_, ?_⟩
  · have trace : Run base returnAddress input stackPointer stackBytes 76 (sync base machine initial)
        (sync base machine last) := trace
    exact Eq.mp (congrArg (fun start => Run base returnAddress input stackPointer stackBytes 76 start
      (sync base machine last)) entry) trace
  · unfold sync
    rw [readUnchanged _ _ (by decide : Register.PC ≠ Register.nextPC), writeReg_get_same, target]
  -- The register frame is proved last, as before.
  rotate_left
  · have read : Sail.readReg Register.x10 (sync base machine last) =
        .ok last.a0 (sync base machine last) := syncRead last (index := 10) (by decide)
    rw [readReg_succ.mp read]
    have firstAddress : seed.a0 = input := rfl
    have secondAddress : first.a0 = input + 4 := rfl
    have thirdAddress : second.a0 = input + 8 := by
      simp [second, first, seed, setupResult, wordResult, initial, BitVec.add_assoc]
    have fourthAddress : third.a0 = input + 12 := by
      simp [third, second, first, seed, setupResult, wordResult, initial, BitVec.add_assoc]
    have counts : fourth.a1 = swar (memory (input + 12)) + (swar (memory (input + 8)) +
        (swar (memory (input + 4)) + (swar (memory input) + 0#32))) := by
      rw [wordCount memory third rfl rfl rfl rfl, wordCount memory second rfl rfl rfl rfl,
        wordCount memory first rfl rfl rfl rfl,
        wordCount memory seed (setupMasks _).1 (setupMasks _).2.1 (setupMasks _).2.2.1
          (setupMasks _).2.2.2,
        fourthAddress, thirdAddress, secondAddress, firstAddress]
      rfl
    have bound (word : Word) : (swar word).toNat ≤ 32 := by
      rw [swarCpop]
      exact BitVec.toNat_cpop_le word
    congr 1
    apply BitVec.eq_of_toNat_eq
    change (fourth.a1 &&& 255#32).toNat = _
    rw [counts, byteTotal _ _ _ _ (bound _) (bound _) (bound _) (bound _),
      swarCpop, swarCpop, swarCpop, swarCpop]
    have total : (inputBits memory input).cpop.toNat < 2 ^ 32 := by
      have := BitVec.toNat_cpop_le (inputBits memory input)
      omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt total]
    simp only [inputBits, BitVec.toNat_cpop_append]
    omega
  · intro address _
    rw [syncMem]
  · intro register outside
    have pc : register ≠ .PC := fun same => outside (same ▸ (by decide : Register.PC ∈ CallClobbered))
    have next : register ≠ .nextPC := fun same =>
      outside (same ▸ (by decide : Register.nextPC ∈ CallClobbered))
    refine syncFrame last register pc next ?_
    intro index member
    change index ∈ ([5, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact fun same => outside (same ▸ (by decide))

theorem popcount128SailCorrect : VerifiedCall Spec linkedImage 0 where
  budget := by decide
  boundedBudget := by decide
  inhabited := ⟨0, trivial⟩
  coverage := Nonvacuity.coversEveryInput
  correct := by
    intro args bits resume sp machine admissible
    obtain ⟨_, ⟨argument, words, nonnull, endRepresentable, inputEq⟩, entry⟩ := admissible
    have premises : Premises program linkedImage.entry resume args.pointer sp 0 args.words machine :=
      ⟨entry.call, argument, words, nonnull, endRepresentable, by
        intro address member offset smallOffset inside
        simp [StackRange.below, StackRange.contains] at inside
        omega, entry.multiply⟩
    obtain ⟨final, returned, answer, _⟩ :=
      popcount128Steps linkedImage.entry resume args.pointer sp args.words machine premises
    refine ⟨76, final, { returned with trace := ?_ }, ?_⟩
    · refine returned.trace.weaken (fun image member => member) ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
        (fun image member index => entry.call.beforeResume member index)
      constructor
      · intro address width allowed
        refine ⟨allowed.1, Or.inl (fun byte low high => ?_)⟩
        rcases allowed.2 byte low high with onStack | ⟨inputAddress, member, first, last⟩
        · exact Or.inl onStack
        · exact Or.inr ⟨_, List.mem_map.mpr ⟨inputAddress, member, rfl⟩, rfl,
            ⟨by decide, first, by change byte + 1 ≤ inputAddress.toNat + 4; omega⟩⟩
      · exact fun address width allowed => ⟨allowed.1, Or.inl allowed.2⟩
    · change final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)
      rw [← inputEq]
      exact answer

/-- What every caller that supplies the reviewed 64-byte budget gets: the
popcount in `a0`, the register frame preserved, and no stack access at all. -/
theorem forStackBudget {args : Arguments} {bits : BitVec 128} {resume sp : Word} {machine : Machine}
    (admissible : Admissible Spec linkedImage stackBudget args bits resume sp machine) :
    ∃ count final,
      CallResult (program.images linkedImage.entry) (StackRange.below sp 0)
        (callPolicy linkedImage (StackRange.below sp 0) (callerRegions args)) resume count machine final ∧
      final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat) :=
  (popcount128SailCorrect.forBudget admissible).2

-- The budget corollary applies, for every input, to a concrete caller that
-- supplies exactly the budget.
theorem forStackBudgetNonvacuous (bits : BitVec 128) :
    ∃ args resume sp machine, Admissible Spec linkedImage stackBudget args bits resume sp machine ∧
      ∃ count final,
        CallResult (program.images linkedImage.entry) (StackRange.below sp 0)
          (callPolicy linkedImage (StackRange.below sp 0) (callerRegions args)) resume count machine final ∧
        final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat) := by
  obtain ⟨args, resume, sp, machine, admissible⟩ := Nonvacuity.admissible stackBudget (by decide) bits
  exact ⟨args, resume, sp, machine, admissible, forStackBudget admissible⟩

end Correctness

end Routines.Popcount128
