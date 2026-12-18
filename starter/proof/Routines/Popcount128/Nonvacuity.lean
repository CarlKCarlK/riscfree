import Routines.Popcount128.Spec
import Routines.Popcount128.Code
import Riscfree.RV32.ConcreteContract

/-!
# The premises of `popcount128`'s theorem can all hold

The correctness clause of `Popcount128.Spec` is conditional. For every input
this module constructs a concrete call that is `Admissible` for the checked
image with any stack of up to 4096 bytes. With no stack it is the certificate's
coverage clause; with the reviewed budget it shows that
`VerifiedCall.forBudget` applies.
-/

namespace Routines.Popcount128.Nonvacuity

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

-- The four input words lie at `inputBase`; the stack top is `stackTop`.
def inputBase : BitVec 32 := 0x3000

def stackTop : BitVec 32 := 0x5000

def data (w0 w1 w2 w3 : BitVec 32) : List (Nat × BitVec 32) :=
  [(0x3000, w0), (0x3004, w1), (0x3008, w2), (0x300c, w3)]

def memoryOf (w0 w1 w2 w3 : BitVec 32) (address : BitVec 32) : BitVec 32 :=
  if address = inputBase then w0
  else if address = inputBase + 4 then w1
  else if address = inputBase + 8 then w2
  else w3

def frame (w0 w1 w2 w3 : BitVec 32) : Machine :=
  Witness.machine instructions (data w0 w1 w2 w3) [] linkedImage.entry

-- Enter with `ra = returnTo`, `sp = stackTop`, `a0 = inputBase`, and every other register zero.
def snapshot : Snapshot :=
  ⟨linkedImage.entry, fun index =>
    if index = 1 then Witness.returnTo else if index = 2 then stackTop else
      if index = 10 then inputBase else 0⟩

def witness (w0 w1 w2 w3 : BitVec 32) : Machine := sync 0 (frame w0 w1 w2 w3) snapshot

theorem valid : Witness.Valid [] := by intro entry member; cases member

theorem entry (stackBytes : Nat) (smallStack : stackBytes ≤ 0x1000) (w0 w1 w2 w3 : BitVec 32)
    (args : Arguments) (regions : args = ⟨inputBase, memoryOf w0 w1 w2 w3⟩) :
    MachineEntry linkedImage Witness.returnTo stackTop stackBytes (callerRegions args)
      (witness w0 w1 w2 w3) := by
  subst regions
  have system : System (frame w0 w1 w2 w3) := witnessSystem _ _ _
  -- The input words are read grants; no region is an owned allocation.
  have unowned : ∀ region ∈ callerRegions ⟨inputBase, memoryOf w0 w1 w2 w3⟩, region.owned = false := by
    simp [callerRegions]
  have allocations := MachineEntry.allocations_of_unowned (image := linkedImage)
    (machine := witness w0 w1 w2 w3) unowned
  have top : stackTop.toNat = 0x5000 := rfl
  refine ⟨?_, ⟨Witness.misaValue, system.misaAt _, by decide⟩, (fun _ member => by cases member),
    ?_, ?_, allocations.1, allocations.2⟩
  · apply system.callEntry snapshot linkedImage.program stackBytes
    · intro image member
      simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
      subst member
      exact Witness.image instructions _ valid (by decide) (by decide)
    · simp [Program.Disjoint, Program.images, linkedImage, program]
    · rintro ⟨image, member, low, high⟩
      simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
      subst member
      revert low high
      decide
    · decide
    · change StackFits stackBytes 0x5000
      exact .inr (by omega)
    · rintro address ⟨image, member, low, _⟩ ⟨_, _, above⟩
      simp only [Program.images, linkedImage, program, List.map_nil, List.mem_singleton] at member
      subst member
      change 0x800004a8 ≤ address at low
      change address + 1 ≤ 0x5000 at above
      omega
    · decide
    · exact (show getElem (0x2000#32) 1 (of_decide_eq_true rfl) = false by decide)
  · intro reserved member
    simp only [ExecutableImage.allLoadRanges, linkedImage, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [ByteRange.disjoint, top] <;> omega
  · intro region member
    simp only [callerRegions, inputAddresses, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, ?_, fun impossible => Bool.noConfusion impossible⟩ <;>
      simp [ByteRange.disjoint, top, inputBase] <;> omega

-- The body of `InputWords` at one address.
def ReadableWord (machine : Machine) (memory : BitVec 32 → BitVec 32) (address : BitVec 32) : Prop :=
  ∃ regions region byte0 byte1 byte2 byte3,
    Sail.readReg Register.pma_regions machine = .ok regions machine ∧
    matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
    region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
    machine.mem[address.toNat]? = some byte0 ∧ machine.mem[address.toNat + 1]? = some byte1 ∧
    machine.mem[address.toNat + 2]? = some byte2 ∧ machine.mem[address.toNat + 3]? = some byte3 ∧
    memory address = byte3 ++ byte2 ++ byte1 ++ byte0

theorem inputWord (w0 w1 w2 w3 address value : BitVec 32) (aligned : address.toNat % 4 = 0)
    (fits : address.toNat + 4 ≤ 2 ^ 32)
    (outside : address.toNat + 4 ≤ linkedImage.entry.toNat ∨
      linkedImage.entry.toNat + 4 * instructions.length ≤ address.toNat)
    (first : (data w0 w1 w2 w3).find? (fun entry => entry.1 / 4 = address.toNat / 4) =
      some (address.toNat, value))
    (stored : memoryOf w0 w1 w2 w3 address = value) :
    ReadableWord (witness w0 w1 w2 w3) (memoryOf w0 w1 w2 w3) address := by
  obtain ⟨regions, region, byte0, byte1, byte2, byte3, read, matched, readable, aligned', at0, at1,
    at2, at3, joined⟩ := Witness.ramWord (base := linkedImage.entry) (arguments := []) instructions
      (data w0 w1 w2 w3) valid address value aligned fits outside first
  have memory : (witness w0 w1 w2 w3).mem = (frame w0 w1 w2 w3).mem := syncMem _
  unfold ReadableWord
  rw [memory]
  exact ⟨regions, region, byte0, byte1, byte2, byte3,
    syncReadFrame snapshot _ (by decide) (by decide) (by decide) read, matched, readable, aligned',
    at0, at1, at2, at3, stored.trans joined⟩

-- One theorem per input word. Proving the four cases inside one tactic proof
-- of `words` causes a kernel definitional-equality blowup.
theorem word0 (w0 w1 w2 w3 : BitVec 32) :
    ReadableWord (witness w0 w1 w2 w3) (memoryOf w0 w1 w2 w3) inputBase :=
  inputWord _ _ _ _ _ w0 (by decide) (by decide) (by decide) (by simp [data, inputBase])
    (by simp [memoryOf])

theorem word1 (w0 w1 w2 w3 : BitVec 32) :
    ReadableWord (witness w0 w1 w2 w3) (memoryOf w0 w1 w2 w3) (inputBase + 4) :=
  inputWord _ _ _ _ _ w1 (by decide) (by decide) (by decide) (by simp [data, inputBase])
    (by simp [memoryOf, inputBase])

theorem word2 (w0 w1 w2 w3 : BitVec 32) :
    ReadableWord (witness w0 w1 w2 w3) (memoryOf w0 w1 w2 w3) (inputBase + 8) :=
  inputWord _ _ _ _ _ w2 (by decide) (by decide) (by decide) (by simp [data, inputBase])
    (by simp [memoryOf, inputBase])

theorem word3 (w0 w1 w2 w3 : BitVec 32) :
    ReadableWord (witness w0 w1 w2 w3) (memoryOf w0 w1 w2 w3) (inputBase + 12) :=
  inputWord _ _ _ _ _ w3 (by decide) (by decide) (by decide) (by simp [data, inputBase])
    (by simp [memoryOf, inputBase])

theorem words (w0 w1 w2 w3 : BitVec 32) :
    InputWords (witness w0 w1 w2 w3) inputBase (memoryOf w0 w1 w2 w3) := by
  intro address member
  simp only [inputAddresses, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact word0 w0 w1 w2 w3
  · exact word1 w0 w1 w2 w3
  · exact word2 w0 w1 w2 w3
  · exact word3 w0 w1 w2 w3

-- Split an arbitrary 128-bit value into the words at the four input addresses.
-- The stack `[0x5000 - stackBytes, 0x5000)` lies above the input words and
-- below every reserved load range of the image.
theorem admissible (stackBytes : Nat) (smallStack : stackBytes ≤ 0x1000) (bits : BitVec 128) :
    ∃ args resume sp machine, Admissible Spec linkedImage stackBytes args bits resume sp machine := by
  let word0 := bits.extractLsb' 0 32
  let word1 := bits.extractLsb' 32 32
  let word2 := bits.extractLsb' 64 32
  let word3 := bits.extractLsb' 96 32
  have a0 := readReg_succ.mp (syncRead (base := 0) (frame := frame word0 word1 word2 word3) snapshot
    (index := 10) (by decide))
  rw [show RegisterView.value snapshot 10 = inputBase by decide] at a0
  refine ⟨⟨inputBase, memoryOf word0 word1 word2 word3⟩, Witness.returnTo, stackTop,
    witness word0 word1 word2 word3, trivial,
    ⟨a0, words word0 word1 word2 word3, show inputBase ≠ 0 by decide,
      show inputBase.toNat + 16 < 2 ^ 32 by decide, ?_⟩,
    entry stackBytes smallStack word0 word1 word2 word3 _ rfl⟩
  change inputBits (memoryOf word0 word1 word2 word3) inputBase = bits
  have address1 : inputBase + 4 ≠ inputBase := by decide
  have address2 : inputBase + 8 ≠ inputBase ∧ inputBase + 8 ≠ inputBase + 4 := by decide
  have address3 : inputBase + 12 ≠ inputBase ∧ inputBase + 12 ≠ inputBase + 4 ∧
      inputBase + 12 ≠ inputBase + 8 := by decide
  simp only [inputBits, memoryOf, address1, address2.1, address2.2, address3.1, address3.2.1,
    address3.2.2, ↓reduceIte, word0, word1, word2, word3]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 96 = 64 + 32),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 64 = 32 + 32),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 0 + 32)]
  simp

theorem coversEveryInput : CoversDomain Spec linkedImage 0 :=
  fun bits _ => admissible 0 (by decide) bits

end Routines.Popcount128.Nonvacuity
