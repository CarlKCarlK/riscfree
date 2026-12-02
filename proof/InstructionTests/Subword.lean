import Riscfree.RV32.Subword
import InstructionTests.Harness

/-!
# Byte and halfword load and store tests

Each test runs one `lb`, `lbu`, `lh`, `lhu`, `sb`, or `sh` followed by `ret`
on a concrete witness machine whose data word lies at `0x3000` and whose `a1`
points at it. Loads check the extended value in `a0` for every byte offset
(bytes) or halfword offset (halves), with both signs. Stores check that the
stored byte or halfword lands at its address and that the other bytes of the
word are unchanged.
-/

namespace InstructionTests.Subword

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness InstructionTests

/-! ## The data word -/

def dataAddress : Nat := 0x3000

-- `a1` points at the data word.
def pointerRegs : Regs := { a1 := 0x3000 }

section Data

variable {entry : BitVec 32 × instruction} {data : List (Nat × BitVec 32)} {initial : Regs}
  {value : BitVec 32}

theorem dataWordAt (first : data.find? (fun entry => entry.1 / 4 = dataAddress / 4) =
      some (dataAddress, value)) :
    WordAt (machineOf entry data initial).mem dataAddress value :=
  dataWord (program entry) data dataAddress value (by decide)
    (Or.inr (by show codeBase.toNat + 4 * 2 ≤ dataAddress; decide)) first

theorem regionsRead :
    Sail.readReg Register.pma_regions (machineOf entry data initial) =
      .ok [wholeSpaceRegion] (machineOf entry data initial) :=
  systemRead _ _ (argumentsValid initial) (by decide) (by simp [system])

-- The read premise of a byte load from byte `offset` of the data word.
theorem byteRead (first : data.find? (fun entry => entry.1 / 4 = dataAddress / 4) =
      some (dataAddress, value))
    (state : Regs) (next offset address : BitVec 32) (index : Fin 4)
    (located : address.toNat = dataAddress + index.val) :
    let entered := write_reg_state (sync codeBase (machineOf entry data initial) state)
      Register.nextPC next
    vmem_read_addr (.Virtaddr address) offset 1 (.Load .Data) false false false entered =
      .ok (.Ok (value.extractLsb' (8 * index.val) 8)) entered :=
  (mode _ _ (argumentsValid initial)).toMachineState.loadByte state next offset address _
    [wholeSpaceRegion] wholeSpaceRegion regionsRead
    (wholeSpaceMatches address 1 (by decide) (by rw [located]; unfold dataAddress; have := index.isLt; omega)) rfl
    (by rw [located]; exact (dataWordAt first).byteAt index.val index.isLt)

-- The read premise of a halfword load from halfword `index` of the data word.
theorem halfRead (first : data.find? (fun entry => entry.1 / 4 = dataAddress / 4) =
      some (dataAddress, value))
    (state : Regs) (next offset address : BitVec 32) (index : Fin 2)
    (located : address.toNat = dataAddress + 2 * index.val) :
    let entered := write_reg_state (sync codeBase (machineOf entry data initial) state)
      Register.nextPC next
    vmem_read_addr (.Virtaddr address) offset 2 (.Load .Data) false false false entered =
      .ok (.Ok (value.extractLsb' (16 * index.val) 16)) entered :=
  (mode _ _ (argumentsValid initial)).toMachineState.loadHalf state next offset address _
    [wholeSpaceRegion] wholeSpaceRegion regionsRead
    (wholeSpaceMatches address 2 (by decide) (by rw [located]; unfold dataAddress; have := index.isLt; omega)) rfl
    (by rw [located]; unfold dataAddress; omega)
    (by rw [located]; exact (dataWordAt first).halfAt index)

-- The write premise of a store to the data word's region.
theorem byteWrite (state : Regs) (next address : BitVec 32) (value : BitVec 8)
    (fits : address.toNat + 1 ≤ 2 ^ 32) :
    let entered := write_reg_state (sync codeBase (machineOf entry data initial) state)
      Register.nextPC next
    vmem_write_addr (.Virtaddr address) 1 value (.Store .Data) false false false entered =
      .ok (.Ok true) (setByte entered address.toNat value) :=
  (mode _ _ (argumentsValid initial)).toMachineState.storeByte state next address value
    [wholeSpaceRegion] wholeSpaceRegion regionsRead (wholeSpaceMatches address 1 (by decide) fits) rfl

theorem halfWrite (state : Regs) (next address : BitVec 32) (value : BitVec 16)
    (fits : address.toNat + 2 ≤ 2 ^ 32) (aligned : address.toNat % 2 = 0) :
    let entered := write_reg_state (sync codeBase (machineOf entry data initial) state)
      Register.nextPC next
    vmem_write_addr (.Virtaddr address) 2 value (.Store .Data) false false false entered =
      .ok (.Ok true) (setHalf entered address.toNat value) :=
  (mode _ _ (argumentsValid initial)).toMachineState.storeHalf state next address value
    [wholeSpaceRegion] wholeSpaceRegion regionsRead (wholeSpaceMatches address 2 (by decide) fits) rfl
    aligned

end Data

/-! ## A harness for stores

`runOne` keeps the frame fixed. A store changes the frame's memory outside the
code, so `ret` runs on a platform built for the updated memory.
-/

section Store

variable {entry : BitVec 32 × instruction} {data : List (Nat × BitVec 32)} {initial : Regs}

private theorem readWithMemory {frame : Machine} {memory : ByteMemory} {key : Register}
    {value : RegisterType key} (read : Sail.readReg key frame = .ok value frame) :
    Sail.readReg key { frame with mem := memory } = .ok value { frame with mem := memory } := by
  have stored := readReg_succ.mp read
  exact readReg_succ.mpr stored

/-- Run a store, then `ret`. `first` is the step theorem applied to the store's
fetch and decoding; it ends at `memory`, which must agree with the witness
machine on the code bytes. -/
theorem runOneStore {next : Regs} {memory : ByteMemory} (decodes : Decodes entry)
    (uncompressed : isRVC (entry.1.extractLsb' 0 16) = false)
    (first : fetch () (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        .ok (.F_Base entry.1) (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) →
      ext_decode entry.1 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        .ok entry.2 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) →
      step (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        some (sync codeBase { machineOf entry data initial with mem := memory } next))
    (advanced : next.pc = 4)
    (codeKept : ∀ byte, codeBase.toNat ≤ byte → byte < codeBase.toNat + 4 * (program entry).length →
      memory[byte]? = (machineOf entry data initial).mem[byte]?) :
    run 2 (machineOf entry data initial) =
      some (sync codeBase { machineOf entry data initial with mem := memory }
        { next with pc := returnTo - codeBase }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode (data := data) (initial := initial) decodes uncompressed
    { initial with pc := 0 } ⟨0, by decide⟩ rfl
  have firstStep := first fetched decoded
  have stored : Platform Regs (program entry) codeBase { machineOf entry data initial with mem := memory }
      [] returnTo (fun _ => 0) :=
    Platform.ofCodeImage ((mode _ _ (argumentsValid initial)).withMemory memory)
      ((image _ _ (argumentsValid initial) (by simp [program, codeBase])).withMemory memory codeKept)
      (by simp)
  obtain ⟨retFetched, retDecoded⟩ := stored.fetchAndDecode
    (fun state member found => by
      simp only [program, List.mem_cons, List.not_mem_nil, or_false] at found
      have misaAt := Platform.systemRead (base := codeBase) state (by decide) (by decide) (by decide)
        (readWithMemory (memory := memory) (systemRead (base := codeBase) (program entry) data (argumentsValid initial)
          (key := Register.misa) (value := misaValue) (by decide) (by simp [system, Std.ExtDHashMap.get?_insert])))
      rcases found with rfl | rfl
      · exact decodes _ (stored.privilegeAt state) (stored.landingPadAt state) misaAt
      · exact retDecodes _ (stored.privilegeAt state) (stored.landingPadAt state) misaAt)
    (fun member found => by
      simp only [program, List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact uncompressed
      · decide)
    next ⟨1, by simp [program]⟩ (by simpa using advanced)
  have retStep := stored.ret (next := { next with pc := returnTo - codeBase })
    retFetched retDecoded (by decide) ⟨rfl, fun _ _ => rfl⟩
  calc run 2 (machineOf entry data initial)
      = run 2 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) := by
        rw [entrySync]
    _ = _ := runStep firstStep (runStep retStep rfl)

-- A store to the data word leaves the code bytes unchanged.
theorem byteStoreKeepsCode (address : Nat) (value : BitVec 8)
    (outside : codeBase.toNat + 4 * (program entry).length ≤ address) :
    ∀ byte, codeBase.toNat ≤ byte → byte < codeBase.toNat + 4 * (program entry).length →
      (storeByte (machineOf entry data initial).mem address value)[byte]? =
        (machineOf entry data initial).mem[byte]? :=
  fun _ _ high => storeByteOutside _ _ _ _ (by omega)

theorem halfStoreKeepsCode (address : Nat) (value : BitVec 16)
    (outside : codeBase.toNat + 4 * (program entry).length ≤ address) :
    ∀ byte, codeBase.toNat ≤ byte → byte < codeBase.toNat + 4 * (program entry).length →
      (storeHalf (machineOf entry data initial).mem address value)[byte]? =
        (machineOf entry data initial).mem[byte]? :=
  fun _ _ high => storeHalfOutside _ _ _ _ (by omega)

end Store

/-! ## Loads

The data word `0x80F17F80` has bytes `0x80`, `0x7F`, `0xF1`, `0x80` from
address `0x3000` upward and halfwords `0x7F80` and `0x80F1`.
-/

def loadData : List (Nat × BitVec 32) := [(0x3000, 0x80F17F80)]

theorem loadDataFirst : loadData.find? (fun entry => entry.1 / 4 = dataAddress / 4) =
    some (dataAddress, 0x80F17F80) := rfl

-- lb a0, 0(a1)
def lb0Entry : BitVec 32 × instruction := (0x00058503, .LOAD (0, reg 11, reg 10, false, 1))

theorem lb0Decodes : Decodes lb0Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- Byte `0x80` sign-extends to `0xFFFFFF80`.
example : run 2 (machineOf lb0Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lb0Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0xffff_ff80, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_ff80, a1 := 0x3000 }) lb0Decodes (by decide)
    (fun fetched decoded => Step.lb fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 0 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lb a0, 1(a1)
def lb1Entry : BitVec 32 × instruction := (0x00158503, .LOAD (1, reg 11, reg 10, false, 1))

theorem lb1Decodes : Decodes lb1Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- Byte `0x7F` is positive, so sign extension adds zeros.
example : run 2 (machineOf lb1Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lb1Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_007f, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_007f, a1 := 0x3000 }) lb1Decodes (by decide)
    (fun fetched decoded => Step.lb fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 1 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lb a0, 2(a1)
def lb2Entry : BitVec 32 × instruction := (0x00258503, .LOAD (2, reg 11, reg 10, false, 1))

theorem lb2Decodes : Decodes lb2Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- Byte `0xF1` sign-extends to `0xFFFFFFF1`.
example : run 2 (machineOf lb2Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lb2Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0xffff_fff1, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_fff1, a1 := 0x3000 }) lb2Decodes (by decide)
    (fun fetched decoded => Step.lb fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 2 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lb a0, 3(a1)
def lb3Entry : BitVec 32 × instruction := (0x00358503, .LOAD (3, reg 11, reg 10, false, 1))

theorem lb3Decodes : Decodes lb3Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- The top byte `0x80` sign-extends to `0xFFFFFF80`.
example : run 2 (machineOf lb3Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lb3Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0xffff_ff80, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_ff80, a1 := 0x3000 }) lb3Decodes (by decide)
    (fun fetched decoded => Step.lb fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 3 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lbu a0, 0(a1)
def lbu0Entry : BitVec 32 × instruction := (0x0005c503, .LOAD (0, reg 11, reg 10, true, 1))

theorem lbu0Decodes : Decodes lbu0Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lbu` zero-extends byte `0x80`.
example : run 2 (machineOf lbu0Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lbu0Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_0080, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_0080, a1 := 0x3000 }) lbu0Decodes (by decide)
    (fun fetched decoded => Step.lbu fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 0 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lbu a0, 1(a1)
def lbu1Entry : BitVec 32 × instruction := (0x0015c503, .LOAD (1, reg 11, reg 10, true, 1))

theorem lbu1Decodes : Decodes lbu1Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lbu` of byte `0x7F`.
example : run 2 (machineOf lbu1Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lbu1Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_007f, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_007f, a1 := 0x3000 }) lbu1Decodes (by decide)
    (fun fetched decoded => Step.lbu fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 1 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lbu a0, 2(a1)
def lbu2Entry : BitVec 32 × instruction := (0x0025c503, .LOAD (2, reg 11, reg 10, true, 1))

theorem lbu2Decodes : Decodes lbu2Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lbu` zero-extends byte `0xF1`.
example : run 2 (machineOf lbu2Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lbu2Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_00f1, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_00f1, a1 := 0x3000 }) lbu2Decodes (by decide)
    (fun fetched decoded => Step.lbu fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 2 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lbu a0, 3(a1)
def lbu3Entry : BitVec 32 × instruction := (0x0035c503, .LOAD (3, reg 11, reg 10, true, 1))

theorem lbu3Decodes : Decodes lbu3Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lbu` zero-extends the top byte `0x80`.
example : run 2 (machineOf lbu3Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lbu3Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_0080, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_0080, a1 := 0x3000 }) lbu3Decodes (by decide)
    (fun fetched decoded => Step.lbu fetched decoded (syncRead _ (by decide))
      (byteRead loadDataFirst _ _ _ _ 3 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lh a0, 0(a1)
def lh0Entry : BitVec 32 × instruction := (0x00059503, .LOAD (0, reg 11, reg 10, false, 2))

theorem lh0Decodes : Decodes lh0Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- Halfword `0x7F80` is positive, so sign extension adds zeros.
example : run 2 (machineOf lh0Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lh0Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_7f80, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_7f80, a1 := 0x3000 }) lh0Decodes (by decide)
    (fun fetched decoded => Step.lh fetched decoded (syncRead _ (by decide))
      (halfRead loadDataFirst _ _ _ _ 0 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lh a0, 2(a1)
def lh2Entry : BitVec 32 × instruction := (0x00259503, .LOAD (2, reg 11, reg 10, false, 2))

theorem lh2Decodes : Decodes lh2Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- Halfword `0x80F1` sign-extends to `0xFFFF80F1`.
example : run 2 (machineOf lh2Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lh2Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0xffff_80f1, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0xffff_80f1, a1 := 0x3000 }) lh2Decodes (by decide)
    (fun fetched decoded => Step.lh fetched decoded (syncRead _ (by decide))
      (halfRead loadDataFirst _ _ _ _ 1 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lhu a0, 0(a1)
def lhu0Entry : BitVec 32 × instruction := (0x0005d503, .LOAD (0, reg 11, reg 10, true, 2))

theorem lhu0Decodes : Decodes lhu0Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lhu` of halfword `0x7F80`.
example : run 2 (machineOf lhu0Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lhu0Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_7f80, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_7f80, a1 := 0x3000 }) lhu0Decodes (by decide)
    (fun fetched decoded => Step.lhu fetched decoded (syncRead _ (by decide))
      (halfRead loadDataFirst _ _ _ _ 0 (by decide)) (by decide) (by advance [viewPc]))
    rfl

-- lhu a0, 2(a1)
def lhu2Entry : BitVec 32 × instruction := (0x0025d503, .LOAD (2, reg 11, reg 10, true, 2))

theorem lhu2Decodes : Decodes lhu2Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

-- `lhu` zero-extends halfword `0x80F1`.
example : run 2 (machineOf lhu2Entry loadData pointerRegs) =
    some (sync codeBase (machineOf lhu2Entry loadData pointerRegs)
      ({ pc := returnTo - codeBase, a0 := 0x0000_80f1, a1 := 0x3000 } : Regs)) :=
  runOne (next := { pc := 4, a0 := 0x0000_80f1, a1 := 0x3000 }) lhu2Decodes (by decide)
    (fun fetched decoded => Step.lhu fetched decoded (syncRead _ (by decide))
      (halfRead loadDataFirst _ _ _ _ 1 (by decide)) (by decide) (by advance [viewPc]))
    rfl

/-! ## Stores

The data word `0x11223344` has bytes `0x44`, `0x33`, `0x22`, `0x11` from
address `0x3000` upward. `a2` holds more bits than the store writes, so each
test also checks that only the low byte or halfword is stored.
-/

def storeData : List (Nat × BitVec 32) := [(0x3000, 0x11223344)]

theorem storeDataFirst : storeData.find? (fun entry => entry.1 / 4 = dataAddress / 4) =
    some (dataAddress, 0x11223344) := rfl

def sbRegs : Regs := { a1 := 0x3000, a2 := 0xffff_ffab }

def shRegs : Regs := { a1 := 0x3000, a2 := 0x1234_beef }

-- sb a2, 1(a1)
def sb1Entry : BitVec 32 × instruction := (0x00c580a3, .STORE (1, reg 12, reg 11, 1))

theorem sb1Decodes : Decodes sb1Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sb1Step
    (fetched : fetch () (sync codeBase (machineOf sb1Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      .ok (.F_Base sb1Entry.1) (sync codeBase (machineOf sb1Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)))
    (decoded : ext_decode sb1Entry.1 (sync codeBase (machineOf sb1Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      .ok sb1Entry.2 (sync codeBase (machineOf sb1Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs))) :
    step (sync codeBase (machineOf sb1Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      some (sync codeBase (setByte (machineOf sb1Entry storeData sbRegs) 0x3001 0xab)
        ({ pc := 4, a1 := 0x3000, a2 := 0xffff_ffab } : Regs)) := by
  have stepped := Step.sb (pointer := 0x3000) (value := 0xffff_ffab)
    (next := ({ pc := 4, a1 := 0x3000, a2 := 0xffff_ffab } : Regs)) fetched decoded
    (syncRead _ (by decide)) (syncRead _ (by decide)) (byteWrite _ _ _ _ (by decide))
    (by advance [viewPc])
  rwa [show ((0x3000 : BitVec 32) + (1 : BitVec 12).signExtend 32).toNat = 0x3001 by decide,
    show (0xffff_ffab : BitVec 32).setWidth 8 = 0xab by decide] at stepped

-- The byte `0xab` lands at `0x3001`, and the word at `0x3000` reads `0x1122AB44`.
example : ∃ final, run 2 (machineOf sb1Entry storeData sbRegs) = some final ∧
    WordAt final.mem 0x3000 0x1122AB44 := by
  refine ⟨_, runOneStore (memory := storeByte (machineOf sb1Entry storeData sbRegs).mem 0x3001 0xab)
    (next := { pc := 4, a1 := 0x3000, a2 := 0xffff_ffab }) sb1Decodes (by decide)
    sb1Step rfl (byteStoreKeepsCode _ _ (by decide)), ?_⟩
  have word := (dataWordAt (entry := sb1Entry) (initial := sbRegs) storeDataFirst).storeByteInside
    1 0xab
  rw [show replaceByte 0x11223344 1 0xab = 0x1122AB44 by decide] at word
  simpa using word

-- sb a2, 3(a1)
def sb3Entry : BitVec 32 × instruction := (0x00c581a3, .STORE (3, reg 12, reg 11, 1))

theorem sb3Decodes : Decodes sb3Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sb3Step
    (fetched : fetch () (sync codeBase (machineOf sb3Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      .ok (.F_Base sb3Entry.1) (sync codeBase (machineOf sb3Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)))
    (decoded : ext_decode sb3Entry.1 (sync codeBase (machineOf sb3Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      .ok sb3Entry.2 (sync codeBase (machineOf sb3Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs))) :
    step (sync codeBase (machineOf sb3Entry storeData sbRegs) ({ sbRegs with pc := 0 } : Regs)) =
      some (sync codeBase (setByte (machineOf sb3Entry storeData sbRegs) 0x3003 0xab)
        ({ pc := 4, a1 := 0x3000, a2 := 0xffff_ffab } : Regs)) := by
  have stepped := Step.sb (pointer := 0x3000) (value := 0xffff_ffab)
    (next := ({ pc := 4, a1 := 0x3000, a2 := 0xffff_ffab } : Regs)) fetched decoded
    (syncRead _ (by decide)) (syncRead _ (by decide)) (byteWrite _ _ _ _ (by decide))
    (by advance [viewPc])
  rwa [show ((0x3000 : BitVec 32) + (3 : BitVec 12).signExtend 32).toNat = 0x3003 by decide,
    show (0xffff_ffab : BitVec 32).setWidth 8 = 0xab by decide] at stepped

-- The byte `0xab` lands at `0x3003`, and the word at `0x3000` reads `0xAB223344`.
example : ∃ final, run 2 (machineOf sb3Entry storeData sbRegs) = some final ∧
    WordAt final.mem 0x3000 0xAB223344 := by
  refine ⟨_, runOneStore (memory := storeByte (machineOf sb3Entry storeData sbRegs).mem 0x3003 0xab)
    (next := { pc := 4, a1 := 0x3000, a2 := 0xffff_ffab }) sb3Decodes (by decide)
    sb3Step rfl (byteStoreKeepsCode _ _ (by decide)), ?_⟩
  have word := (dataWordAt (entry := sb3Entry) (initial := sbRegs) storeDataFirst).storeByteInside
    3 0xab
  rw [show replaceByte 0x11223344 3 0xab = 0xAB223344 by decide] at word
  simpa using word

-- sh a2, 0(a1)
def sh0Entry : BitVec 32 × instruction := (0x00c59023, .STORE (0, reg 12, reg 11, 2))

theorem sh0Decodes : Decodes sh0Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sh0Step
    (fetched : fetch () (sync codeBase (machineOf sh0Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      .ok (.F_Base sh0Entry.1) (sync codeBase (machineOf sh0Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)))
    (decoded : ext_decode sh0Entry.1 (sync codeBase (machineOf sh0Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      .ok sh0Entry.2 (sync codeBase (machineOf sh0Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs))) :
    step (sync codeBase (machineOf sh0Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      some (sync codeBase (setHalf (machineOf sh0Entry storeData shRegs) 0x3000 0xbeef)
        ({ pc := 4, a1 := 0x3000, a2 := 0x1234_beef } : Regs)) := by
  have stepped := Step.sh (pointer := 0x3000) (value := 0x1234_beef)
    (next := ({ pc := 4, a1 := 0x3000, a2 := 0x1234_beef } : Regs)) fetched decoded
    (syncRead _ (by decide)) (syncRead _ (by decide)) (halfWrite _ _ _ _ (by decide) (by decide))
    (by advance [viewPc])
  rwa [show ((0x3000 : BitVec 32) + (0 : BitVec 12).signExtend 32).toNat = 0x3000 by decide,
    show (0x1234_beef : BitVec 32).setWidth 16 = 0xbeef by decide] at stepped

-- The halfword `0xbeef` lands at `0x3000`, and the word at `0x3000` reads `0x1122BEEF`.
example : ∃ final, run 2 (machineOf sh0Entry storeData shRegs) = some final ∧
    WordAt final.mem 0x3000 0x1122BEEF := by
  refine ⟨_, runOneStore (memory := storeHalf (machineOf sh0Entry storeData shRegs).mem 0x3000 0xbeef)
    (next := { pc := 4, a1 := 0x3000, a2 := 0x1234_beef }) sh0Decodes (by decide)
    sh0Step rfl (halfStoreKeepsCode _ _ (by decide)), ?_⟩
  have word := (dataWordAt (entry := sh0Entry) (initial := shRegs) storeDataFirst).storeHalfInside
    0 0xbeef
  rw [show replaceHalf 0x11223344 0 0xbeef = 0x1122BEEF by decide] at word
  simpa using word

-- sh a2, 2(a1)
def sh2Entry : BitVec 32 × instruction := (0x00c59123, .STORE (2, reg 12, reg 11, 2))

theorem sh2Decodes : Decodes sh2Entry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem sh2Step
    (fetched : fetch () (sync codeBase (machineOf sh2Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      .ok (.F_Base sh2Entry.1) (sync codeBase (machineOf sh2Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)))
    (decoded : ext_decode sh2Entry.1 (sync codeBase (machineOf sh2Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      .ok sh2Entry.2 (sync codeBase (machineOf sh2Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs))) :
    step (sync codeBase (machineOf sh2Entry storeData shRegs) ({ shRegs with pc := 0 } : Regs)) =
      some (sync codeBase (setHalf (machineOf sh2Entry storeData shRegs) 0x3002 0xbeef)
        ({ pc := 4, a1 := 0x3000, a2 := 0x1234_beef } : Regs)) := by
  have stepped := Step.sh (pointer := 0x3000) (value := 0x1234_beef)
    (next := ({ pc := 4, a1 := 0x3000, a2 := 0x1234_beef } : Regs)) fetched decoded
    (syncRead _ (by decide)) (syncRead _ (by decide)) (halfWrite _ _ _ _ (by decide) (by decide))
    (by advance [viewPc])
  rwa [show ((0x3000 : BitVec 32) + (2 : BitVec 12).signExtend 32).toNat = 0x3002 by decide,
    show (0x1234_beef : BitVec 32).setWidth 16 = 0xbeef by decide] at stepped

-- The halfword `0xbeef` lands at `0x3002`, and the word at `0x3000` reads `0xBEEF3344`.
example : ∃ final, run 2 (machineOf sh2Entry storeData shRegs) = some final ∧
    WordAt final.mem 0x3000 0xBEEF3344 := by
  refine ⟨_, runOneStore (memory := storeHalf (machineOf sh2Entry storeData shRegs).mem 0x3002 0xbeef)
    (next := { pc := 4, a1 := 0x3000, a2 := 0x1234_beef }) sh2Decodes (by decide)
    sh2Step rfl (halfStoreKeepsCode _ _ (by decide)), ?_⟩
  have word := (dataWordAt (entry := sh2Entry) (initial := shRegs) storeDataFirst).storeHalfInside
    1 0xbeef
  rw [show replaceHalf 0x11223344 1 0xbeef = 0xBEEF3344 by decide] at word
  simpa using word

end InstructionTests.Subword
