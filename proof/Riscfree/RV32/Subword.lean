import Riscfree.RV32.Fetch

/-!
# Byte and halfword loads and stores

Step theorems for `lb`, `lbu`, `lh`, `lhu`, `sb`, and `sh`, mirroring the word
lemmas in `Store.lean`, `Memory.lean`, `Fetch.lean`, and `Steps.lean`.

* Memory: `storeByte` and `storeHalf` write one or two little-endian bytes and
  leave every other byte unchanged (`storeByteOutside`, `storeHalfOutside`).
  `HalfAt` is the halfword analog of `WordAt`. `replaceByte` and
  `replaceHalf` give the word that results from storing a byte or halfword
  inside an initialized word (`WordAt.storeByteInside`,
  `WordAt.storeHalfInside`).
* Sail: the data access needs the same address-local facts as a word access
  (machine mode, `MPRV` clear, the PMA region that matches this address and
  width readable or writable, and the host interface off). A halfword access
  must be two-byte aligned; a byte access needs no alignment.
* Steps: `lb` and `lh` write the sign extension of the loaded value (`signExtend
  32`), `lbu` and `lhu` its zero extension (`setWidth 32`). `sb` and `sh` store
  the low 8 or 16 bits of the source register (`setWidth 8`, `setWidth 16`).
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-! ## Memory -/

def storeByte (memory : ByteMemory) (address : Nat) (value : BitVec 8) : ByteMemory :=
  memory.insert address value

-- Two little-endian bytes: the low byte at `address`, the high byte after it.
def storeHalf (memory : ByteMemory) (address : Nat) (value : BitVec 16) : ByteMemory :=
  (memory.insert address (value.extractLsb' 0 8)).insert (address + 1) (value.extractLsb' 8 8)

def setByte (state : Machine) (address : Nat) (value : BitVec 8) : Machine :=
  { state with mem := storeByte state.mem address value }

def setHalf (state : Machine) (address : Nat) (value : BitVec 16) : Machine :=
  { state with mem := storeHalf state.mem address value }

theorem storeByteSame (memory : ByteMemory) (address : Nat) (value : BitVec 8) :
    (storeByte memory address value)[address]? = some value := by
  simp [storeByte]

theorem storeByteOutside (memory : ByteMemory) (address : Nat) (value : BitVec 8)
    (observed : Nat) (outside : observed ≠ address) :
    (storeByte memory address value)[observed]? = memory[observed]? := by
  have different : address ≠ observed := Ne.symm outside
  simp [storeByte, Std.ExtHashMap.getElem?_insert, different]

theorem storeHalfOutside (memory : ByteMemory) (address : Nat) (value : BitVec 16)
    (observed : Nat) (outside : observed < address ∨ address + 2 ≤ observed) :
    (storeHalf memory address value)[observed]? = memory[observed]? := by
  have first : address ≠ observed := by omega
  have second : address + 1 ≠ observed := by omega
  simp [storeHalf, Std.ExtHashMap.getElem?_insert, first, second]

-- An initialized halfword is represented by its two little-endian bytes.
def HalfAt (memory : ByteMemory) (address : Nat) (value : BitVec 16) : Prop :=
  ∀ byte : Fin 2, memory[address + byte.val]? = some (value.extractLsb' (8 * byte.val) 8)

theorem halfAtStore (memory : ByteMemory) (address : Nat) (value : BitVec 16) :
    HalfAt (storeHalf memory address value) address value := by
  intro byte
  fin_cases byte <;>
    simp (disch := omega) only [storeHalf, Std.ExtHashMap.getElem?_insert,
      Nat.reduceMul, Nat.add_zero, beq_iff_eq, if_true, if_neg]

-- A halfword depends only on its own two bytes.
theorem HalfAt.congr {memory other : ByteMemory} {address : Nat} {value : BitVec 16}
    (half : HalfAt memory address value)
    (same : ∀ byte, address ≤ byte → byte < address + 2 → other[byte]? = memory[byte]?) :
    HalfAt other address value := by
  intro byte
  rw [same _ (by omega) (by have := byte.isLt; omega)]
  exact half byte

theorem HalfAt.storeByteOther {memory : ByteMemory} {address written : Nat} {value : BitVec 16}
    {data : BitVec 8} (half : HalfAt memory address value)
    (apart : written < address ∨ address + 2 ≤ written) :
    HalfAt (storeByte memory written data) address value :=
  half.congr fun _ low high => storeByteOutside _ _ _ _ (by omega)

theorem HalfAt.storeHalfOther {memory : ByteMemory} {address written : Nat} {value data : BitVec 16}
    (half : HalfAt memory address value)
    (apart : address + 2 ≤ written ∨ written + 2 ≤ address) :
    HalfAt (storeHalf memory written data) address value :=
  half.congr fun _ low high => storeHalfOutside _ _ _ _ (by omega)

theorem HalfAt.storeWordOther {memory : ByteMemory} {address written : Nat} {value : BitVec 16}
    {data : BitVec 32} (half : HalfAt memory address value)
    (apart : address + 2 ≤ written ∨ written + 4 ≤ address) :
    HalfAt (storeWord memory written data) address value :=
  half.congr fun _ low high => storeWordOutside _ _ _ _ (by omega)

theorem WordAt.storeByteOther {memory : ByteMemory} {address written : Nat} {value : BitVec 32}
    {data : BitVec 8} (word : WordAt memory address value)
    (apart : written < address ∨ address + 4 ≤ written) :
    WordAt (storeByte memory written data) address value :=
  word.congr fun _ low high => storeByteOutside _ _ _ _ (by omega)

theorem WordAt.storeHalfOther {memory : ByteMemory} {address written : Nat} {value : BitVec 32}
    {data : BitVec 16} (word : WordAt memory address value)
    (apart : address + 4 ≤ written ∨ written + 2 ≤ address) :
    WordAt (storeHalf memory written data) address value :=
  word.congr fun _ low high => storeHalfOutside _ _ _ _ (by omega)

-- Byte `offset` of an initialized word, as a lookup at a plain address.
theorem WordAt.byteAt {memory : ByteMemory} {address : Nat} {value : BitVec 32}
    (word : WordAt memory address value) (offset : Nat) (small : offset < 4) :
    memory[address + offset]? = some (value.extractLsb' (8 * offset) 8) :=
  word ⟨offset, small⟩

-- Halfword `offset` (0 for the low half, 1 for the high half) of an initialized word.
theorem WordAt.halfAt {memory : ByteMemory} {address : Nat} {value : BitVec 32}
    (word : WordAt memory address value) (offset : Fin 2) :
    HalfAt memory (address + 2 * offset.val) (value.extractLsb' (16 * offset.val) 16) := by
  intro byte
  have stored := word ⟨2 * offset.val + byte.val, by omega⟩
  rw [Nat.add_assoc, stored]
  congr 1
  have low : ∀ bit < 8, bit < 16 := by omega
  have high : ∀ bit < 8, 8 + bit < 16 := by omega
  fin_cases offset <;> fin_cases byte <;> ext bit bound <;>
    simp [BitVec.getElem_extractLsb', low bit bound, high bit bound, ← Nat.add_assoc]

/-! ## Words with one byte or halfword replaced -/

-- The little-endian word whose byte `index` is `byte index`.
def wordOfBytes (byte : Fin 4 → BitVec 8) : BitVec 32 := byte 3 ++ byte 2 ++ byte 1 ++ byte 0

theorem wordOfBytesByte (byte : Fin 4 → BitVec 8) (index : Fin 4) :
    (wordOfBytes byte).extractLsb' (8 * index.val) 8 = byte index := by
  ext bit bound
  rw [BitVec.getElem_extractLsb', wordOfBytes, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_append]
  fin_cases index <;> simp only [Fin.isValue] <;> split_ifs <;> first | omega | (congr 1; omega)

-- `value` with its byte `offset` (0 is the least significant) replaced by `data`.
def replaceByte (value : BitVec 32) (offset : Fin 4) (data : BitVec 8) : BitVec 32 :=
  wordOfBytes fun index => if index = offset then data else value.extractLsb' (8 * index.val) 8

-- `value` with its halfword `offset` (0 is the low half) replaced by `data`.
def replaceHalf (value : BitVec 32) (offset : Fin 2) (data : BitVec 16) : BitVec 32 :=
  wordOfBytes fun index =>
    if index.val / 2 = offset.val then data.extractLsb' (8 * (index.val % 2)) 8
    else value.extractLsb' (8 * index.val) 8

theorem replaceByteBytes (value : BitVec 32) (offset byte : Fin 4) (data : BitVec 8) :
    (replaceByte value offset data).extractLsb' (8 * byte.val) 8 =
      if byte = offset then data else value.extractLsb' (8 * byte.val) 8 :=
  wordOfBytesByte _ byte

theorem replaceHalfBytes (value : BitVec 32) (offset : Fin 2) (byte : Fin 4) (data : BitVec 16) :
    (replaceHalf value offset data).extractLsb' (8 * byte.val) 8 =
      if byte.val / 2 = offset.val then data.extractLsb' (8 * (byte.val % 2)) 8
      else value.extractLsb' (8 * byte.val) 8 :=
  wordOfBytesByte _ byte

-- Storing a byte inside an initialized word changes that byte of the word only.
theorem WordAt.storeByteInside {memory : ByteMemory} {address : Nat} {value : BitVec 32}
    (word : WordAt memory address value) (offset : Fin 4) (data : BitVec 8) :
    WordAt (storeByte memory (address + offset.val) data) address (replaceByte value offset data) := by
  intro byte
  rw [replaceByteBytes]
  by_cases same : byte = offset
  · subst same
    rw [if_pos rfl]
    exact storeByteSame _ _ _
  · rw [if_neg same, storeByteOutside _ _ _ _ (fun equal => same (Fin.ext (by omega)))]
    exact word byte

-- Storing a halfword inside an initialized word changes that half of the word only.
theorem WordAt.storeHalfInside {memory : ByteMemory} {address : Nat} {value : BitVec 32}
    (word : WordAt memory address value) (offset : Fin 2) (data : BitVec 16) :
    WordAt (storeHalf memory (address + 2 * offset.val) data) address
      (replaceHalf value offset data) := by
  intro byte
  rw [replaceHalfBytes]
  by_cases inside : byte.val / 2 = offset.val
  · rw [if_pos inside]
    have stored := halfAtStore memory (address + 2 * offset.val) data ⟨byte.val % 2, by omega⟩
    rw [show address + 2 * offset.val + byte.val % 2 = address + byte.val by omega] at stored
    exact stored
  · rw [if_neg inside, storeHalfOutside _ _ _ _ (by omega)]
    exact word byte

/-! ## Sail data accesses -/

private theorem fullByte (value : BitVec 8) : value.extractLsb 7 0 = value := by
  simp [BitVec.extractLsb, BitVec.extractLsb']

private theorem fullHalf (value : BitVec 16) : value.extractLsb 15 0 = value := by
  simp [BitVec.extractLsb, BitVec.extractLsb']

-- A byte read needs only the PMA of the region that matches this byte.
set_option maxHeartbeats 1500000 in
theorem readPhysicalByte (state : Machine)
    (address : BitVec 32) (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus) (byte : BitVec 8)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region)
    (readable : region.attributes.readable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state)
    (stored : state.mem[address.toNat]? = some byte) :
    mem_read (.Load .Data) (.Physaddr (address.setWidth 34)) 1 false false false state =
      .ok (.Ok byte) state := by
  have bound : address.toNat < 17179869184 := by
    have := address.isLt
    omega
  have nonMmio : ¬ (address.toNat : Int) + 1 ≤ 0 := by omega
  cases fault : region.attributes.misaligned_fault <;>
    simp [machine, mstatusRead, mprv, loadedRegions, -matching_pma, pmaMatch, readable,
      fault, htifOff, nonMmio, Nat.mod_eq_of_lt bound, stored]

-- A two-byte-aligned halfword read needs only the PMA of the region that matches it.
set_option maxHeartbeats 1500000 in
theorem readPhysicalHalf (state : Machine)
    (address : BitVec 32) (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus) (byte0 byte1 : BitVec 8)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 2 = some region)
    (readable : region.attributes.readable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state)
    (aligned : (2 : Int) ∣ address.toNat)
    (bytes0 : state.mem[address.toNat]? = some byte0)
    (bytes1 : state.mem[address.toNat + 1]? = some byte1) :
    mem_read (.Load .Data) (.Physaddr (address.setWidth 34)) 2 false false false state =
      .ok (.Ok (byte1 ++ byte0)) state := by
  have bound : address.toNat < 17179869184 := by
    have := address.isLt
    omega
  have nonMmio : ¬ (address.toNat : Int) + 2 ≤ 0 := by omega
  cases fault : region.attributes.misaligned_fault <;>
    simp [machine, mstatusRead, mprv, loadedRegions, -matching_pma, pmaMatch, readable,
      fault, aligned, htifOff, nonMmio, Nat.mod_eq_of_lt bound, bytes0, bytes1]

-- A byte access is never misaligned, so it uses one translation and one read.
theorem byteRead (state : Machine)
    (address offset : BitVec 32) (physical : physaddr) (byte : BitVec 8)
    (translation : translateAddr (.Virtaddr address) (.Load .Data) state =
      .ok (.Ok (physical, ())) state)
    (read : mem_read (.Load .Data) physical 1 false false false state =
      .ok (.Ok byte) state) :
    vmem_read_addr (.Virtaddr address) offset 1 (.Load .Data) false false false state =
      .ok (.Ok byte) state := by
  simp [vmem_read_addr, -translateAddr, -mem_read, translation, read]

-- A two-byte-aligned halfword uses one translation and one physical read.
theorem alignedHalfRead (state : Machine)
    (address offset : BitVec 32) (physical : physaddr) (half : BitVec 16)
    (aligned : address.toNat % 2 = 0)
    (translation : translateAddr (.Virtaddr address) (.Load .Data) state =
      .ok (.Ok (physical, ())) state)
    (read : mem_read (.Load .Data) physical 2 false false false state =
      .ok (.Ok half) state) :
    vmem_read_addr (.Virtaddr address) offset 2 (.Load .Data) false false false state =
      .ok (.Ok half) state := by
  have divides : (2 : Int) ∣ address.toNat := by omega
  simp [vmem_read_addr, divides, -translateAddr, -mem_read, translation, read]

theorem readRamByte (state : Machine)
    (address offset : BitVec 32) (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus) (byte : BitVec 8)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region)
    (readable : region.attributes.readable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state)
    (stored : state.mem[address.toNat]? = some byte) :
    vmem_read_addr (.Virtaddr address) offset 1 (.Load .Data) false false false state =
      .ok (.Ok byte) state :=
  byteRead state address offset _ _
    (machineDataTranslation state address status machine mstatusRead mprv)
    (readPhysicalByte state address region regions status byte machine mstatusRead mprv
      loadedRegions pmaMatch readable htifOff stored)

theorem readAlignedRamHalf (state : Machine)
    (address offset : BitVec 32) (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus) (byte0 byte1 : BitVec 8)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 2 = some region)
    (readable : region.attributes.readable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state)
    (aligned : address.toNat % 2 = 0)
    (bytes0 : state.mem[address.toNat]? = some byte0)
    (bytes1 : state.mem[address.toNat + 1]? = some byte1) :
    vmem_read_addr (.Virtaddr address) offset 2 (.Load .Data) false false false state =
      .ok (.Ok (byte1 ++ byte0)) state :=
  alignedHalfRead state address offset _ _ aligned
    (machineDataTranslation state address status machine mstatusRead mprv)
    (readPhysicalHalf state address region regions status byte0 byte1 machine mstatusRead mprv
      loadedRegions pmaMatch readable htifOff (by omega) bytes0 bytes1)

set_option maxHeartbeats 2000000 in
theorem writeRamByte (state : Machine) (address : BitVec 32) (value : BitVec 8)
    (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region)
    (writable : region.attributes.writable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state) :
    vmem_write_addr (.Virtaddr address) 1 value (.Store .Data) false false false state =
      .ok (.Ok true) (setByte state address.toNat value) := by
  have bound := address.isLt
  have physBound : address.toNat < 17179869184 := by omega
  have notNegative : ¬ (address.toNat : Int) < 0 := by omega
  have machineEq : (Privilege.Machine == Privilege.Machine) = true := rfl
  cases fault : region.attributes.misaligned_fault <;>
    simp [vmem_write_addr, ExceptT.run, machineEq, machine, mstatusRead, mprv, translationMode,
      init_ext_ptw, loadedRegions, -matching_pma, pmaMatch, writable, fault, htifOff,
      notNegative, Nat.mod_eq_of_lt physBound, setByte, storeByte, Sail.BitVec.extractLsb, fullByte]

set_option maxHeartbeats 2000000 in
theorem writeAlignedRamHalf (state : Machine) (address : BitVec 32) (value : BitVec 16)
    (region : PMA_Region) (regions : List PMA_Region)
    (status : RegisterType Register.mstatus)
    (machine : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (mstatusRead : Sail.readReg Register.mstatus state = .ok status state)
    (mprv : status.extractLsb 17 17 = 0#1)
    (loadedRegions : Sail.readReg Register.pma_regions state = .ok regions state)
    (pmaMatch : matching_pma regions (.Physaddr (address.setWidth 34)) 2 = some region)
    (writable : region.attributes.writable = true)
    (htifOff : Sail.readReg Register.htif_tohost_base state = .ok none state)
    (aligned : address.toNat % 2 = 0) :
    vmem_write_addr (.Virtaddr address) 2 value (.Store .Data) false false false state =
      .ok (.Ok true) (setHalf state address.toNat value) := by
  have divides : (2 : Int) ∣ address.toNat := by omega
  have bound := address.isLt
  have nonMmio : ¬ (address.toNat : Int) + 2 ≤ 0 := by omega
  have physBound : address.toNat < 17179869184 := by omega
  have machineEq : (Privilege.Machine == Privilege.Machine) = true := rfl
  cases fault : region.attributes.misaligned_fault <;>
    simp [vmem_write_addr, ExceptT.run, machineEq, machine, mstatusRead, mprv, translationMode,
      init_ext_ptw, divides, loadedRegions, -matching_pma, pmaMatch, writable, fault, htifOff,
      nonMmio, Nat.mod_eq_of_lt physBound, setHalf, storeHalf, Sail.BitVec.extractLsb, fullHalf]

/-! ## Execution -/

-- Sail's `extend_value`: unsigned loads zero-extend, signed loads sign-extend.
theorem extendUnsigned {width : Nat} (data : BitVec width) :
    extend_value true data = data.setWidth 32 := by
  simp [extend_value, zero_extend, Sail.BitVec.zeroExtend]

theorem extendSigned {width : Nat} (data : BitVec width) :
    extend_value false data = data.signExtend 32 := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem registerIndex (register : regidx) :
    register = .Regidx (BitVec.ofNat 5 (regidx_to_fin register).val) := by
  cases register
  simp [regidx_to_fin]

-- `isUnsigned` is `true` for `lbu` and `false` for `lb`.
theorem executeByteLoad (state : Machine) (base dest : regidx) (imm : BitVec 12) (isUnsigned : Bool)
    (pc pointer : BitVec 32) (byte : BitVec 8)
    (pcRead : Sail.readReg Register.PC state = .ok pc state)
    (baseRead : read_xreg (regidx_to_fin base) state = .ok pointer state)
    (read : let entered := write_reg_state state Register.nextPC (pc + 4#32)
      vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 1
        (.Load .Data) false false false entered = .ok (.Ok byte) entered) :
    execute_instruction (.LOAD (imm, base, dest, isUnsigned, 1)) state =
      (do
        Sail.writeReg Register.nextPC (pc + 4#32)
        write_xreg (regidx_to_fin dest) (extend_value isUnsigned byte)
        pure (ExecutionResult.Retire_Success ())) state := by
  have sourceNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin base) baseRead reg_of_fin_neq_nextPC
  dsimp only at read
  simp [execute_instruction, pcRead, writeReg_state_success, execute, execute_LOAD, vmem_read,
    rX_read_xreg_equiv _ base _ (registerIndex base),
    wX_write_xreg_equiv _ _ dest _ (registerIndex dest)]
  simp [sourceNext, read]

-- `isUnsigned` is `true` for `lhu` and `false` for `lh`.
theorem executeHalfLoad (state : Machine) (base dest : regidx) (imm : BitVec 12) (isUnsigned : Bool)
    (pc pointer : BitVec 32) (half : BitVec 16)
    (pcRead : Sail.readReg Register.PC state = .ok pc state)
    (baseRead : read_xreg (regidx_to_fin base) state = .ok pointer state)
    (read : let entered := write_reg_state state Register.nextPC (pc + 4#32)
      vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 2
        (.Load .Data) false false false entered = .ok (.Ok half) entered) :
    execute_instruction (.LOAD (imm, base, dest, isUnsigned, 2)) state =
      (do
        Sail.writeReg Register.nextPC (pc + 4#32)
        write_xreg (regidx_to_fin dest) (extend_value isUnsigned half)
        pure (ExecutionResult.Retire_Success ())) state := by
  have sourceNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin base) baseRead reg_of_fin_neq_nextPC
  dsimp only at read
  simp [execute_instruction, pcRead, writeReg_state_success, execute, execute_LOAD, vmem_read,
    rX_read_xreg_equiv _ base _ (registerIndex base),
    wX_write_xreg_equiv _ _ dest _ (registerIndex dest)]
  simp [sourceNext, read]

private theorem lowByte (value : BitVec 32) : value.extractLsb 7 0 = value.setWidth 8 := by
  ext index bound
  simp [BitVec.extractLsb]

private theorem lowHalf (value : BitVec 32) : value.extractLsb 15 0 = value.setWidth 16 := by
  ext index bound
  simp [BitVec.extractLsb]

-- `sb` stores the low byte of the source register.
theorem executeByteStore (state : Machine) (base source : regidx) (imm : BitVec 12)
    (pc pointer value : BitVec 32)
    (pcRead : Sail.readReg Register.PC state = .ok pc state)
    (baseRead : read_xreg (regidx_to_fin base) state = .ok pointer state)
    (sourceRead : read_xreg (regidx_to_fin source) state = .ok value state)
    (write : let entered := write_reg_state state Register.nextPC (pc + 4#32)
      vmem_write_addr (.Virtaddr (pointer + imm.signExtend 32)) 1 (value.setWidth 8)
        (.Store .Data) false false false entered =
        .ok (.Ok true) (setByte entered (pointer + imm.signExtend 32).toNat (value.setWidth 8))) :
    execute_instruction (.STORE (imm, source, base, 1)) state = .ok (.Retire_Success ())
      (setByte (write_reg_state state Register.nextPC (pc + 4#32))
        (pointer + imm.signExtend 32).toNat (value.setWidth 8)) := by
  have baseNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin base) baseRead reg_of_fin_neq_nextPC
  have sourceNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin source) sourceRead reg_of_fin_neq_nextPC
  dsimp only at write
  rw [← lowByte] at write
  simp [execute_instruction, pcRead, writeReg_state_success, execute, execute_STORE, vmem_write,
    rX_read_xreg_equiv _ base _ (registerIndex base),
    rX_read_xreg_equiv _ source _ (registerIndex source)]
  simp [baseNext, sourceNext, write]
  rw [lowByte]

-- `sh` stores the low halfword of the source register.
theorem executeHalfStore (state : Machine) (base source : regidx) (imm : BitVec 12)
    (pc pointer value : BitVec 32)
    (pcRead : Sail.readReg Register.PC state = .ok pc state)
    (baseRead : read_xreg (regidx_to_fin base) state = .ok pointer state)
    (sourceRead : read_xreg (regidx_to_fin source) state = .ok value state)
    (write : let entered := write_reg_state state Register.nextPC (pc + 4#32)
      vmem_write_addr (.Virtaddr (pointer + imm.signExtend 32)) 2 (value.setWidth 16)
        (.Store .Data) false false false entered =
        .ok (.Ok true) (setHalf entered (pointer + imm.signExtend 32).toNat (value.setWidth 16))) :
    execute_instruction (.STORE (imm, source, base, 2)) state = .ok (.Retire_Success ())
      (setHalf (write_reg_state state Register.nextPC (pc + 4#32))
        (pointer + imm.signExtend 32).toNat (value.setWidth 16)) := by
  have baseNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin base) baseRead reg_of_fin_neq_nextPC
  have sourceNext := read_xreg_write_other_reg_state (write_val := pc + 4#32)
    (regidx_to_fin source) sourceRead reg_of_fin_neq_nextPC
  dsimp only at write
  rw [← lowHalf] at write
  simp [execute_instruction, pcRead, writeReg_state_success, execute, execute_STORE, vmem_write,
    rX_read_xreg_equiv _ base _ (registerIndex base),
    rX_read_xreg_equiv _ source _ (registerIndex source)]
  simp [baseNext, sourceNext, write]
  rw [lowHalf]

/-! ## Snapshots -/

theorem syncSetByte {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine)
    (state : S) (address : Nat) (value : BitVec 8) :
    setByte (sync base frame state) address value = sync base (setByte frame address value) state := by
  show { sync base frame state with mem := storeByte (sync base frame state).mem address value } = _
  rw [syncMem]
  exact syncWithMem _ _ _ _

theorem syncSetHalf {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine)
    (state : S) (address : Nat) (value : BitVec 16) :
    setHalf (sync base frame state) address value = sync base (setHalf frame address value) state := by
  show { sync base frame state with mem := storeHalf (sync base frame state).mem address value } = _
  rw [syncMem]
  exact syncWithMem _ _ _ _

/-! ## RAM accesses from `MachineState` -/

section Ram

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine}

private theorem joinHalf (value : BitVec 16) :
    BitVec.append (value.extractLsb' 8 8) (value.extractLsb' 0 8) = value :=
  BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 8) (x := value)

theorem MachineState.loadByte (machine : MachineState frame) (state : S)
    (next offset address : BitVec 32) (byte : BitVec 8) (regions : List PMA_Region)
    (region : PMA_Region)
    (regionsRead : Sail.readReg Register.pma_regions frame = .ok regions frame)
    (matched : matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region)
    (readable : region.attributes.readable = true)
    (stored : frame.mem[address.toNat]? = some byte) :
    let entered := write_reg_state (sync base frame state) Register.nextPC next
    vmem_read_addr (.Virtaddr address) offset 1 (.Load .Data) false false false entered =
      .ok (.Ok byte) entered := by
  dsimp only
  have synced := machine.atSync base state
  obtain ⟨status, statusRead, mprv⟩ := synced.status
  exact readRamByte (write_reg_state (sync base frame state) Register.nextPC next)
    address offset region regions status byte
    (readReg_of_write_other_reg_state synced.privilege (by decide))
    (readReg_of_write_other_reg_state statusRead (by decide)) mprv
    (readReg_of_write_other_reg_state (Platform.systemRead state (by decide) (by decide) (by decide)
      regionsRead) (by decide))
    matched readable (readReg_of_write_other_reg_state synced.htif (by decide))
    (by simpa using stored)

theorem MachineState.loadHalf (machine : MachineState frame) (state : S)
    (next offset address : BitVec 32) (value : BitVec 16) (regions : List PMA_Region)
    (region : PMA_Region)
    (regionsRead : Sail.readReg Register.pma_regions frame = .ok regions frame)
    (matched : matching_pma regions (.Physaddr (address.setWidth 34)) 2 = some region)
    (readable : region.attributes.readable = true) (aligned : address.toNat % 2 = 0)
    (half : HalfAt frame.mem address.toNat value) :
    let entered := write_reg_state (sync base frame state) Register.nextPC next
    vmem_read_addr (.Virtaddr address) offset 2 (.Load .Data) false false false entered =
      .ok (.Ok value) entered := by
  dsimp only
  have synced := machine.atSync base state
  obtain ⟨status, statusRead, mprv⟩ := synced.status
  have read := readAlignedRamHalf (write_reg_state (sync base frame state) Register.nextPC next)
    address offset region regions status (value.extractLsb' 0 8) (value.extractLsb' 8 8)
    (readReg_of_write_other_reg_state synced.privilege (by decide))
    (readReg_of_write_other_reg_state statusRead (by decide)) mprv
    (readReg_of_write_other_reg_state (Platform.systemRead state (by decide) (by decide) (by decide)
      regionsRead) (by decide))
    matched readable (readReg_of_write_other_reg_state synced.htif (by decide)) aligned
    (by simpa using half 0) (by simpa using half 1)
  exact read.trans (congrArg (fun half => EStateM.Result.ok (Sail.Ok half)
    (write_reg_state (sync base frame state) Register.nextPC next)) (joinHalf value))

theorem MachineState.storeByte (machine : MachineState frame) (state : S)
    (next address : BitVec 32) (value : BitVec 8) (regions : List PMA_Region) (region : PMA_Region)
    (regionsRead : Sail.readReg Register.pma_regions frame = .ok regions frame)
    (matched : matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region)
    (writable : region.attributes.writable = true) :
    let entered := write_reg_state (sync base frame state) Register.nextPC next
    vmem_write_addr (.Virtaddr address) 1 value (.Store .Data) false false false entered =
      .ok (.Ok true) (setByte entered address.toNat value) := by
  dsimp only
  have synced := machine.atSync base state
  obtain ⟨status, statusRead, mprv⟩ := synced.status
  exact writeRamByte (write_reg_state (sync base frame state) Register.nextPC next)
    address value region regions status
    (readReg_of_write_other_reg_state synced.privilege (by decide))
    (readReg_of_write_other_reg_state statusRead (by decide)) mprv
    (readReg_of_write_other_reg_state (Platform.systemRead state (by decide) (by decide) (by decide)
      regionsRead) (by decide))
    matched writable (readReg_of_write_other_reg_state synced.htif (by decide))

theorem MachineState.storeHalf (machine : MachineState frame) (state : S)
    (next address : BitVec 32) (value : BitVec 16) (regions : List PMA_Region) (region : PMA_Region)
    (regionsRead : Sail.readReg Register.pma_regions frame = .ok regions frame)
    (matched : matching_pma regions (.Physaddr (address.setWidth 34)) 2 = some region)
    (writable : region.attributes.writable = true) (aligned : address.toNat % 2 = 0) :
    let entered := write_reg_state (sync base frame state) Register.nextPC next
    vmem_write_addr (.Virtaddr address) 2 value (.Store .Data) false false false entered =
      .ok (.Ok true) (setHalf entered address.toNat value) := by
  dsimp only
  have synced := machine.atSync base state
  obtain ⟨status, statusRead, mprv⟩ := synced.status
  exact writeAlignedRamHalf (write_reg_state (sync base frame state) Register.nextPC next)
    address value region regions status
    (readReg_of_write_other_reg_state synced.privilege (by decide))
    (readReg_of_write_other_reg_state statusRead (by decide)) mprv
    (readReg_of_write_other_reg_state (Platform.systemRead state (by decide) (by decide) (by decide)
      regionsRead) (by decide))
    matched writable (readReg_of_write_other_reg_state synced.htif (by decide)) aligned

end Ram

/-! ## Steps -/

namespace Step

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine} {state next : S}
  {word : BitVec 32}

private theorem byteLoad {source dest : regidx} {imm : BitVec 12} {isUnsigned : Bool}
    {pointer : BitVec 32} {byte : BitVec 8}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, isUnsigned, 1)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 1
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok byte)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (extend_value isUnsigned byte)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := executeByteLoad _ source dest imm isUnsigned _ pointer byte (syncReadPC state)
    sourceRead read
  refine retire fetched decoded ?_ member writes
  simpa [writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

private theorem halfLoad {source dest : regidx} {imm : BitVec 12} {isUnsigned : Bool}
    {pointer : BitVec 32} {half : BitVec 16}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, isUnsigned, 2)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 2
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok half)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (extend_value isUnsigned half)) :
    step (sync base frame state) = some (sync base frame next) := by
  have effect := executeHalfLoad _ source dest imm isUnsigned _ pointer half (syncReadPC state)
    sourceRead read
  refine retire fetched decoded ?_ member writes
  simpa [writeReg_state_success, write_xreg, writeX, nonzeroIndex member] using effect

-- `lb` writes the sign extension of the loaded byte. `MachineState.loadByte`
-- supplies the read premise.
theorem lb {source dest : regidx} {imm : BitVec 12} {pointer : BitVec 32} {byte : BitVec 8}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, false, 1)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 1
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok byte)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (byte.signExtend 32)) :
    step (sync base frame state) = some (sync base frame next) :=
  byteLoad fetched decoded sourceRead read member (by rw [extendSigned]; exact writes)

-- `lbu` writes the zero extension of the loaded byte.
theorem lbu {source dest : regidx} {imm : BitVec 12} {pointer : BitVec 32} {byte : BitVec 8}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, true, 1)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 1
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok byte)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (byte.setWidth 32)) :
    step (sync base frame state) = some (sync base frame next) :=
  byteLoad fetched decoded sourceRead read member (by rw [extendUnsigned]; exact writes)

-- `lh` writes the sign extension of the loaded halfword. `MachineState.loadHalf`
-- supplies the read premise for a two-byte-aligned address.
theorem lh {source dest : regidx} {imm : BitVec 12} {pointer : BitVec 32} {half : BitVec 16}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, false, 2)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 2
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok half)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (half.signExtend 32)) :
    step (sync base frame state) = some (sync base frame next) :=
  halfLoad fetched decoded sourceRead read member (by rw [extendSigned]; exact writes)

-- `lhu` writes the zero extension of the loaded halfword.
theorem lhu {source dest : regidx} {imm : BitVec 12} {pointer : BitVec 32} {half : BitVec 16}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.LOAD (imm, source, dest, true, 2)) (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok pointer (sync base frame state))
    (read : vmem_read_addr (.Virtaddr (pointer + imm.signExtend 32)) (imm.signExtend 32) 2
      (.Load .Data) false false false
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)) =
      .ok (.Ok half)
        (write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)))
    (member : regidx_to_fin dest ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dest) (half.setWidth 32)) :
    step (sync base frame state) = some (sync base frame next) :=
  halfLoad fetched decoded sourceRead read member (by rw [extendUnsigned]; exact writes)

-- `sb` stores the low byte of `source` and changes memory only at that byte.
-- `MachineState.storeByte` supplies the write premise.
theorem sb {pointer value : BitVec 32} {address source : regidx} {imm : BitVec 12}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.STORE (imm, source, address, 1)) (sync base frame state))
    (addressRead : read_xreg (regidx_to_fin address) (sync base frame state) =
      .ok pointer (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok value (sync base frame state))
    (write : let entered := write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)
      vmem_write_addr (.Virtaddr (pointer + imm.signExtend 32)) 1 (value.setWidth 8)
        (.Store .Data) false false false entered =
          .ok (.Ok true) (setByte entered (pointer + imm.signExtend 32).toNat (value.setWidth 8)))
    (advances : Jumps state next (RegisterView.pc state + 4#32)) :
    step (sync base frame state) =
      some (sync base (setByte frame (pointer + imm.signExtend 32).toNat (value.setWidth 8)) next) := by
  have effect := executeByteStore _ address source imm _ pointer value (syncReadPC state)
    addressRead sourceRead write
  refine (stepOfEffects _ _ _ _ (base + RegisterView.pc state + 4#32)
    fetched decoded effect ?_).trans ?_
  · exact readReg_succ.mpr (writeReg_get_same _)
  · rw [BitVec.add_assoc, ← advances.1]
    have committed := syncSetPC (base := base) (frame := frame) state next advances.2
    exact congrArg some ((congrArg (fun retired =>
      setByte retired (pointer + imm.signExtend 32).toNat (value.setWidth 8)) committed).trans
        (syncSetByte _ _ _ _ _))

-- `sh` stores the low halfword of `source` and changes memory only at those
-- two bytes. `MachineState.storeHalf` supplies the write premise for a
-- two-byte-aligned address.
theorem sh {pointer value : BitVec 32} {address source : regidx} {imm : BitVec 12}
    (fetched : fetch () (sync base frame state) = .ok (.F_Base word) (sync base frame state))
    (decoded : ext_decode word (sync base frame state) =
      .ok (.STORE (imm, source, address, 2)) (sync base frame state))
    (addressRead : read_xreg (regidx_to_fin address) (sync base frame state) =
      .ok pointer (sync base frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync base frame state) =
      .ok value (sync base frame state))
    (write : let entered := write_reg_state (sync base frame state) Register.nextPC (base + RegisterView.pc state + 4#32)
      vmem_write_addr (.Virtaddr (pointer + imm.signExtend 32)) 2 (value.setWidth 16)
        (.Store .Data) false false false entered =
          .ok (.Ok true) (setHalf entered (pointer + imm.signExtend 32).toNat (value.setWidth 16)))
    (advances : Jumps state next (RegisterView.pc state + 4#32)) :
    step (sync base frame state) =
      some (sync base (setHalf frame (pointer + imm.signExtend 32).toNat (value.setWidth 16)) next) := by
  have effect := executeHalfStore _ address source imm _ pointer value (syncReadPC state)
    addressRead sourceRead write
  refine (stepOfEffects _ _ _ _ (base + RegisterView.pc state + 4#32)
    fetched decoded effect ?_).trans ?_
  · exact readReg_succ.mpr (writeReg_get_same _)
  · rw [BitVec.add_assoc, ← advances.1]
    have committed := syncSetPC (base := base) (frame := frame) state next advances.2
    exact congrArg some ((congrArg (fun retired =>
      setHalf retired (pointer + imm.signExtend 32).toNat (value.setWidth 16)) committed).trans
        (syncSetHalf _ _ _ _ _))

end Step

end Riscfree.RV32
