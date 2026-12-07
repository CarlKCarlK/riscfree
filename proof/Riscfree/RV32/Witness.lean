import Riscfree.RV32.Model

/-!
# Witness machines for nonvacuity proofs

Every conditional theorem needs a machine-checked nonvacuity proof: concrete
states that satisfy all its premises at once. `machine code data arguments`
is such a state for a routine called with the C calling convention:

* the routine's instruction words at `codeBase` (`0x1000`), fetchable;
* the data words `data` (byte address, word), for routines that read memory;
* `PC` and Sail's `nextPC` at `codeBase`, and `ra` holding `returnTo`
  (`0x2000`);
* machine mode, `MPRV` clear, landing pads and the host interface disabled,
  and `misa` with the I and M extensions;
* one PMA region that covers the address space;
* each `arguments` entry written to its register (for example `a0`).

`mode`, `image`, `pcRead`, `nextPCRead`, `argumentRead`, `dataWord`, and
`ramWord` prove the premises a routine's specification states about such a
machine. `ramWord` gives the form of `Platform`'s RAM premise.
-/

namespace Riscfree.RV32.Witness

open LeanRV32D LeanRV32D.Functions RV32IM

def codeBase : BitVec 32 := 0x1000
def returnTo : BitVec 32 := 0x2000
-- RV32 (`MXL = 1`) with the I and M extensions.
def misaValue : BitVec 32 := 0x40001100

abbrev Registers := Std.ExtDHashMap Register RegisterType

-- A register and the value a witness machine gives it.
abbrev Assignment := (key : Register) × RegisterType key

-- The registers that `system` sets; arguments must not assign them.
def systemKeys : List Register :=
  [.x1, .PC, .nextPC, .cur_privilege, .misa, .mseccfg, .mstatus, .htif_tohost_base, .pma_regions]

def system (entry : BitVec 32 := codeBase) : Registers :=
  ((((((((((∅ : Registers).insert Register.x1 returnTo).insert Register.PC entry).insert
    Register.nextPC entry).insert Register.cur_privilege Privilege.Machine).insert
    Register.misa misaValue).insert Register.mseccfg (0 : BitVec 64)).insert
    Register.mstatus (0 : BitVec 64)).insert Register.htif_tohost_base none).insert
    Register.pma_regions [wholeSpaceRegion])

def registers (arguments : List Assignment) (entry : BitVec 32 := codeBase) : Registers :=
  arguments.foldl (fun map entry => map.insert entry.1 entry.2) (system entry)

-- The word at word index `index`: the code at `codeBase`, else the first data
-- entry for that word, else zero.
def contents (code : List (BitVec 32 × instruction)) (data : List (Nat × BitVec 32))
    (index : Nat) (entry : BitVec 32 := codeBase) : BitVec 32 :=
  if entry.toNat / 4 ≤ index ∧ index < entry.toNat / 4 + code.length then
    (code[index - entry.toNat / 4]?.map Prod.fst).getD 0
  else ((data.find? fun entry => entry.1 / 4 = index).map Prod.snd).getD 0

def keys (code : List (BitVec 32 × instruction)) (data : List (Nat × BitVec 32))
    (entry : BitVec 32 := codeBase) : List Nat :=
  List.range' entry.toNat (4 * code.length) ++ data.flatMap fun entry => List.range' entry.1 4

def machine (code : List (BitVec 32 × instruction)) (data : List (Nat × BitVec 32))
    (arguments : List Assignment) (entry : BitVec 32 := codeBase) : Machine :=
  { (default : Machine) with
    regs := registers arguments entry
    mem := wordMemory (keys code data entry) (fun index => contents code data index entry) }

/-! ## Registers -/

private theorem foldGetOutside (arguments : List Assignment) (start : Registers) (key : Register)
    (outside : ∀ entry ∈ arguments, entry.1 ≠ key) :
    (arguments.foldl (fun map entry => map.insert entry.1 entry.2) start).get? key = start.get? key := by
  induction arguments generalizing start with
  | nil => rfl
  | cons head rest previous =>
    simp only [List.mem_cons, forall_eq_or_imp] at outside
    rw [List.foldl_cons, previous _ outside.2, Std.ExtDHashMap.get?_insert]
    simp [outside.1]

private theorem foldGetLast (arguments : List Assignment) (start : Registers) (entry : Assignment)
    (later : ∀ other ∈ arguments, other.1 ≠ entry.1) :
    ((entry :: arguments).foldl (fun map entry => map.insert entry.1 entry.2) start).get? entry.1 =
      some entry.2 := by
  rw [List.foldl_cons, foldGetOutside _ _ _ later, Std.ExtDHashMap.get?_insert_self]

theorem registersOutside (arguments : List Assignment) (key : Register)
    (outside : ∀ entry ∈ arguments, entry.1 ≠ key) (base : BitVec 32 := codeBase) :
    (registers arguments base).get? key = (system base).get? key :=
  foldGetOutside arguments (system base) key outside

-- An argument whose register no later argument assigns holds its value.
theorem argumentRead (before after : List Assignment) (entry : Assignment)
    (later : ∀ other ∈ after, other.1 ≠ entry.1) (code : List (BitVec 32 × instruction))
    (data : List (Nat × BitVec 32)) (base : BitVec 32 := codeBase) :
    (machine code data (before ++ entry :: after) base).regs.get? entry.1 = some entry.2 := by
  change (registers (before ++ entry :: after) base).get? entry.1 = some entry.2
  rw [registers, List.foldl_append]
  exact foldGetLast after _ entry later

section System

variable {base : BitVec 32} {arguments : List Assignment} (code : List (BitVec 32 × instruction))
  (data : List (Nat × BitVec 32))

-- Arguments that leave the system registers alone.
abbrev Valid (arguments : List Assignment) : Prop := ∀ entry ∈ arguments, entry.1 ∉ systemKeys

theorem systemRead (valid : Valid arguments) {key : Register} (system : key ∈ systemKeys)
    {value : RegisterType key} (stored : (Witness.system base).get? key = some value) :
    Sail.readReg key (machine code data arguments base) = .ok value (machine code data arguments base) := by
  apply readReg_succ.mpr
  change (registers arguments base).get? key = some value
  rw [registersOutside arguments key (fun entry member same => valid entry member (same ▸ system)) base]
  exact stored

theorem pcRead (valid : Valid arguments) :
    (machine code data arguments base).regs.get? Register.PC = some base :=
  readReg_succ.mp (systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert]))

theorem nextPCRead (valid : Valid arguments) :
    (machine code data arguments base).regs.get? Register.nextPC = some base :=
  readReg_succ.mp (systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert]))

theorem mode (valid : Valid arguments) : MachineMode (machine code data arguments base) returnTo := by
  have configRead : Sail.readReg Register.mseccfg (machine code data arguments base) =
      .ok 0 (machine code data arguments base) :=
    systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert])
  exact {
    privilege := systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert])
    misa := ⟨misaValue, systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert])⟩
    mseccfg := ⟨0, configRead⟩
    landingPad := by
      simp [get_xLPE, configRead]
      decide
    status := ⟨0, systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert]),
      by decide⟩
    htif := systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert])
    returnLow := by decide
    returnNext := by decide
    ra := systemRead code data valid (by decide) (by simp [system, Std.ExtDHashMap.get?_insert]) }

end System

/-! ## Memory -/

theorem image {base : BitVec 32} {arguments : List Assignment} (code : List (BitVec 32 × instruction))
    (data : List (Nat × BitVec 32)) (valid : Valid arguments)
    (fits : base.toNat + 4 * code.length ≤ 2 ^ 32)
    (aligned : base.toNat % 4 = 0 := by decide) :
    CodeImage code base (machine code data arguments base) := by
  have regions : Sail.readReg Register.pma_regions (machine code data arguments base) =
      .ok [wholeSpaceRegion] (machine code data arguments base) :=
    systemRead code data valid (by decide) (by simp [system])
  refine ⟨fits, aligned, ⟨[wholeSpaceRegion], regions, fun index bound => ?_⟩, ?_⟩
  · have address : (base + BitVec.ofNat 32 (index * 4)).toNat = base.toNat + index * 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index * 4 < 2 ^ 32)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨wholeSpaceExecutable _ (by omega), wholeSpaceExecutable _ ?_⟩
    rw [BitVec.toNat_add, address]
    simp
    omega
  · intro index bound
    have word := wordMemoryWord (keys code data base) (fun index => contents code data index base) (base.toNat + index * 4)
      (by omega)
      (fun byte small => by
        simp only [keys, List.mem_append, List.mem_range'_1]
        exact Or.inl ⟨by omega, by omega⟩)
    have selected : contents code data ((base.toNat + index * 4) / 4) base = code[index].1 := by
      rw [contents, if_pos (by omega)]
      rw [show (base.toNat + index * 4) / 4 - base.toNat / 4 = index by omega,
        List.getElem?_eq_getElem bound]
      rfl
    simp only [selected] at word
    exact word

-- A data word outside the code, word-aligned, and listed first for its index.
theorem dataWord {base : BitVec 32} {arguments : List Assignment} (code : List (BitVec 32 × instruction))
    (data : List (Nat × BitVec 32)) (address : Nat) (value : BitVec 32)
    (aligned : address % 4 = 0)
    (outside : address + 4 ≤ base.toNat ∨ base.toNat + 4 * code.length ≤ address)
    (first : data.find? (fun entry => entry.1 / 4 = address / 4) = some (address, value)) :
    WordAt (machine code data arguments base).mem address value := by
  have member : (address, value) ∈ data := List.mem_of_find?_eq_some first
  have word := wordMemoryWord (keys code data base) (fun index => contents code data index base) address aligned
    (fun byte small => by
      simp only [keys, List.mem_append, List.mem_flatMap, List.mem_range'_1]
      exact Or.inr ⟨(address, value), member, by omega, by simp; omega⟩)
  have selected : contents code data (address / 4) base = value := by
    rw [contents, if_neg (by omega), first]
    rfl
  simp only [selected] at word
  exact word

-- A data word in the form of `Platform`'s RAM premise: readable, aligned, and
-- held little-endian in the four bytes at its address.
theorem ramWord {base : BitVec 32} {arguments : List Assignment} (code : List (BitVec 32 × instruction))
    (data : List (Nat × BitVec 32)) (valid : Valid arguments) (address value : BitVec 32)
    (aligned : address.toNat % 4 = 0) (fits : address.toNat + 4 ≤ 2 ^ 32)
    (outside : address.toNat + 4 ≤ base.toNat ∨ base.toNat + 4 * code.length ≤ address.toNat)
    (first : data.find? (fun entry => entry.1 / 4 = address.toNat / 4) = some (address.toNat, value)) :
    ∃ regions region byte0 byte1 byte2 byte3,
      Sail.readReg Register.pma_regions (machine code data arguments base) =
        .ok regions (machine code data arguments base) ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
      region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
      (machine code data arguments base).mem[address.toNat]? = some byte0 ∧
      (machine code data arguments base).mem[address.toNat + 1]? = some byte1 ∧
      (machine code data arguments base).mem[address.toNat + 2]? = some byte2 ∧
      (machine code data arguments base).mem[address.toNat + 3]? = some byte3 ∧
      value = byte3 ++ byte2 ++ byte1 ++ byte0 := by
  have word := dataWord (base := base) (arguments := arguments) code data address.toNat value aligned outside first
  have combined : BitVec.append (BitVec.append (BitVec.append (value.extractLsb' 24 8)
      (value.extractLsb' 16 8)) (value.extractLsb' 8 8)) (value.extractLsb' 0 8) = value := by
    have high := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := value) (start₁ := 16)
      (start₂ := 24) (len₁ := 8) (len₂ := 8) rfl
    have middle := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := value) (start₁ := 8)
      (start₂ := 16) (len₁ := 8) (len₂ := 16) rfl
    exact (congrArg (fun first => BitVec.append (BitVec.append first (value.extractLsb' 8 8))
      (value.extractLsb' 0 8)) high).trans
        ((congrArg (fun first => BitVec.append first (value.extractLsb' 0 8)) middle).trans
          (BitVec.extractLsb'_append_extractLsb' (w := 24) (len := 8) (x := value)))
  exact ⟨[wholeSpaceRegion], wholeSpaceRegion, value.extractLsb' 0 8, value.extractLsb' 8 8,
    value.extractLsb' 16 8, value.extractLsb' 24 8,
    systemRead code data valid (by decide) (by simp [system]),
    wholeSpaceMatches address 4 (by decide) fits, rfl, aligned, word 0, word 1, word 2, word 3,
    combined.symm⟩

end Riscfree.RV32.Witness
