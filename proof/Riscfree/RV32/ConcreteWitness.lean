import Riscfree.RV32.ConcreteContract

/-! Construct admissible callers for concrete counterexamples to a fixed ELF. -/

namespace Riscfree.RV32.Concrete
open LeanRV32D LeanRV32D.Functions RV32IM

private def stackRange (initial : Initial) (stackBytes : Nat) : ByteRange :=
  ⟨initial.stackTop.toNat - stackBytes, stackBytes⟩

private def textRange (text : LinkedImage) : ByteRange :=
  ⟨text.base.toNat, 4 * text.code.length⟩

private def disjoint (first second : ByteRange) : Bool :=
  decide (first.size = 0 ∨ second.size = 0 ∨
    first.start + first.size ≤ second.start ∨ second.start + second.size ≤ first.start)

private theorem disjoint_iff {first second : ByteRange} :
    disjoint first second = true ↔ first.disjoint second := by
  simp [disjoint, ByteRange.disjoint]

/-- Finite layout checks for the existing `MachineEntry` premises. -/
structure Initial.Layout (initial : Initial) (stackBytes : Nat) (regions : List CallerRegion) : Prop where
  valid : initial.valid = true
  returnLow : initial.resume &&& 0xfffffffe = initial.resume
  returnNext : initial.resume[1] = false
  stackAligned : initial.stackTop.toNat % 16 = 0
  stackFits : stackBytes ≤ initial.stackTop.toNat
  textDisjoint : (initial.image.program.images initial.image.entry).Pairwise fun first second =>
    first.base.toNat + 4 * first.code.length ≤ second.base.toNat ∨
      second.base.toNat + 4 * second.code.length ≤ first.base.toNat
  textLayout : (initial.image.program.images initial.image.entry).all (fun text =>
    decide (text.base.toNat % 4 = 0 ∧ text.base.toNat + 4 * text.code.length ≤ 2 ^ 32 ∧
      (initial.resume.toNat < text.base.toNat ∨ text.base.toNat + 4 * text.code.length ≤ initial.resume.toNat)) &&
      disjoint (textRange text) (stackRange initial stackBytes)) = true
  stackOwned : initial.image.reserved.all (fun reserved => disjoint reserved (stackRange initial stackBytes)) = true
  callerOwned : regions.all (fun region =>
    decide (region.range.start + region.range.size ≤ 2 ^ 32) &&
      disjoint region.range (stackRange initial stackBytes) &&
      (!region.write || initial.image.reserved.all (fun reserved => disjoint reserved region.range))) = true
  allocations : regions.all (fun region =>
      !region.owned || initial.image.reserved.all (fun reserved => disjoint reserved region.range)) = true
  allocationsSeparate :
    ((regions.filter (·.owned)).map (·.range)).Pairwise fun first second => disjoint first second = true

/-- Discharge the finite layout checks of a concrete caller. Each field can
also be proved directly for witnesses with symbolic parts. -/
macro "concrete_layout" : tactic => `(tactic| constructor <;> decide +kernel)

private theorem textLoaded {initial : Initial} (valid : initial.valid = true)
    {text : LinkedImage} (member : text ∈ initial.image.program.images initial.image.entry)
    (aligned : text.base.toNat % 4 = 0) (fits : text.base.toNat + 4 * text.code.length ≤ 2 ^ 32) :
    text.loaded initial.frame := by
  refine ⟨fits, aligned, ⟨[wholeSpaceRegion], initial.system.regions, ?_⟩, ?_⟩
  · intro index bound
    have address : (text.base + BitVec.ofNat 32 (index * 4)).toNat = text.base.toNat + index * 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index * 4 < 2 ^ 32)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨wholeSpaceExecutable _ (by omega), wholeSpaceExecutable _ ?_⟩
    rw [BitVec.toNat_add, address]
    simp
    omega
  · intro index bound
    apply initial.wordAt valid
    simp only [Initial.blocks, List.mem_append]
    refine Or.inl (Or.inl (List.mem_flatMap.mpr ⟨text, member, ?_⟩))
    have stored := MemoryBlock.wordMember text.base.toNat (text.code.map Prod.fst) index (by simpa using bound)
    rwa [List.getElem_map] at stored

private theorem constantLoaded {initial : Initial} (valid : initial.valid = true)
    {pool : ConstantData} (member : pool ∈ initial.image.constants) :
    pool.Loaded initial.machine := by
  let block : MemoryBlock :=
    ⟨pool.address, pool.bytes.map fun byte => BitVec.ofNat 8 byte.toNat⟩
  have listed : block ∈ initial.blocks := by
    simp only [Initial.blocks, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨pool, by simpa using member, rfl⟩))
  have fits : pool.address + pool.bytes.length ≤ 2 ^ 32 := by
    simpa [block] using initial.blockFits valid listed
  refine ⟨fits, ?_, ?_⟩
  · intro index value selected
    simpa only [Initial.machine, syncMem] using initial.blockByte valid listed
      (index := index) (value := BitVec.ofNat 8 value.toNat) (by simp [block, selected])
  · intro address width supported _ inside
    have widthFits : width ≤ 4 := by simp at supported; omega
    have upper := inside.2.2
    have positive := inside.1
    change address + width ≤ pool.address + pool.bytes.length at upper
    have logical : (BitVec.ofNat 32 address).toNat = address :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
    have physical : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, logical, BitVec.toNat_ofNat]
    refine ⟨[wholeSpaceRegion], wholeSpaceRegion, initial.system.pmaAt _, ?_, rfl⟩
    rw [← physical]
    exact wholeSpaceMatches (BitVec.ofNat 32 address) width widthFits (by rw [logical]; omega)

/-- The concrete machine maps the whole address space readable and writable,
so every representable range is valid memory. -/
private theorem wholeSpaceAccessible (initial : Initial) {range : ByteRange}
    (fits : range.start + range.size ≤ 2 ^ 32) : range.Accessible initial.machine := by
  intro address width supported _ inside
  have widthFits : width ≤ 4 := by simp at supported; omega
  have upper := inside.2.2
  have positive := inside.1
  have logical : (BitVec.ofNat 32 address).toNat = address :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have physical : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, logical, BitVec.toNat_ofNat]
  refine ⟨[wholeSpaceRegion], wholeSpaceRegion, initial.system.pmaAt _, ?_, rfl, rfl⟩
  rw [← physical]
  exact wholeSpaceMatches (BitVec.ofNat 32 address) width widthFits (by rw [logical]; omega)

theorem Initial.machineEntry {initial : Initial} {stackBytes : Nat} {regions : List CallerRegion}
    (layout : initial.Layout stackBytes regions) :
    MachineEntry initial.image initial.resume initial.stackTop stackBytes regions initial.machine := by
  have textChecks := List.all_eq_true.mp layout.textLayout
  refine ⟨?_, ⟨Witness.misaValue, initial.system.misaAt _, by decide⟩,
    fun _ member => constantLoaded layout.valid member, ?_, ?_, ?_, ?_⟩
  · apply initial.system.callEntry initial.snapshot initial.image.program stackBytes
    · intro text member
      have checked := of_decide_eq_true (Bool.and_eq_true_iff.mp (textChecks text member)).1
      exact textLoaded layout.valid member checked.1 checked.2.1
    · exact layout.textDisjoint
    · rintro ⟨text, member, lower, upper⟩
      change text.base.toNat ≤ initial.resume.toNat at lower
      change initial.resume.toNat < text.base.toNat + 4 * text.code.length at upper
      have checked := of_decide_eq_true (Bool.and_eq_true_iff.mp (textChecks text member)).1
      rcases checked.2.2 with outside | outside <;> omega
    · exact layout.stackAligned
    · exact layout.stackFits
    · rintro address ⟨text, member, lower, upper⟩ inside
      have separated := disjoint_iff.mp (Bool.and_eq_true_iff.mp (textChecks text member)).2
      have stackLower := inside.2.1
      have stackUpper := inside.2.2
      simp only [ByteRange.disjoint, textRange, stackRange] at separated
      change text.base.toNat ≤ address at lower
      change address < text.base.toNat + 4 * text.code.length at upper
      change initial.stackTop.toNat - stackBytes ≤ address at stackLower
      change address + 1 ≤ initial.stackTop.toNat at stackUpper
      rcases separated with empty | empty | left | right <;> omega
    · exact layout.returnLow
    · exact layout.returnNext
  · intro reserved member
    exact disjoint_iff.mp (List.all_eq_true.mp layout.stackOwned reserved member)
  · intro region member
    have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp layout.callerOwned region member)
    have ranges := Bool.and_eq_true_iff.mp checked.1
    refine ⟨of_decide_eq_true ranges.1, disjoint_iff.mp ranges.2, ?_⟩
    intro writable reserved reservedMember
    have reservedChecks := checked.2
    simp only [writable, Bool.not_true, Bool.false_or] at reservedChecks
    exact disjoint_iff.mp (List.all_eq_true.mp reservedChecks reserved reservedMember)
  · intro region member owned
    have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp layout.callerOwned region member)
    have fits := of_decide_eq_true (Bool.and_eq_true_iff.mp checked.1).1
    have reservedChecks := List.all_eq_true.mp layout.allocations region member
    simp only [owned, Bool.not_true, Bool.false_or] at reservedChecks
    exact ⟨fun reserved reservedMember =>
      disjoint_iff.mp (List.all_eq_true.mp reservedChecks reserved reservedMember),
      wholeSpaceAccessible initial fits⟩
  · exact layout.allocationsSeparate.imp fun separated => disjoint_iff.mp separated

/-- Supply only the concrete routine's domain and binding proofs in addition to
the finite layout checks. The stack size is the reviewed budget. -/
theorem Initial.admissible {Arguments Input : Type} (initial : Initial) (behavior : Behavior Arguments Input)
    (args : Arguments) (input : Input) (layout : initial.Layout behavior.stackBudget (behavior.regions args))
    (domain : behavior.domain input) (bind : behavior.bind initial.machine args input) :
    Admissible behavior initial.image behavior.stackBudget args input initial.resume initial.stackTop initial.machine :=
  ⟨domain, bind, initial.machineEntry layout⟩

/-- A word in the initial byte map with its Sail read grant. -/
theorem Initial.readableWord {initial : Initial} (valid : initial.valid = true)
    (address value : BitVec 32) (aligned : address.toNat % 4 = 0)
    (member : MemoryBlock.word address.toNat value ∈ initial.blocks) :
    ∃ regions region byte0 byte1 byte2 byte3,
      Sail.readReg Register.pma_regions initial.machine = .ok regions initial.machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
      region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
      initial.machine.mem[address.toNat]? = some byte0 ∧
      initial.machine.mem[address.toNat + 1]? = some byte1 ∧
      initial.machine.mem[address.toNat + 2]? = some byte2 ∧
      initial.machine.mem[address.toNat + 3]? = some byte3 ∧
      value = byte3 ++ byte2 ++ byte1 ++ byte0 := by
  have fits : address.toNat + 4 ≤ 2 ^ 32 := by
    have bound := address.isLt
    omega
  have word := initial.wordAt valid member
  have combined : BitVec.append (BitVec.append (BitVec.append (value.extractLsb' 24 8)
      (value.extractLsb' 16 8)) (value.extractLsb' 8 8)) (value.extractLsb' 0 8) = value := by
    have high := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := value)
      (start₁ := 16) (start₂ := 24) (len₁ := 8) (len₂ := 8) rfl
    have middle := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (x := value)
      (start₁ := 8) (start₂ := 16) (len₁ := 8) (len₂ := 16) rfl
    exact (congrArg (fun upper => BitVec.append (BitVec.append upper (value.extractLsb' 8 8)) (value.extractLsb' 0 8)) high).trans
      ((congrArg (fun upper => BitVec.append upper (value.extractLsb' 0 8)) middle).trans
        (BitVec.extractLsb'_append_extractLsb' (w := 24) (len := 8) (x := value)))
  exact ⟨[wholeSpaceRegion], wholeSpaceRegion, value.extractLsb' 0 8, value.extractLsb' 8 8,
    value.extractLsb' 16 8, value.extractLsb' 24 8, initial.system.pmaAt _,
    wholeSpaceMatches address 4 (by decide) fits, rfl, aligned, word 0, word 1, word 2, word 3,
    combined.symm⟩

end Riscfree.RV32.Concrete
