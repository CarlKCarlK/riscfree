import Riscfree.RV32.ConcreteContract
import Routines.Popcount128.Spec

/-! Witness construction shared by the concrete counterexamples to the exact starter Spec. -/

namespace Riscfree.RV32.Concrete.PopcountWitness

open LeanRV32D LeanRV32D.Functions RV32IM Routines.Popcount128

def inputPointer : BitVec 32 := 0x3000

def snapshot (pc : BitVec 32) : Snapshot :=
  ⟨pc, fun register =>
    if register = 1 then 0x2000 else if register = 2 then 0x5000 else
      if register = 10 then inputPointer else 0⟩

def inputAddressesStored (data : List (Nat × BitVec 32)) (words : BitVec 32 → BitVec 32) : Prop :=
  ∀ address ∈ inputAddresses inputPointer,
    data.find? (fun entry => entry.1 / 4 = address.toNat / 4) = some (address.toNat, words address)

theorem inputWords (code : Code) (data : List (Nat × BitVec 32)) (base pc : BitVec 32)
    (words : BitVec 32 → BitVec 32) (outside : 0x3010 ≤ base.toNat)
    (stored : inputAddressesStored data words) :
    InputWords (sync 0 (Witness.machine code data [] base) (snapshot pc)) inputPointer words := by
  intro address member
  have listed : address = 0x3000 ∨ address = 0x3004 ∨ address = 0x3008 ∨ address = 0x300c := by
    simpa [inputAddresses, inputPointer] using member
  have aligned : address.toNat % 4 = 0 := by rcases listed with rfl | rfl | rfl | rfl <;> decide
  have fits : address.toNat + 4 ≤ 0x3010 := by rcases listed with rfl | rfl | rfl | rfl <;> decide
  have valid : Witness.Valid [] := by intro entry member; cases member
  obtain ⟨regions, region, byte0, byte1, byte2, byte3, read, matched, readable, _, at0, at1, at2, at3, value⟩ :=
    Witness.ramWord (base := base) code data valid address (words address) aligned (by omega)
      (Or.inl (by omega)) (stored address member)
  refine ⟨regions, region, byte0, byte1, byte2, byte3, ?_, matched, readable, aligned, ?_⟩
  · exact syncReadFrame (snapshot pc) _ (by decide) (by decide) (by decide) read
  · simpa only [syncMem] using And.intro at0 (And.intro at1 (And.intro at2 (And.intro at3 value)))

theorem constantReadable {frame : Machine} (system : System frame) (state : Snapshot)
    (pool : ConstantData) (fits : pool.address + pool.bytes.length ≤ 2 ^ 32)
    (bytes : ∀ index value, pool.bytes[index]? = some value →
      frame.mem[pool.address + index]? = some (BitVec.ofNat 8 value.toNat)) :
    pool.Loaded (sync 0 frame state) := by
  refine ⟨fits, fun index value selected => by simpa only [syncMem] using bytes index value selected,
    fun address width supported _ inside => ?_⟩
  have widthFits : width ≤ 4 := by simp at supported; omega
  have upper := inside.2.2
  have positive := inside.1
  change address + width ≤ pool.address + pool.bytes.length at upper
  have addressFits : address < 2 ^ 32 := by omega
  have logical : (BitVec.ofNat 32 address).toNat = address := by
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt addressFits)
  have physical : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, logical, BitVec.toNat_ofNat]
  exact ⟨[wholeSpaceRegion], wholeSpaceRegion, system.pmaAt state,
    by
      rw [← physical]
      exact wholeSpaceMatches (BitVec.ofNat 32 address) width widthFits (by rw [logical]; omega),
    rfl⟩

theorem admissible (image : ExecutableImage) (code : Code) (data : List (Nat × BitVec 32))
    (base : BitVec 32) (words : BitVec 32 → BitVec 32) (stackBytes : Nat)
    (small : stackBytes ≤ 64) (inputOutsideCode : 0x3010 ≤ base.toNat)
    (loaded : ∀ text ∈ image.program.images image.entry, text.loaded (Witness.machine code data [] base))
    (disjoint : image.program.Disjoint image.entry)
    (textHigh : ∀ text ∈ image.program.images image.entry, 0x5000 ≤ text.base.toNat)
    (reservedHigh : ∀ reserved ∈ image.reserved, 0x5000 ≤ reserved.start)
    (pool : ∀ pool ∈ image.constants, pool.Loaded
      (sync 0 (Witness.machine code data [] base) (snapshot image.entry)))
    (stored : inputAddressesStored data words) :
    Admissible Spec image stackBytes ⟨inputPointer, words⟩ (inputBits words inputPointer)
      0x2000 0x5000 (sync 0 (Witness.machine code data [] base) (snapshot image.entry)) := by
  let system := witnessSystem code data base
  refine ⟨trivial, ⟨?_, inputWords code data base image.entry words inputOutsideCode stored,
    by change inputPointer ≠ 0; decide, by change inputPointer.toNat + 16 < 2 ^ 32; decide, rfl⟩, ⟨?_, ⟨Witness.misaValue, system.misaAt _, by decide⟩, pool, ?_, ?_⟩⟩
  · exact (readReg_succ (reg := Register.x10)).mp (syncRead _ (index := 10) (by decide))
  · apply system.callEntry (snapshot image.entry) image.program stackBytes loaded disjoint
    · rintro ⟨text, member, contains⟩
      have high := textHigh text member
      change text.base.toNat ≤ 0x2000 ∧ _ at contains
      omega
    · change (0x5000 : Nat) % 16 = 0
      decide
    · change stackBytes ≤ 0x5000
      omega
    · rintro address ⟨text, member, contains⟩ inside
      have high := textHigh text member
      have lower := contains.1
      have upper : address + 1 ≤ 0x5000 := inside.2.2
      omega
    · change (0x2000#32 &&& 0xfffffffe) = 0x2000
      decide
    · rw [← BitVec.getLsbD_eq_getElem]
      change (0x2000#32).getLsbD 1 = false
      decide
  · intro reserved member
    have high := reservedHigh reserved member
    refine Or.inr (Or.inr (Or.inr ?_))
    change 0x5000 - stackBytes + stackBytes ≤ reserved.start
    omega
  · intro region member
    simp only [Spec, callerRegions, List.mem_map] at member
    obtain ⟨address, member, rfl⟩ := member
    have listed : address = 0x3000 ∨ address = 0x3004 ∨ address = 0x3008 ∨ address = 0x300c := by
      simpa [inputAddresses, inputPointer] using member
    have last : address.toNat + 4 ≤ 0x3010 := by rcases listed with rfl | rfl | rfl | rfl <;> decide
    refine ⟨by change address.toNat + 4 ≤ 2 ^ 32; omega, Or.inr (Or.inr (Or.inl ?_)),
      fun impossible => Bool.noConfusion impossible⟩
    change address.toNat + 4 ≤ 0x5000 - stackBytes
    omega

end Riscfree.RV32.Concrete.PopcountWitness
