import Riscfree.RV32.SymbolicContinuation
import Riscfree.RV32.Address
import Riscfree.RV32.Decode

namespace Riscfree.RV32.Symbolic

open LeanRV32D LeanRV32D.Functions RV32IM
open Concrete (Snapshot)

-- The OR sequence from the archived recursive popcount, starting at its first OR.
private def orCode : Code :=
  [(0x00a5e6b3, .RTYPE (reg 10, reg 11, reg 13, .OR)),
    (0x00c46733, .RTYPE (reg 12, reg 8, reg 14, .OR)),
    (0x00d766b3, .RTYPE (reg 13, reg 14, reg 13, .OR)),
    (0x06068063, .BTYPE (96, reg 0, reg 13, .BEQ))]

private def orImage (base : BitVec 32) : LinkedImage := ⟨base, orCode⟩

private def orResult (state : Snapshot) : Snapshot :=
  ((state.write 4 13 (state.value 11 ||| state.value 10)).write 8 14
    (state.value 8 ||| state.value 12)).write 12 13
    ((state.value 8 ||| state.value 12) ||| (state.value 11 ||| state.value 10))

theorem orBlock {base stop : BitVec 32} {policy : AccessPolicy} {range : StackRange}
    {frame : Machine} (context : WordContext (orImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high) :
    LinkedTrace [orImage base] range policy stop 4 (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base frame { orResult ⟨0, registers⟩ with
        pc := if (registers 8 ||| registers 12) ||| (registers 11 ||| registers 10) = 0#32
          then 108 else 16 }) := by
  symbolic_run from 0 for 4 via index =>
    first
    | have : index < 3 := by exact of_decide_eq_true rfl
      symbolic_pure context at index
    | symbolic_beq context at index
      · change (108 : Nat) % 4 = 0
        decide
    all_goals exact spWithinSync low high

-- The archived ascent from the address calculation through the jump.
private def spillCode : Code :=
  [(0x01710593, .ITYPE (23, reg 2, reg 11, .ADDI)),
    (0x00a10ba3, .STORE (23, reg 10, reg 2, 1)),
    (0x01714503, .LOAD (23, reg 2, reg 10, true, 1)),
    (0x00147413, .ITYPE (1, reg 8, reg 8, .ANDI)),
    (0x00850533, .RTYPE (reg 8, reg 10, reg 10, .ADD)),
    (0x0080006f, .JAL (8, reg 0))]

private def spillImage (base : BitVec 32) : LinkedImage := ⟨base, spillCode⟩

private def spillResult (registers : Fin 32 → BitVec 32) : Snapshot :=
  let byte := (registers 10).setWidth 8
  let lowBit := registers 8 &&& 1
  let entry : Snapshot := ⟨0, registers⟩
  (((entry.write 4 11 (registers 2 + 23)).write 12 10 (byte.setWidth 32)).write 16 8 lowBit).write
    28 10 (byte.setWidth 32 + lowBit)

theorem spillBlock {base stop : BitVec 32} {policy : AccessPolicy} {range : StackRange}
    {frame : Machine} (context : WordContext (spillImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high)
    (write : policy.write (registers 2 + 23).toNat 1)
    (read : policy.read (registers 2 + 23).toNat 1)
    (writePermission : BytePermission frame (registers 2 + 23) true)
    (readPermission : BytePermission (setByte frame (registers 2 + 23).toNat
      ((registers 10).setWidth 8)) (registers 2 + 23) false)
    (outside : (registers 2 + 23).toNat < base.toNat ∨
      base.toNat + 24 ≤ (registers 2 + 23).toNat) :
    LinkedTrace [spillImage base] range policy stop 6 (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base (setByte frame (registers 2 + 23).toNat ((registers 10).setWidth 8))
        (spillResult registers)) := by
  have after := context.afterByteStore _ ((registers 10).setWidth 8) outside
  symbolic_run from 0 for 6 via index, state =>
    first
    | have : index = 0 := by rfl
      symbolic_pure context at index
    | have : index = 1 := by rfl
      symbolic_memory sb context at index
      · exact write
      · exact writePermission
    | have : index = 2 := by rfl
      symbolic_memory lbu after at index returning ((registers 10).setWidth 8)
      · exact read
      · exact readPermission
      · exact storeByteSame _ _ _
    | have : index < 5 := by exact of_decide_eq_true rfl
      symbolic_pure after at index
    | have : state.pc = 20#32 := by rfl
      symbolic_jump after at index
      · change (28 : Nat) % 4 = 0
        decide
    all_goals exact spWithinSync low high

-- A word save and reload exercise the two word-memory handlers.
private def saveCode : Code :=
  [(0x00112e23, .STORE (28, reg 1, reg 2, 4)),
    (0x01c12083, .LOAD (28, reg 2, reg 1, false, 4))]

private def saveImage (base : BitVec 32) : LinkedImage := ⟨base, saveCode⟩

theorem saveReload {base stop : BitVec 32} {policy : AccessPolicy} {range : StackRange}
    {frame : Machine} (context : WordContext (saveImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high)
    (write : policy.write (registers 2 + 28).toNat 4)
    (read : policy.read (registers 2 + 28).toNat 4) :
    LinkedTrace [saveImage base] range policy stop 2 (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base (setWord frame (registers 2 + 28).toNat (registers 1))
        ((⟨4, registers⟩ : Snapshot).write 8 1 (registers 1))) := by
  have after := context.afterStore (registers 1) write
  symbolic_run from 0 for 2 via index =>
    first
    | have : index = 0 := by rfl
      symbolic_memory sw context at index
      · exact write
    | symbolic_memory lw after at index returning (registers 1)
      · exact read
      · exact wordAtStore _ _ _
    all_goals exact spWithinSync low high

/--
error: symbolic_run: table index 7 (relative byte PC 28):
  expected a LinkedTrace block
-/
#guard_msgs in
example : True := by
  symbolic_run from 7 using [True.intro]

-- A successful stack-address normalization does not grant permission.
theorem spillInside {range : StackRange} {sp : BitVec 32} (low : range.low ≤ sp.toNat)
    (room : sp.toNat + 32 ≤ range.high) : range.contains (sp + 23#32).toNat 1 := by
  have address : (sp + 23#32).toNat = sp.toNat + 23 :=
    Address.addOffsetToNat (Address.offset_lt (Nat.le_trans room (Nat.le_of_lt range.fits)) (by decide : 23 < 32))
  simp only [StackRange.contains, address]
  omega

-- The offset-23 spill overlaps the final byte of a four-byte word at offset 20.
theorem spillOverlapsWord (start : Nat) :
    ¬ (start + 23 < start + 20 ∨ start + 20 + 4 ≤ start + 23) := by omega

/-! ## Concrete witnesses for each block and each branch exit -/

private abbrev fixtureFrame (code : Code) : Machine :=
  Witness.machine code [] [] 0x1000

private def onlyAccess (address width : Nat) : AccessPolicy :=
  ⟨fun other bytes => other = address ∧ bytes = width,
    fun other bytes => other = address ∧ bytes = width⟩

private theorem fixtureContext (code : Code) (address width : Nat) (short : code.length ≤ 6)
    (apart : 0x1018 ≤ address) (decodes : TableDecodes code)
    (uncompressed : ∀ entry ∈ code, isRVC (entry.1.extractLsb' 0 16) = false)
    (permission : ∀ (pointer : BitVec 32) (write : Bool),
      pointer.toNat = address → width = 4 → WordPermission (fixtureFrame code) pointer write) :
    WordContext ⟨0x1000, code⟩ (onlyAccess address width) Witness.returnTo (fixtureFrame code) := by
  have valid : Witness.Valid [] := by intro entry member; cases member
  have fits : (0x1000 : BitVec 32).toNat + 4 * code.length ≤ 2 ^ 32 := by
    change 4096 + 4 * code.length ≤ 4294967296
    omega
  refine ⟨Witness.mode code [] valid, ⟨_, (Concrete.witnessSystem code [] 0x1000).misa, by decide⟩,
    Witness.image (base := 0x1000) code [] valid fits (by decide), decodes, uncompressed, ?_,
    fun pointer allowed => permission pointer false allowed.1 allowed.2.symm,
    fun pointer allowed => permission pointer true allowed.1 allowed.2.symm, ?_⟩
  · intro index same
    have below := index.isLt
    change index.val < code.length at below
    have offset : (0x1000 : BitVec 32).toNat + index.val * 4 < 2 ^ 32 := by
      change 4096 + index.val * 4 < 4294967296
      omega
    have sameNat := congrArg BitVec.toNat same
    change ((0x1000 : BitVec 32) + BitVec.ofNat 32 (index.val * 4)).toNat = 8192 at sameNat
    rw [Address.addOffsetToNat offset] at sameNat
    change 4096 + index.val * 4 = 8192 at sameNat
    omega
  · intro start allowed byte _ high
    have startEq : start = address := allowed.1
    change byte < 4096 + 4 * code.length at high
    exact Or.inl (by omega)

private theorem orDecodes : TableDecodes orCode := by
  intro state privilege landing misa misaRead multiply
  decode_table orCode [privilege, landing, misaRead, multiply]

private theorem spillDecodes : TableDecodes spillCode := by
  intro state privilege landing misa misaRead multiply
  decode_table spillCode [privilege, landing, misaRead, multiply]

private theorem saveDecodes : TableDecodes saveCode := by
  intro state privilege landing misa misaRead multiply
  decode_table saveCode [privilege, landing, misaRead, multiply]

private def fixtureRegisters (input : BitVec 32) (index : Fin 32) : BitVec 32 :=
  if index = 2 then 0x5000 else if index = 8 ∨ index = 10 then input else 0

private def fixtureRange : StackRange := StackRange.below 0x5020 64

private theorem orFixtureContext :
    WordContext (orImage 0x1000) (onlyAccess 0x5017 1) Witness.returnTo (fixtureFrame orCode) :=
  fixtureContext orCode 0x5017 1 (by decide) (by decide) orDecodes (by decide)
    (fun _ _ _ impossible => nomatch impossible)

private theorem spillFixtureContext :
    WordContext (spillImage 0x1000) (onlyAccess 0x5017 1) Witness.returnTo (fixtureFrame spillCode) :=
  fixtureContext spillCode 0x5017 1 (by decide) (by decide) spillDecodes (by decide)
    (fun _ _ _ impossible => nomatch impossible)

private theorem saveFixtureContext :
    WordContext (saveImage 0x1000) (onlyAccess 0x501c 4) Witness.returnTo (fixtureFrame saveCode) := by
  apply fixtureContext saveCode 0x501c 4 (by decide) (by decide) saveDecodes (by decide)
  intro pointer write same _
  have exactAddress : pointer = 0x501c#32 := BitVec.eq_of_toNat_eq same
  subst pointer
  refine ⟨[wholeSpaceRegion], wholeSpaceRegion,
    readReg_succ.mp (Concrete.witnessSystem saveCode [] 0x1000).regions,
    wholeSpaceMatches _ 4 (by decide) (by decide), ?_, by decide⟩
  cases write <;> decide

theorem orTakenWitness : ∃ final,
    LinkedTrace [orImage 0x1000] fixtureRange (onlyAccess 0x5017 1) Witness.returnTo 4
      (sync 0x1000 (fixtureFrame orCode) (⟨0, fixtureRegisters 0⟩ : Snapshot)) final ∧
    final.regs.get? Register.PC = some 0x106c := by
  refine ⟨_, orBlock orFixtureContext (fixtureRegisters 0) (by decide) (by decide), ?_⟩
  exact readReg_succ.mp (syncReadPC _)

theorem orFallthroughWitness : ∃ final,
    LinkedTrace [orImage 0x1000] fixtureRange (onlyAccess 0x5017 1) Witness.returnTo 4
      (sync 0x1000 (fixtureFrame orCode) (⟨0, fixtureRegisters 1⟩ : Snapshot)) final ∧
    final.regs.get? Register.PC = some 0x1010 := by
  refine ⟨_, orBlock orFixtureContext (fixtureRegisters 1) (by decide) (by decide), ?_⟩
  exact readReg_succ.mp (syncReadPC _)

theorem spillWitness : ∃ final,
    LinkedTrace [spillImage 0x1000] fixtureRange (onlyAccess 0x5017 1) Witness.returnTo 6
      (sync 0x1000 (fixtureFrame spillCode) (⟨0, fixtureRegisters 0x1ff⟩ : Snapshot)) final ∧
    final.regs.get? Register.PC = some 0x101c ∧ final.regs.get? Register.x10 = some 0x100 := by
  have regions := readReg_succ.mp (Concrete.witnessSystem spillCode [] 0x1000).regions
  refine ⟨_, spillBlock spillFixtureContext (fixtureRegisters 0x1ff) (by decide) (by decide)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨[wholeSpaceRegion], wholeSpaceRegion, regions, wholeSpaceMatches _ 1 (by decide) (by decide), rfl⟩
    ⟨[wholeSpaceRegion], wholeSpaceRegion, regions, wholeSpaceMatches _ 1 (by decide) (by decide), rfl⟩
    (by decide), readReg_succ.mp (syncReadPC _), ?_⟩
  exact readReg_succ.mp (syncRead (spillResult _) (index := 10) (by decide))

theorem saveWitness : ∃ final,
    LinkedTrace [saveImage 0x1000] fixtureRange (onlyAccess 0x501c 4) Witness.returnTo 2
      (sync 0x1000 (fixtureFrame saveCode) (⟨0, fixtureRegisters 17⟩ : Snapshot)) final :=
  ⟨_, saveReload saveFixtureContext (fixtureRegisters 17)
    (by decide) (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

-- A byte spill that changes an initialized word cannot justify the old value.
example (memory : ByteMemory) (start : Nat) :
    ¬ WordAt (storeByte (storeWord memory (start + 20) 0x00123456) (start + 23) 0xff)
      (start + 20) 0x00123456 := by
  intro stale
  have byte := stale.byteAt 3 (by decide)
  rw [Nat.add_assoc, storeByteSame] at byte
  exact (by decide : (some 0xff : Option (BitVec 8)) ≠ some 0) byte

-- The no-wrap bridge is inapplicable at the machine address limit.
example : ((0xffffffff#32) + (1#12).signExtend 32).toNat ≠ (0xffffffff#32).toNat + 1 :=
  by decide

-- A continuation cannot use a false observation about a named register.
example (registers : Fin 32 → BitVec 32) {index : Fin 32} {expected : BitVec 32}
    (different : registers index ≠ expected) :
    ¬ ∃ named : Fin 32 → BitVec 32, (∀ key, named key = registers key) ∧ named index = expected := by
  rintro ⟨named, agree, observation⟩
  exact different ((agree index).symm.trans observation)

example (state : Snapshot) (value : BitVec 32) :
    (state.write 4 10 value).value 2 = state.value 2 :=
  writeValueOther state 4 value (by decide)

-- A decreasing invariant can supply each iteration as a checked block.
theorem loopFromBlocks {images : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32}
    (atHeader : Nat → Machine) (final : Machine) (remaining exitCount backCount : Nat)
    (exit : LinkedTrace images range policy stop exitCount (atHeader 0) final)
    (exitPositive : 0 < exitCount)
    (back : ∀ index < remaining, LinkedTrace images range policy stop backCount
      (atHeader (index + 1)) (atHeader index)) :
    Reaches images range policy stop (· = final) (atHeader remaining) := by
  induction remaining with
  | zero => exact Reaches.finish exit exitPositive rfl
  | succ previous ih =>
    exact (ih (fun index bound => back index (by omega))).prepend (back previous (by omega))

end Riscfree.RV32.Symbolic
