import Measured_normal
import Riscfree.RV32.Decode

open Riscfree.RV32
open LeanRV32D LeanRV32D.Functions RV32IM
open Concrete (Snapshot)

private abbrev frame (code : Code) := Witness.machine code [] [] 0x1000
private def noAccess : AccessPolicy := ⟨fun _ _ => False, fun _ _ => False⟩

private theorem pureContext (code : Code) (short : code.length ≤ 3)
    (decodes : TableDecodes code)
    (uncompressed : ∀ entry ∈ code, isRVC (entry.1.extractLsb' 0 16) = false) :
    WordContext ⟨0x1000, code⟩ noAccess Witness.returnTo (frame code) := by
  have valid : Witness.Valid [] := by intro entry member; cases member
  have fits : (0x1000#32).toNat + 4 * code.length ≤ 2 ^ 32 := by
    change 4096 + 4 * code.length ≤ 4294967296
    omega
  refine ⟨Witness.mode code [] valid, ⟨_, (Concrete.witnessSystem code [] 0x1000).misa, rfl⟩,
    Witness.image (base := 0x1000) code [] valid fits (by decide), decodes, uncompressed, ?_,
    fun _ impossible => False.elim impossible, fun _ impossible => False.elim impossible,
    fun _ impossible => False.elim impossible⟩
  intro index same
  have below := index.isLt
  change index.val < code.length at below
  have offset : (0x1000#32).toNat + index.val * 4 < 2 ^ 32 := by
    change 4096 + index.val * 4 < 4294967296
    omega
  have sameNat := congrArg BitVec.toNat same
  change (0x1000#32 + BitVec.ofNat 32 (index.val * 4)).toNat = 8192 at sameNat
  rw [Address.addOffsetToNat offset] at sameNat
  change 4096 + index.val * 4 = 8192 at sameNat
  omega

private abbrev deleteCode := (rangeDeleteImage 0x1000).code
private abbrev andCode := (rangeAndImage 0x1000).code
private abbrev mapCode := (mapImage 0x1000).code

local macro "decode_fixture " code:ident ", " image:ident " [" facts:term,* "]" : tactic =>
  `(tactic| (
    simp only [$code:ident, $image:ident, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    repeat' apply And.intro
    all_goals (show LeanRV32D.Functions.encdec_backwards _ _ = _; decode_word [$facts,*])))

private theorem deleteDecodes : TableDecodes deleteCode := by
  intro state privilege landing misa misaRead multiply
  decode_fixture deleteCode, rangeDeleteImage [privilege, landing, misaRead, multiply]

private theorem andDecodes : TableDecodes andCode := by
  intro state privilege landing misa misaRead multiply
  decode_fixture andCode, rangeAndImage [privilege, landing, misaRead, multiply]

private theorem mapDecodes : TableDecodes mapCode := by
  intro state privilege landing misa misaRead multiply
  decode_fixture mapCode, mapImage [privilege, landing, misaRead, multiply]

private def bounds : StackRange := StackRange.below 0x5020 64

private def registers (index : Fin 32) : BitVec 32 :=
  if index = 2 then 0x5000 else BitVec.ofNat 32 index.val

theorem deleteWitness : ∃ result,
    LinkedTrace [rangeDeleteImage 0x1000] bounds noAccess Witness.returnTo 3
      (sync 0x1000 (frame deleteCode) (⟨0, registers⟩ : Snapshot)) result ∧
    result.regs.get? Register.x25 = some 6 := by
  have context := pureContext deleteCode (by decide) deleteDecodes (by decide)
  refine ⟨_, pilot_rangeDelete_symbolic_0 context registers (by decide) (by decide), ?_⟩
  exact readReg_succ.mp (syncRead _ (index := 25) (by decide))

theorem andWitness : ∃ result,
    LinkedTrace [rangeAndImage 0x1000] bounds noAccess Witness.returnTo 1
      (sync 0x1000 (frame andCode) (⟨0, registers⟩ : Snapshot)) result ∧
    result.regs.get? Register.x20 = some 8 := by
  have context := pureContext andCode (by decide) andDecodes (by decide)
  refine ⟨_, pilot_rangeAnd_symbolic_0 context registers (by decide) (by decide), ?_⟩
  exact readReg_succ.mp (syncRead _ (index := 20) (by decide))

theorem mapWitness : ∃ result,
    LinkedTrace [mapImage 0x1000] bounds noAccess Witness.returnTo 1
      (sync 0x1000 (frame mapCode) (⟨4, registers⟩ : Snapshot)) result ∧
    result.regs.get? Register.x1 = some 0x1004 := by
  have context := pureContext mapCode (by decide) mapDecodes (by decide)
  refine ⟨_, pilot_mapAuipc_symbolic_0 context registers (by decide) (by decide), ?_⟩
  exact readReg_succ.mp (syncRead _ (index := 1) (by decide))
