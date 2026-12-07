import Riscfree.RV32.Effects
import Riscfree.StateRun

/-!
Reusable exact Sail decoding for LUI and ADDI. Each theorem constrains the
dispatch fields and leaves every operand field symbolic. Unfolding Sail and
pruning the earlier alternatives checks agreement once for the entire class.
-/

namespace DecodeBench

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree Riscfree.RV32
set_option maxRecDepth 32768

private theorem regDecode (bits : BitVec 5) :
    encdec_reg_backwards bits = pure (regidx.Regidx bits) := by
  have extraction : Sail.BitVec.extractLsb bits 4 0 = bits := by
    change bits.extractLsb' 0 5 = bits
    exact BitVec.extractLsb'_eq_self
  change pure (regidx.Regidx (Sail.BitVec.extractLsb bits 4 0)) = pure (regidx.Regidx bits)
  rw [extraction]

private theorem regMatches (bits : BitVec 5) :
    encdec_reg_backwards_matches bits = true := rfl

private theorem extractNat {width : Nat} (word : BitVec width) (high low : Nat) :
    Sail.BitVec.extractLsb word high low = word.extractLsb' low (high - low + 1) := rfl

private theorem rejectSlice {word : BitVec 32} {start length prefixWidth : Nat}
    {selected : BitVec length} {literal : BitVec prefixWidth}
    (bits : word.extractLsb' start length = selected) (contained : start + length ≤ prefixWidth)
    (different : literal.extractLsb' start length ≠ selected) :
    (word.extractLsb' 0 prefixWidth == literal) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro equality
  have projected := congrArg (BitVec.extractLsb' start length) equality
  rw [BitVec.extractLsb'_extractLsb'_of_le contained, bits] at projected
  exact different projected.symm

private theorem filpDisabled (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    currentlyEnabled .Ext_Zicfilp state = .ok false state := by
  simp only [currentlyEnabled.eq_41, currentlyEnabled.eq_93, hartSupports.eq_15,
    hartSupports.eq_18, bind_run, pure_run, continueWith_ok, privilege, landingPad,
    Bool.false_and, Bool.and_false]

-- Simplify the current action first. The continuation may contain the entire
-- tail of Sail's decoder, so simplifying it before the result is known is wasteful.
private theorem continueWithCongr {error state input output : Type}
    {before after : EStateM.Result error state input}
    (next : input → EStateM error state output) (same : before = after) :
    continueWith before next = continueWith after next :=
  congrArg (fun result => continueWith result next) same

attribute [local congr] continueWithCongr
attribute [local congr 1100] ite_cond_congr

theorem decodeLui (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 0x37#7) :
    encdec_backwards word state =
      .ok (.UTYPE (word.extractLsb' 12 20, .Regidx (word.extractLsb' 7 5), .LUI)) state := by
  have prefetch : (word.extractLsb' 0 15 == 0x6013#15) = false :=
    rejectSlice opcode (by decide) (by decide)
  have ntl : (word.extractLsb' 0 20 == 0x33#20) = false :=
    rejectSlice opcode (by decide) (by decide)
  have pause : (word == 0x0100000f#32) = false := by
    have rejected : (word.extractLsb' 0 32 == 0x0100000f#32) = false :=
      rejectSlice opcode (by decide) (by decide)
    simpa only [BitVec.extractLsb'_eq_self] using rejected
  have filp := filpDisabled state privilege landingPad
  unfold encdec_backwards
  simp only [
    filp, currentlyEnabled.eq_47, hartSupports.eq_21, regMatches, regDecode, extractNat, prefetch,
    ntl, pause, opcode, encdec_uop_backwards_matches, encdec_uop_backwards, Nat.reduceSub,
    Nat.reduceAdd, Bool.and_false, Bool.false_and, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte,
    ↓bind_run, ↓pure_run, ↓continueWith_ok, ↓ite_run]

private theorem immediateIsNotUpper :
    encdec_uop_backwards_matches 0x13#7 = false := by decide

private theorem addiMatches : encdec_iop_backwards_matches 0#3 = true := rfl

private theorem addiOperation : encdec_iop_backwards 0#3 = pure .ADDI := rfl

theorem decodeAddi (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 0x13#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    encdec_backwards word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .ADDI)) state := by
  have prefetch : (word.extractLsb' 0 15 == 0x6013#15) = false :=
    rejectSlice funct3 (by decide) (by decide)
  have ntl : (word.extractLsb' 0 20 == 0x33#20) = false :=
    rejectSlice opcode (by decide) (by decide)
  have pause : (word == 0x0100000f#32) = false := by
    have rejected : (word.extractLsb' 0 32 == 0x0100000f#32) = false :=
      rejectSlice opcode (by decide) (by decide)
    simpa only [BitVec.extractLsb'_eq_self] using rejected
  have filp := filpDisabled state privilege landingPad
  unfold encdec_backwards
  simp only [
    filp, currentlyEnabled.eq_47, hartSupports.eq_21, regMatches, regDecode, extractNat, prefetch,
    ntl, pause, opcode, funct3, immediateIsNotUpper, addiMatches, addiOperation,
    BitVec.reduceBEq, Nat.reduceSub,
    Nat.reduceAdd, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte,
    ↓bind_run, ↓pure_run, ↓continueWith_ok, ↓ite_run]


-- One state realizes the platform premises for every word of either class.
private def witness : Machine :=
  { (default : Machine) with
    regs := ((∅ : Std.ExtDHashMap Register RegisterType).insert Register.cur_privilege
      .Machine).insert Register.mseccfg (0 : BitVec 64) }

private theorem witnessPrivilege :
    Sail.readReg Register.cur_privilege witness = .ok .Machine witness := by
  apply readReg_succ.mpr
  simp [witness, Std.ExtDHashMap.get?_insert]

private theorem witnessLandingPad : get_xLPE .Machine witness = .ok false witness := by
  have readConfig : Sail.readReg Register.mseccfg witness = .ok 0 witness := by
    apply readReg_succ.mpr
    simp [witness]
  simp [get_xLPE, readConfig]
  decide

theorem luiInputCoverage (word : BitVec 32) (opcode : word.extractLsb' 0 7 = 0x37#7) :
    ∃ state : Machine,
      Sail.readReg Register.cur_privilege state = .ok .Machine state ∧
      get_xLPE .Machine state = .ok false state ∧
      encdec_backwards word state =
        .ok (.UTYPE (word.extractLsb' 12 20, .Regidx (word.extractLsb' 7 5), .LUI)) state :=
  ⟨witness, witnessPrivilege, witnessLandingPad,
    decodeLui word witness witnessPrivilege witnessLandingPad opcode⟩

theorem addiInputCoverage (word : BitVec 32)
    (opcode : word.extractLsb' 0 7 = 0x13#7) (funct3 : word.extractLsb' 12 3 = 0#3) :
    ∃ state : Machine,
      Sail.readReg Register.cur_privilege state = .ok .Machine state ∧
      get_xLPE .Machine state = .ok false state ∧
      encdec_backwards word state =
        .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
          .Regidx (word.extractLsb' 7 5), .ADDI)) state :=
  ⟨witness, witnessPrivilege, witnessLandingPad,
    decodeAddi word witness witnessPrivilege witnessLandingPad opcode funct3⟩

#print axioms decodeLui
#print axioms decodeAddi

end DecodeBench
