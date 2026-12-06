import BenchSupported

/-!
The RV32I opcode and register fields can identify a base instruction while
Sail selects an extension instruction at the same word. These examples pin the
behavior of the dependency version used by this experiment.
-/

namespace DecodeBench.Aliases

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

example : Supported 0x00006013 (.ITYPE (0, reg 0, reg 0, .ORI)) := by decide
example : Supported 0x00200033 (.RTYPE (reg 2, reg 0, reg 0, .ADD)) := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem decodePrefetch (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ext_decode 0x00006013 state = .ok (.ZICBOP (.PREFETCH_I, reg 0, 0)) state := by
  decode_word_normal_form [privilege, landingPad]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem decodeNtl (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ext_decode 0x00200033 state = .ok (.NTL .NTL_P1) state := by
  decode_word_normal_form [privilege, landingPad]

-- Both decoder premises hold on the same concrete machine.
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

example :
    ext_decode 0x00006013 witness = .ok (.ZICBOP (.PREFETCH_I, reg 0, 0)) witness ∧
    ext_decode 0x00200033 witness = .ok (.NTL .NTL_P1) witness :=
  ⟨decodePrefetch witness witnessPrivilege witnessLandingPad,
    decodeNtl witness witnessPrivilege witnessLandingPad⟩

#print axioms decodePrefetch
#print axioms decodeNtl

end DecodeBench.Aliases
