import Riscfree.RV32.DecodeFast
import Riscfree.RV32.Trap
import InstructionTests.Harness

/-!
# Agreement and rejection tests for the supported instructions

`encodings` holds encodings of all 45 supported instructions, with
extreme immediates and registers, written by an encoder independent of the
drafting script and given the ASTs that `lean_table.py --words` prints. The
theorems below check, in Lean's kernel, that

* Sail's decoder decodes every word to its AST (`encodingsDecode`), so the
  drafter agrees with Sail;
* the allowlist accepts every entry with exactly that AST (`encodingsSupported`),
  so `classify` agrees with Sail and the drafter;
* the encodings cover all 45 mnemonics (`encodingsCover`);
* every word of `excludedWords`, directly constructed encodings from each
  excluded family, is rejected (`excludedRejected`);
* fetching the trap word `unimp` on a witness machine stops the run
  (`trapRuns`, with `trapStops`).

`scripts/check_instruction_agreement.py` checks that the drafter still prints
these ASTs, that it rejects `excludedWords`, and that `classify` agrees with
the drafter and with the LLVM disassembler on many generated words. The step
theorems are exercised on concrete machines in the other `Tests` modules.
-/

namespace InstructionTests.Supported

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

def encodings : List (BitVec 32 × instruction) :=
  [ (0x00c58533, .RTYPE (reg 12, reg 11, reg 10, .ADD))  -- add a0, a1, a2
  , (0x40c58533, .RTYPE (reg 12, reg 11, reg 10, .SUB))  -- sub a0, a1, a2
  , (0x00c59533, .RTYPE (reg 12, reg 11, reg 10, .SLL))  -- sll a0, a1, a2
  , (0x00c5a533, .RTYPE (reg 12, reg 11, reg 10, .SLT))  -- slt a0, a1, a2
  , (0x00c5b533, .RTYPE (reg 12, reg 11, reg 10, .SLTU))  -- sltu a0, a1, a2
  , (0x00c5c533, .RTYPE (reg 12, reg 11, reg 10, .XOR))  -- xor a0, a1, a2
  , (0x00c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRL))  -- srl a0, a1, a2
  , (0x40c5d533, .RTYPE (reg 12, reg 11, reg 10, .SRA))  -- sra a0, a1, a2
  , (0x00c5e533, .RTYPE (reg 12, reg 11, reg 10, .OR))  -- or a0, a1, a2
  , (0x00c5f533, .RTYPE (reg 12, reg 11, reg 10, .AND))  -- and a0, a1, a2
  , (0x02c58533, .MUL (reg 12, reg 11, reg 10, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))  -- mul a0, a1, a2
  , (0x02c59533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }))  -- mulh a0, a1, a2
  , (0x02c5a533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }))  -- mulhsu a0, a1, a2
  , (0x02c5b533, .MUL (reg 12, reg 11, reg 10, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }))  -- mulhu a0, a1, a2
  , (0x02c5c533, .DIV (reg 12, reg 11, reg 10, false))  -- div a0, a1, a2
  , (0x02c5d533, .DIV (reg 12, reg 11, reg 10, true))  -- divu a0, a1, a2
  , (0x02c5e533, .REM (reg 12, reg 11, reg 10, false))  -- rem a0, a1, a2
  , (0x02c5f533, .REM (reg 12, reg 11, reg 10, true))  -- remu a0, a1, a2
  , (0x03ff4eb3, .DIV (reg 31, reg 30, reg 29, false))  -- div t4, t5, t6
  , (0x401fdfb3, .RTYPE (reg 1, reg 31, reg 31, .SRA))  -- sra t6, t6, ra
  , (0x7ff58513, .ITYPE (0x7ff, reg 11, reg 10, .ADDI))  -- addi a0, a1, 2047
  , (0x7ff5a513, .ITYPE (0x7ff, reg 11, reg 10, .SLTI))  -- slti a0, a1, 2047
  , (0x7ff5b513, .ITYPE (0x7ff, reg 11, reg 10, .SLTIU))  -- sltiu a0, a1, 2047
  , (0x7ff5c513, .ITYPE (0x7ff, reg 11, reg 10, .XORI))  -- xori a0, a1, 2047
  , (0x7ff5e513, .ITYPE (0x7ff, reg 11, reg 10, .ORI))  -- ori a0, a1, 2047
  , (0x7ff5f513, .ITYPE (0x7ff, reg 11, reg 10, .ANDI))  -- andi a0, a1, 2047
  , (0x800fa093, .ITYPE (0x800, reg 31, reg 1, .SLTI))  -- slti ra, t6, -2048
  , (0xfff5c513, .ITYPE (0xfff, reg 11, reg 10, .XORI))  -- xori a0, a1, -1 (not)
  , (0x00000013, .ITYPE (0, reg 0, reg 0, .ADDI))  -- addi x0, x0, 0 (nop)
  , (0x01f59513, .SHIFTIOP (31, reg 11, reg 10, .SLLI))  -- slli a0, a1, 31
  , (0x0005d513, .SHIFTIOP (0, reg 11, reg 10, .SRLI))  -- srli a0, a1, 0
  , (0x4115d513, .SHIFTIOP (17, reg 11, reg 10, .SRAI))  -- srai a0, a1, 17
  , (0xffc58503, .LOAD (0xffc, reg 11, reg 10, false, 1))  -- lb a0, -4(a1)
  , (0xffc59503, .LOAD (0xffc, reg 11, reg 10, false, 2))  -- lh a0, -4(a1)
  , (0xffc5a503, .LOAD (0xffc, reg 11, reg 10, false, 4))  -- lw a0, -4(a1)
  , (0xffc5c503, .LOAD (0xffc, reg 11, reg 10, true, 1))  -- lbu a0, -4(a1)
  , (0xffc5d503, .LOAD (0xffc, reg 11, reg 10, true, 2))  -- lhu a0, -4(a1)
  , (0x7ff10f83, .LOAD (0x7ff, reg 2, reg 31, false, 1))  -- lb t6, 2047(sp)
  , (0xfea58e23, .STORE (0xffc, reg 10, reg 11, 1))  -- sb a0, -4(a1)
  , (0xfea59e23, .STORE (0xffc, reg 10, reg 11, 2))  -- sh a0, -4(a1)
  , (0xfea5ae23, .STORE (0xffc, reg 10, reg 11, 4))  -- sw a0, -4(a1)
  , (0x7ff11fa3, .STORE (0x7ff, reg 31, reg 2, 2))  -- sh t6, 2047(sp)
  , (0x00c58463, .BTYPE (8, reg 12, reg 11, .BEQ))  -- beq a1, a2, 8
  , (0x00c59463, .BTYPE (8, reg 12, reg 11, .BNE))  -- bne a1, a2, 8
  , (0x00c5c463, .BTYPE (8, reg 12, reg 11, .BLT))  -- blt a1, a2, 8
  , (0x00c5d463, .BTYPE (8, reg 12, reg 11, .BGE))  -- bge a1, a2, 8
  , (0x00c5e463, .BTYPE (8, reg 12, reg 11, .BLTU))  -- bltu a1, a2, 8
  , (0x00c5f463, .BTYPE (8, reg 12, reg 11, .BGEU))  -- bgeu a1, a2, 8
  , (0x800fc063, .BTYPE (0x1000, reg 0, reg 31, .BLT))  -- blt t6, zero, -4096
  , (0x7e117fe3, .BTYPE (0xffe, reg 1, reg 2, .BGEU))  -- bgeu sp, ra, 4094
  , (0xfffff537, .UTYPE (0xfffff, reg 10, .LUI))  -- lui a0, 0xfffff
  , (0x12345f97, .UTYPE (0x12345, reg 31, .AUIPC))  -- auipc t6, 0x12345
  , (0x010000ef, .JAL (16, reg 1))  -- jal ra, 16
  , (0x8000006f, .JAL (0x100000, reg 0))  -- jal zero, -1048576
  , (0xfff580e7, .JALR (0xfff, reg 11, reg 1))  -- jalr ra, -1(a1)
  , (0x00008067, .JALR (0, reg 1, reg 0))  -- jalr zero, 0(ra) (ret)
  ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem encodingsDecode (state : Machine) {misa : RegisterType Register.misa}
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ∀ entry ∈ encodings, ext_decode entry.1 state = .ok entry.2 state := by
  decode_table encodings [privilege, landingPad, misaRead, multiply]

-- The same table through the reusable agreement theorems alone, with no
-- fallback to the checked decoder: a regression test for every mnemonic's
-- theorem in `Riscfree.RV32.DecodeClasses`.
theorem encodingsDecodeByClass (state : Machine) {misa : RegisterType Register.misa}
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (multiply : _get_Misa_M misa = 1#1) :
    ∀ entry ∈ encodings, ext_decode entry.1 state = .ok entry.2 state := by
  unfold encodings
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decode_word_class [privilege, landingPad, misaRead, multiply]

theorem encodingsSupported : ∀ entry ∈ encodings, Supported entry.1 entry.2 := by
  decide +kernel

theorem encodingsCover :
    ∀ mnemonic ∈ Mnemonic.all, ∃ entry ∈ encodings,
      (classify entry.1).map Fields.mnemonic = some mnemonic := by
  decide +kernel

-- This concrete machine supplies the common premises for all operand values.
private def decodeWitness : Machine :=
  { (default : Machine) with
    regs := (((∅ : Std.ExtDHashMap Register RegisterType).insert Register.cur_privilege
      .Machine).insert Register.mseccfg (0 : BitVec 64)).insert Register.misa (0x40001100 : BitVec 32) }

theorem encodingsDecodeOnWitness :
    ∀ entry ∈ encodings, ext_decode entry.1 decodeWitness = .ok entry.2 decodeWitness := by
  apply encodingsDecodeByClass (misa := 0x40001100)
  · apply readReg_succ.mpr
    simp [decodeWitness, Std.ExtDHashMap.get?_insert]
  · have configRead : Sail.readReg Register.mseccfg decodeWitness = .ok 0 decodeWitness := by
      apply readReg_succ.mpr
      simp [decodeWitness, Std.ExtDHashMap.get?_insert]
    simp [get_xLPE, configRead]
    decide
  · apply readReg_succ.mpr
    simp [decodeWitness]
  · decide

-- The class tactic refuses a shadowed base AST. The checked fallback still
-- proves the real Sail AST for these words outside the ordinary table domain.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
example (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ext_decode 0x00006013 state = .ok (.ZICBOP (.PREFETCH_I, reg 0, 0)) state := by
  fail_if_success
    have : ext_decode 0x00006013 state = .ok (.ITYPE (0, reg 0, reg 0, .ORI)) state := by
      decode_word_class [privilege, landingPad]
  have _agreement := DecodeClasses.decodePrefetch 0x00006013 state .PREFETCH_I
    (by decide) (by decide) (by rfl)
  decode_word_fast [privilege, landingPad]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
example (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ext_decode 0x00200033 state = .ok (.NTL .NTL_P1) state := by
  fail_if_success
    have : ext_decode 0x00200033 state = .ok (.RTYPE (reg 2, reg 0, reg 0, .ADD)) state := by
      decode_word_class [privilege, landingPad]
  have _agreement := DecodeClasses.decodeNtl 0x00200033 state .NTL_P1
    (by decide) (by decide) (by decide) (by rfl)
  decode_word_fast [privilege, landingPad]

-- With M disabled in `misa`, the class tactic must refuse the DIV theorem.
-- The premises are used only inside `fail_if_success`, hence the `_` names.
example (state : Machine)
    (_privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (_landingPad : get_xLPE .Machine state = .ok false state)
    (_misaRead : Sail.readReg Register.misa state = .ok (0x40000100 : BitVec 32) state) :
    True := by
  fail_if_success
    have : ext_decode 0x02c5c533 state = .ok (.DIV (reg 12, reg 11, reg 10, false)) state := by
      decode_word_class [_privilege, _landingPad, _misaRead]
  trivial

-- Directly constructed words from every excluded family.
def excludedWords : List (BitVec 32) :=
  [ 0x1005a52f, 0x18c5a52f, 0x00c5a52f, 0x08c5a52f  -- lr.w, sc.w, amoadd.w, amoswap.w
  , 0x0005a507, 0x00a5a027, 0x00c58553, 0x60c58543  -- flw, fsw, fadd.s, fmadd.s
  , 0x022180d7, 0x0205e087                          -- vadd.vv, vle32.v
  , 0x00000001, 0x00004501, 0x00008082, 0x00000000  -- c.nop, c.li, c.ret, all zeros
  , 0x0ff0000f, 0x0000100f, 0x8330000f              -- fence, fence.i, fence.tso
  , 0x30059573, 0xc0002573, 0x3002d073              -- csrrw, rdcycle, csrrwi
  , 0x00000073, 0x00100073                          -- ecall, ebreak
  , 0x30200073, 0x10500073, 0x10200073, 0x12000073  -- mret, wfi, sret, sfence.vma
  , 0x0000000b, 0x0000002b, 0x0000005b, 0x0000007b  -- custom-0 to custom-3
  , 0x0005b503, 0x0005e503, 0x00a5b023, 0x0015851b, 0x00c5853b  -- ld, lwu, sd, addiw, addw
  , 0x20c5a533, 0x40c5f533, 0x60259513, 0x28c59533, 0x0ec5d533  -- sh1add, andn, cpop, bset, czero.eqz
  , 0x0215d513, 0x4205d513, 0x0005f567, 0xffffffff  -- srli/srai with bit 25 set, jalr funct3 7, all ones
  ]

-- Split into one goal per word first: deciding the quantified statement as a
-- whole is far slower in the kernel than deciding each word.
theorem excludedRejected : ∀ word ∈ excludedWords, classify word = none := by
  simp only [excludedWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' apply And.intro
  all_goals decide +kernel

-- The trap marker is not one of the 45.
theorem trapNotSupported : classify trapWord = none := by
  decide

open InstructionTests Riscfree.RV32.Witness

private def trapEntry : BitVec 32 × instruction := (trapWord, .ILLEGAL trapWord)
private def initial : Regs := { a0 := 7 }

theorem trapRuns : run 1 (machineOf trapEntry [] initial) = none := by
  let common := platform (entry := trapEntry) (data := []) (initial := initial)
  let entryState : Regs := { initial with pc := 0 }
  have fetched := (common.code entryState ⟨0, by decide⟩ rfl).fetch
    (syncReadPC entryState) (misaAt entryState) (by decide)
  have stopped := trapStops _ fetched (common.privilegeAt entryState) (common.landingPadAt entryState)
  rw [entrySync (entry := trapEntry) (data := []) (initial := initial)] at stopped
  simp [run, stopped]

end InstructionTests.Supported
