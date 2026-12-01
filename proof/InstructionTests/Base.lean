import Riscfree.RV32.Instructions
import InstructionTests.Subword

/-! Concrete witness runs for the base instructions outside the other test modules. -/

namespace InstructionTests.Base

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Witness InstructionTests

private def initial : Regs := { a0 := 7, a1 := 9, a2 := 5 }

private def result (value : BitVec 32) : Regs :=
  { initial with pc := returnTo - codeBase, a0 := value }

private def addEntry : BitVec 32 × instruction :=
  (0x00c58533, .RTYPE (reg 12, reg 11, reg 10, .ADD))

theorem addRuns : run 2 (machineOf addEntry [] initial) =
    some (sync codeBase (machineOf addEntry [] initial) (result 14)) := by
  refine runOne (next := { initial with pc := 4, a0 := 14 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.add fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def subEntry : BitVec 32 × instruction :=
  (0x40c58533, .RTYPE (reg 12, reg 11, reg 10, .SUB))

theorem subRuns : run 2 (machineOf subEntry [] initial) =
    some (sync codeBase (machineOf subEntry [] initial) (result 4)) := by
  refine runOne (next := { initial with pc := 4, a0 := 4 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.sub fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def andEntry : BitVec 32 × instruction :=
  (0x00c5f533, .RTYPE (reg 12, reg 11, reg 10, .AND))

theorem andRuns : run 2 (machineOf andEntry [] initial) =
    some (sync codeBase (machineOf andEntry [] initial) (result 1)) := by
  refine runOne (next := { initial with pc := 4, a0 := 1 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.and fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def xorEntry : BitVec 32 × instruction :=
  (0x00c5c533, .RTYPE (reg 12, reg 11, reg 10, .XOR))

theorem xorRuns : run 2 (machineOf xorEntry [] initial) =
    some (sync codeBase (machineOf xorEntry [] initial) (result 12)) := by
  refine runOne (next := { initial with pc := 4, a0 := 12 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.xor fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def mulEntry : BitVec 32 × instruction :=
  (0x02c58533, .MUL (reg 12, reg 11, reg 10, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mulRuns : run 2 (machineOf mulEntry [] initial) =
    some (sync codeBase (machineOf mulEntry [] initial) (result 45)) := by
  refine runOne (next := { initial with pc := 4, a0 := 45 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad misa
    change encdec_backwards 0x02c58533 state =
      .ok (.MUL (reg 12, reg 11, reg 10,
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) state
    have multiply : _get_Misa_M misaValue = 1#1 := by decide
    decode_word [privilege, landingPad, misa, multiply]
  · intro fetched decoded
    exact Step.mul fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def addiEntry : BitVec 32 × instruction :=
  (0xffd58513, .ITYPE (0xffd, reg 11, reg 10, .ADDI))

theorem addiRuns : run 2 (machineOf addiEntry [] initial) =
    some (sync codeBase (machineOf addiEntry [] initial) (result 6)) := by
  refine runOne (next := { initial with pc := 4, a0 := 6 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.addi fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def andiEntry : BitVec 32 × instruction :=
  (0x0075f513, .ITYPE (7, reg 11, reg 10, .ANDI))

theorem andiRuns : run 2 (machineOf andiEntry [] initial) =
    some (sync codeBase (machineOf andiEntry [] initial) (result 1)) := by
  refine runOne (next := { initial with pc := 4, a0 := 1 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.andi fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def xoriEntry : BitVec 32 × instruction :=
  (0x0075c513, .ITYPE (7, reg 11, reg 10, .XORI))

theorem xoriRuns : run 2 (machineOf xoriEntry [] initial) =
    some (sync codeBase (machineOf xoriEntry [] initial) (result 14)) := by
  refine runOne (next := { initial with pc := 4, a0 := 14 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.xori fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def slliEntry : BitVec 32 × instruction :=
  (0x01f59513, .SHIFTIOP (31, reg 11, reg 10, .SLLI))

theorem slliRuns : run 2 (machineOf slliEntry [] initial) =
    some (sync codeBase (machineOf slliEntry [] initial) (result 0x80000000)) := by
  refine runOne (next := { initial with pc := 4, a0 := 0x80000000 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.slli fetched decoded (syncRead _ (by decide)) (by decide) (by advance [viewPc])

private def luiEntry : BitVec 32 × instruction :=
  (0x12345537, .UTYPE (0x12345, reg 10, .LUI))

theorem luiRuns : run 2 (machineOf luiEntry [] initial) =
    some (sync codeBase (machineOf luiEntry [] initial) (result 0x12345000)) := by
  refine runOne (next := { initial with pc := 4, a0 := 0x12345000 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.lui fetched decoded (by decide) (by advance [viewPc])

private def auipcEntry : BitVec 32 × instruction :=
  (0x12345517, .UTYPE (0x12345, reg 10, .AUIPC))

theorem auipcRuns : run 2 (machineOf auipcEntry [] initial) =
    some (sync codeBase (machineOf auipcEntry [] initial) (result 0x12346000)) := by
  refine runOne (next := { initial with pc := 4, a0 := 0x12346000 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.auipc fetched decoded (by decide) (by advance [viewPc])

private def nopEntry : BitVec 32 × instruction :=
  (0x00000013, .ITYPE (0, reg 0, reg 0, .ADDI))

theorem nopRuns : run 2 (machineOf nopEntry [] initial) =
    some (sync codeBase (machineOf nopEntry [] initial) (result 7)) := by
  refine runOne (next := { initial with pc := 4, a0 := 7 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.nop fetched decoded (by advance [viewPc])

private def jalEntry : BitVec 32 × instruction :=
  (0x0040006f, .JAL (4, reg 0))

theorem jalRuns : run 2 (machineOf jalEntry [] initial) =
    some (sync codeBase (machineOf jalEntry [] initial) (result 7)) := by
  refine runOne (next := { initial with pc := 4, a0 := 7 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.jal fetched decoded (misaAt _) (by decide) (by advance [viewPc])

private def bneEntry : BitVec 32 × instruction :=
  (0x00c59263, .BTYPE (4, reg 12, reg 11, .BNE))

theorem bneRuns : run 2 (machineOf bneEntry [] initial) =
    some (sync codeBase (machineOf bneEntry [] initial) (result 7)) := by
  refine runOne (next := { initial with pc := 4, a0 := 7 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.bne fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide)) (misaAt _) (by decide) (by advance [viewPc, initial])


private def jalLinkEntry : BitVec 32 × instruction := (0x0040056f, .JAL (4, reg 10))

theorem jalLinkRuns : run 2 (machineOf jalLinkEntry [] initial) =
    some (sync codeBase (machineOf jalLinkEntry [] initial) (result 0x1004)) := by
  refine runOne (next := { initial with pc := 4, a0 := 0x1004 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    exact Step.jalLink fetched decoded (misaAt _) (by decide) (by decide) rfl
      (fun other _ => by fin_cases other <;> rfl)

private def wordData : List (Nat × BitVec 32) := [(0x3000, 0x11223344)]
private def pointer : Regs := { a1 := 0x3000, a0 := 0x89abcdef }
private def lwEntry : BitVec 32 × instruction := (0x0005a503, .LOAD (0, reg 11, reg 10, false, 4))
private def swEntry : BitVec 32 × instruction := (0x00a5a023, .STORE (0, reg 10, reg 11, 4))

theorem lwRuns : run 2 (machineOf lwEntry wordData pointer) =
    some (sync codeBase (machineOf lwEntry wordData pointer)
      { pointer with pc := returnTo - codeBase, a0 := 0x11223344 }) := by
  refine runOne (next := { pointer with pc := 4, a0 := 0x11223344 }) ?_ (by decide) ?_ rfl
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    have read := (mode (program lwEntry) wordData (argumentsValid pointer)).toMachineState.loadWord
      (base := codeBase) pointer (codeBase + 4) 0 0x3000 0x11223344
      [wholeSpaceRegion] wholeSpaceRegion Subword.regionsRead
      (wholeSpaceMatches 0x3000 4 (by decide) (by decide)) rfl (by decide)
      (Subword.dataWordAt (by decide))
    exact Step.lw fetched decoded (syncRead _ (by decide)) read (by decide) (by advance [viewPc])

set_option maxHeartbeats 2000000 in
theorem swRuns : ∃ final, run 2 (machineOf swEntry wordData pointer) = some final ∧
    WordAt final.mem 0x3000 0x89abcdef := by
  refine ⟨_, Subword.runOneStore (next := { pointer with pc := 4 })
    (memory := storeWord (machineOf swEntry wordData pointer).mem 0x3000 0x89abcdef)
    ?_ (by decide) ?_ rfl ?_, ?_⟩
  · intro state privilege landingPad _
    show encdec_backwards _ _ = _
    decode_word [privilege, landingPad]
  · intro fetched decoded
    have write := (mode (program swEntry) wordData (argumentsValid pointer)).toMachineState.storeWord
      (base := codeBase) pointer (codeBase + 4) 0x3000 0x89abcdef
      [wholeSpaceRegion] wholeSpaceRegion Subword.regionsRead
      (wholeSpaceMatches 0x3000 4 (by decide) (by decide)) rfl (by decide)
    have stepped := Step.sw (pointer := 0x3000) (value := 0x89abcdef)
      (next := { pointer with pc := 4 }) fetched decoded
      (syncRead _ (by decide)) (syncRead _ (by decide)) write (by advance [viewPc])
    exact stepped
  · intro byte _ inCode
    have codeEnd : codeBase.toNat + 4 * (program swEntry).length = 0x1008 := rfl
    rw [codeEnd] at inCode
    exact storeWordOutside _ _ _ _ (by omega)
  · exact wordAtStore (machineOf swEntry wordData pointer).mem 0x3000 0x89abcdef

private def mixedTable : List (BitVec 32 × instruction) :=
  [(trapWord, .ILLEGAL trapWord), (0x00008067, .JALR (0, reg 1, reg 0))]

theorem mixedTableDecodes (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ∀ entry ∈ mixedTable, entry.1 ≠ trapWord → ext_decode entry.1 state = .ok entry.2 state := by
  decode_table_without_traps mixedTable [privilege, landingPad]

end InstructionTests.Base
