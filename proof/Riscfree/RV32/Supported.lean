import Riscfree.RV32.Decode

/-!
# The supported instructions

riscfree supports exactly 45 RV32IM computational instructions: the 37 RV32I
instructions other than `fence`, `ecall`, and `ebreak`, and the eight M
instructions. `docs/supported-instructions.md` lists them, with the execution
environment that the theorems assume.

This module is the allowlist, stated on instruction *words*:

* `classify word` reads the opcode and function fields of a 32-bit word and
  returns its `Fields` (mnemonic, registers, immediate) if the word encodes one
  of the 45 instructions, and `none` otherwise. Everything else is rejected by
  default: compressed, atomic, floating-point, vector, fence, CSR, system,
  privileged, custom, RV64-only, and reserved encodings, and the other
  standard extensions that Sail implements (such as `Zba`, `Zbb`, and
  `Zicond`).
* `ofInstruction` reads the same `Fields` from a Sail AST, and
  `toInstruction` builds the AST back. `ofInstruction_sound` proves that equal
  `Fields` determine the AST, so `Supported word ast` (the two agree) pins the
  AST of a table entry to the bits of its word.
* `excluded word` names the excluded family of an unsupported word, for
  diagnostics.

One word outside the 45 is admitted as a *trap marker*, never as an executed
instruction: `unimp` (`0xc0001073`, `csrrw x0, cycle, x0`), which LLVM emits
for Rust panics and other unreachable paths. Sail decodes it to `ILLEGAL`, and
`illegalStops` proves that a step that fetches it returns `none`. A theorem
that concludes `run n machine = some final` therefore also proves that no
trap is reached. No step theorem executes it.

The linked-code check (`Riscfree.Linked.transfers`) requires `Supported` of
every table entry, so the boundary depends only on the linked bytes: neither
the compiler's target settings, nor inline assembly, nor a hand-written table
can bring another instruction into a verified routine. The drafting script
`lean_table.py` implements the same classification and stops at the first
unsupported word. `Tests/Supported.lean` checks that `classify`, Sail's
decoder, and the drafter agree on encodings of every supported instruction,
and that representative words of every excluded family are rejected.
-/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

inductive Mnemonic where
  | lui | auipc | jal | jalr
  | beq | bne | blt | bge | bltu | bgeu
  | lb | lh | lw | lbu | lhu | sb | sh | sw
  | addi | slti | sltiu | xori | ori | andi | slli | srli | srai
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  deriving DecidableEq, Repr

namespace Mnemonic

def all : List Mnemonic :=
  [lui, auipc, jal, jalr, beq, bne, blt, bge, bltu, bgeu, lb, lh, lw, lbu, lhu, sb, sh, sw,
   addi, slti, sltiu, xori, ori, andi, slli, srli, srai, add, sub, sll, slt, sltu, xor, srl, sra,
   or, and, mul, mulh, mulhsu, mulhu, div, divu, rem, remu]

theorem allLength : all.length = 45 := rfl

theorem allNodup : all.Nodup := by decide

theorem memAll (mnemonic : Mnemonic) : mnemonic ∈ all := by
  cases mnemonic <;> decide

def name : Mnemonic → String
  | lui => "lui" | auipc => "auipc" | jal => "jal" | jalr => "jalr"
  | beq => "beq" | bne => "bne" | blt => "blt" | bge => "bge" | bltu => "bltu" | bgeu => "bgeu"
  | lb => "lb" | lh => "lh" | lw => "lw" | lbu => "lbu" | lhu => "lhu"
  | sb => "sb" | sh => "sh" | sw => "sw"
  | addi => "addi" | slti => "slti" | sltiu => "sltiu" | xori => "xori" | ori => "ori"
  | andi => "andi" | slli => "slli" | srli => "srli" | srai => "srai"
  | add => "add" | sub => "sub" | sll => "sll" | slt => "slt" | sltu => "sltu" | xor => "xor"
  | srl => "srl" | sra => "sra" | or => "or" | and => "and"
  | mul => "mul" | mulh => "mulh" | mulhsu => "mulhsu" | mulhu => "mulhu"
  | div => "div" | divu => "divu" | rem => "rem" | remu => "remu"

end Mnemonic

/-- The operands of a supported instruction. Registers an instruction does not
use, and immediate bits beyond its immediate's width, are zero, so equal
`Fields` mean the same instruction. -/
structure Fields where
  mnemonic : Mnemonic
  rd : BitVec 5 := 0
  rs1 : BitVec 5 := 0
  rs2 : BitVec 5 := 0
  imm : BitVec 21 := 0
  deriving DecidableEq, Repr

private def field (word : BitVec 32) (high low : Nat) : Nat :=
  (word.toNat >>> low) % 2 ^ (high - low + 1)

/-- Classify an instruction word. `none` for every word outside the 45
supported instructions. -/
def classify (word : BitVec 32) : Option Fields :=
  let opcode := field word 6 0
  let rd : BitVec 5 := BitVec.ofNat 5 (field word 11 7)
  let funct3 := field word 14 12
  let rs1 : BitVec 5 := BitVec.ofNat 5 (field word 19 15)
  let rs2 : BitVec 5 := BitVec.ofNat 5 (field word 24 20)
  let funct7 := field word 31 25
  let iImmediate : BitVec 21 := BitVec.ofNat 21 (field word 31 20)
  let sImmediate : BitVec 21 := BitVec.ofNat 21 (field word 31 25 * 32 + field word 11 7)
  let bImmediate : BitVec 21 := BitVec.ofNat 21
    (field word 31 31 * 4096 + field word 7 7 * 2048 + field word 30 25 * 32 + field word 11 8 * 2)
  let jImmediate : BitVec 21 := BitVec.ofNat 21
    (field word 31 31 * 1048576 + field word 19 12 * 4096 + field word 20 20 * 2048 +
      field word 30 21 * 2)
  let uImmediate : BitVec 21 := BitVec.ofNat 21 (field word 31 12)
  match opcode with
  | 0x37 => some { mnemonic := .lui, rd, imm := uImmediate }
  | 0x17 => some { mnemonic := .auipc, rd, imm := uImmediate }
  | 0x6f => some { mnemonic := .jal, rd, imm := jImmediate }
  | 0x67 => if funct3 = 0 then some { mnemonic := .jalr, rd, rs1, imm := iImmediate } else none
  | 0x63 =>
    let branch (mnemonic : Mnemonic) := some { mnemonic, rs1, rs2, imm := bImmediate }
    match funct3 with
    | 0 => branch .beq | 1 => branch .bne | 4 => branch .blt | 5 => branch .bge
    | 6 => branch .bltu | 7 => branch .bgeu | _ => none
  | 0x03 =>
    let load (mnemonic : Mnemonic) := some { mnemonic, rd, rs1, imm := iImmediate }
    match funct3 with
    | 0 => load .lb | 1 => load .lh | 2 => load .lw | 4 => load .lbu | 5 => load .lhu | _ => none
  | 0x23 =>
    let store (mnemonic : Mnemonic) := some { mnemonic, rs1, rs2, imm := sImmediate }
    match funct3 with
    | 0 => store .sb | 1 => store .sh | 2 => store .sw | _ => none
  | 0x13 =>
    let immediate (mnemonic : Mnemonic) := some { mnemonic, rd, rs1, imm := iImmediate }
    let shift (mnemonic : Mnemonic) := some { mnemonic, rd, rs1, imm := BitVec.ofNat 21 (field word 24 20) }
    match funct3, funct7 with
    | 0, _ => immediate .addi | 2, _ => immediate .slti | 3, _ => immediate .sltiu
    | 4, _ => immediate .xori | 6, _ => immediate .ori | 7, _ => immediate .andi
    | 1, 0 => shift .slli | 5, 0 => shift .srli | 5, 0x20 => shift .srai
    | _, _ => none
  | 0x33 =>
    let register (mnemonic : Mnemonic) := some { mnemonic, rd, rs1, rs2 }
    match funct7, funct3 with
    | 0, 0 => register .add | 0x20, 0 => register .sub | 0, 1 => register .sll
    | 0, 2 => register .slt | 0, 3 => register .sltu | 0, 4 => register .xor
    | 0, 5 => register .srl | 0x20, 5 => register .sra | 0, 6 => register .or
    | 0, 7 => register .and
    | 1, 0 => register .mul | 1, 1 => register .mulh | 1, 2 => register .mulhsu
    | 1, 3 => register .mulhu | 1, 4 => register .div | 1, 5 => register .divu
    | 1, 6 => register .rem | 1, 7 => register .remu
    | _, _ => none
  | _ => none

private def regNumber : regidx → BitVec 5
  | .Regidx index => index

private def signedMul (high : VectorHalf) (first second : Signedness) : Option Mnemonic :=
  match high, first, second with
  | .Low, .Signed, .Signed => some .mul
  | .High, .Signed, .Signed => some .mulh
  | .High, .Signed, .Unsigned => some .mulhsu
  | .High, .Unsigned, .Unsigned => some .mulhu
  | _, _, _ => none

/-- The `Fields` of a Sail AST, if it is one of the supported forms in the
canonical shape that Sail's decoder produces. Immediates whose encoding drops
low bits (branches and `jal`) must have those bits clear, and shift amounts
must fit in five bits. -/
def ofInstruction : instruction → Option Fields
  | .UTYPE (imm, rd, .LUI) => some { mnemonic := .lui, rd := regNumber rd, imm := imm.setWidth 21 }
  | .UTYPE (imm, rd, .AUIPC) => some { mnemonic := .auipc, rd := regNumber rd, imm := imm.setWidth 21 }
  | .JAL (imm, rd) =>
    if imm.toNat % 2 = 0 then some { mnemonic := .jal, rd := regNumber rd, imm } else none
  | .JALR (imm, rs1, rd) =>
    some { mnemonic := .jalr, rd := regNumber rd, rs1 := regNumber rs1, imm := imm.setWidth 21 }
  | .BTYPE (imm, rs2, rs1, op) =>
    if imm.toNat % 2 = 0 then
      let mnemonic := match op with
        | .BEQ => Mnemonic.beq | .BNE => .bne | .BLT => .blt | .BGE => .bge | .BLTU => .bltu
        | .BGEU => .bgeu
      some { mnemonic, rs1 := regNumber rs1, rs2 := regNumber rs2, imm := imm.setWidth 21 }
    else none
  | .LOAD (imm, rs1, rd, unsigned, width) =>
    let mnemonic : Option Mnemonic := match unsigned, width with
      | false, 1 => some .lb | false, 2 => some .lh | false, 4 => some .lw
      | true, 1 => some .lbu | true, 2 => some .lhu | _, _ => none
    mnemonic.map fun mnemonic =>
      { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, imm := imm.setWidth 21 }
  | .STORE (imm, rs2, rs1, width) =>
    let mnemonic : Option Mnemonic := match width with
      | 1 => some .sb | 2 => some .sh | 4 => some .sw | _ => none
    mnemonic.map fun mnemonic =>
      { mnemonic, rs1 := regNumber rs1, rs2 := regNumber rs2, imm := imm.setWidth 21 }
  | .ITYPE (imm, rs1, rd, op) =>
    let mnemonic := match op with
      | .ADDI => Mnemonic.addi | .SLTI => .slti | .SLTIU => .sltiu | .XORI => .xori
      | .ORI => .ori | .ANDI => .andi
    some { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, imm := imm.setWidth 21 }
  | .SHIFTIOP (shift, rs1, rd, op) =>
    if shift.toNat < 32 then
      let mnemonic := match op with | .SLLI => Mnemonic.slli | .SRLI => .srli | .SRAI => .srai
      some { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, imm := shift.setWidth 21 }
    else none
  | .RTYPE (rs2, rs1, rd, op) =>
    let mnemonic := match op with
      | .ADD => Mnemonic.add | .SUB => .sub | .SLL => .sll | .SLT => .slt | .SLTU => .sltu
      | .XOR => .xor | .SRL => .srl | .SRA => .sra | .OR => .or | .AND => .and
    some { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, rs2 := regNumber rs2 }
  | .MUL (rs2, rs1, rd, op) =>
    (signedMul op.result_part op.signed_rs1 op.signed_rs2).map fun mnemonic =>
      { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, rs2 := regNumber rs2 }
  | .DIV (rs2, rs1, rd, unsigned) =>
    let mnemonic : Mnemonic := if unsigned then .divu else .div
    some { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, rs2 := regNumber rs2 }
  | .REM (rs2, rs1, rd, unsigned) =>
    let mnemonic : Mnemonic := if unsigned then .remu else .rem
    some { mnemonic, rd := regNumber rd, rs1 := regNumber rs1, rs2 := regNumber rs2 }
  | _ => none

/-- The Sail AST of supported `Fields`. -/
def toInstruction (fields : Fields) : instruction :=
  let { mnemonic, rd, rs1, rs2, imm } := fields
  let rd := reg rd
  let rs1 := reg rs1
  let rs2 := reg rs2
  let mulOp (high : VectorHalf) (first second : Signedness) : mul_op :=
    { result_part := high, signed_rs1 := first, signed_rs2 := second }
  match mnemonic with
  | .lui => .UTYPE (imm.setWidth 20, rd, .LUI)
  | .auipc => .UTYPE (imm.setWidth 20, rd, .AUIPC)
  | .jal => .JAL (imm, rd)
  | .jalr => .JALR (imm.setWidth 12, rs1, rd)
  | .beq => .BTYPE (imm.setWidth 13, rs2, rs1, .BEQ)
  | .bne => .BTYPE (imm.setWidth 13, rs2, rs1, .BNE)
  | .blt => .BTYPE (imm.setWidth 13, rs2, rs1, .BLT)
  | .bge => .BTYPE (imm.setWidth 13, rs2, rs1, .BGE)
  | .bltu => .BTYPE (imm.setWidth 13, rs2, rs1, .BLTU)
  | .bgeu => .BTYPE (imm.setWidth 13, rs2, rs1, .BGEU)
  | .lb => .LOAD (imm.setWidth 12, rs1, rd, false, 1)
  | .lh => .LOAD (imm.setWidth 12, rs1, rd, false, 2)
  | .lw => .LOAD (imm.setWidth 12, rs1, rd, false, 4)
  | .lbu => .LOAD (imm.setWidth 12, rs1, rd, true, 1)
  | .lhu => .LOAD (imm.setWidth 12, rs1, rd, true, 2)
  | .sb => .STORE (imm.setWidth 12, rs2, rs1, 1)
  | .sh => .STORE (imm.setWidth 12, rs2, rs1, 2)
  | .sw => .STORE (imm.setWidth 12, rs2, rs1, 4)
  | .addi => .ITYPE (imm.setWidth 12, rs1, rd, .ADDI)
  | .slti => .ITYPE (imm.setWidth 12, rs1, rd, .SLTI)
  | .sltiu => .ITYPE (imm.setWidth 12, rs1, rd, .SLTIU)
  | .xori => .ITYPE (imm.setWidth 12, rs1, rd, .XORI)
  | .ori => .ITYPE (imm.setWidth 12, rs1, rd, .ORI)
  | .andi => .ITYPE (imm.setWidth 12, rs1, rd, .ANDI)
  | .slli => .SHIFTIOP (imm.setWidth 6, rs1, rd, .SLLI)
  | .srli => .SHIFTIOP (imm.setWidth 6, rs1, rd, .SRLI)
  | .srai => .SHIFTIOP (imm.setWidth 6, rs1, rd, .SRAI)
  | .add => .RTYPE (rs2, rs1, rd, .ADD)
  | .sub => .RTYPE (rs2, rs1, rd, .SUB)
  | .sll => .RTYPE (rs2, rs1, rd, .SLL)
  | .slt => .RTYPE (rs2, rs1, rd, .SLT)
  | .sltu => .RTYPE (rs2, rs1, rd, .SLTU)
  | .xor => .RTYPE (rs2, rs1, rd, .XOR)
  | .srl => .RTYPE (rs2, rs1, rd, .SRL)
  | .sra => .RTYPE (rs2, rs1, rd, .SRA)
  | .or => .RTYPE (rs2, rs1, rd, .OR)
  | .and => .RTYPE (rs2, rs1, rd, .AND)
  | .mul => .MUL (rs2, rs1, rd, mulOp .Low .Signed .Signed)
  | .mulh => .MUL (rs2, rs1, rd, mulOp .High .Signed .Signed)
  | .mulhsu => .MUL (rs2, rs1, rd, mulOp .High .Signed .Unsigned)
  | .mulhu => .MUL (rs2, rs1, rd, mulOp .High .Unsigned .Unsigned)
  | .div => .DIV (rs2, rs1, rd, false)
  | .divu => .DIV (rs2, rs1, rd, true)
  | .rem => .REM (rs2, rs1, rd, false)
  | .remu => .REM (rs2, rs1, rd, true)

private theorem regNumberReg (register : regidx) : reg (regNumber register) = register := by
  cases register
  rfl

/-- Equal `Fields` determine the AST: `ofInstruction` loses nothing. -/
theorem ofInstruction_sound {ast : instruction} {fields : Fields}
    (read : ofInstruction ast = some fields) : toInstruction fields = ast := by
  cases ast with
  | UTYPE operands =>
    obtain ⟨imm, rd, op⟩ := operands
    cases op <;> simp only [ofInstruction, Option.some.injEq] at read <;> subst read <;>
      simp [toInstruction, regNumberReg]
  | JAL operands =>
    obtain ⟨imm, rd⟩ := operands
    simp only [ofInstruction] at read
    split at read
    · simp only [Option.some.injEq] at read
      subst read
      simp [toInstruction, regNumberReg]
    · cases read
  | JALR operands =>
    obtain ⟨imm, rs1, rd⟩ := operands
    simp only [ofInstruction, Option.some.injEq] at read
    subst read
    simp [toInstruction, regNumberReg]
  | BTYPE operands =>
    obtain ⟨imm, rs2, rs1, op⟩ := operands
    simp only [ofInstruction] at read
    split at read
    · simp only [Option.some.injEq] at read
      subst read
      cases op <;> simp [toInstruction, regNumberReg]
    · cases read
  | LOAD operands =>
    obtain ⟨imm, rs1, rd, unsigned, width⟩ := operands
    simp only [ofInstruction] at read
    split at read <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at read <;> subst read <;> simp_all [toInstruction, regNumberReg]
  | STORE operands =>
    obtain ⟨imm, rs2, rs1, width⟩ := operands
    simp only [ofInstruction] at read
    split at read <;> simp only [Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at read <;> subst read <;> simp_all [toInstruction, regNumberReg]
  | ITYPE operands =>
    obtain ⟨imm, rs1, rd, op⟩ := operands
    simp only [ofInstruction, Option.some.injEq] at read
    subst read
    cases op <;> simp [toInstruction, regNumberReg]
  | SHIFTIOP operands =>
    obtain ⟨shift, rs1, rd, op⟩ := operands
    simp only [ofInstruction] at read
    split at read
    · simp only [Option.some.injEq] at read
      subst read
      cases op <;> simp [toInstruction, regNumberReg]
    · cases read
  | RTYPE operands =>
    obtain ⟨rs2, rs1, rd, op⟩ := operands
    simp only [ofInstruction, Option.some.injEq] at read
    subst read
    cases op <;> simp [toInstruction, regNumberReg]
  | MUL operands =>
    obtain ⟨rs2, rs1, rd, ⟨high, first, second⟩⟩ := operands
    simp only [ofInstruction] at read
    cases high <;> cases first <;> cases second <;>
      simp only [signedMul, Option.map_some, Option.map_none, Option.some.injEq,
        reduceCtorEq] at read <;> subst read <;> simp [toInstruction, regNumberReg]
  | DIV operands =>
    obtain ⟨rs2, rs1, rd, unsigned⟩ := operands
    simp only [ofInstruction, Option.some.injEq] at read
    subst read
    cases unsigned <;> simp [toInstruction, regNumberReg]
  | REM operands =>
    obtain ⟨rs2, rs1, rd, unsigned⟩ := operands
    simp only [ofInstruction, Option.some.injEq] at read
    subst read
    cases unsigned <;> simp [toInstruction, regNumberReg]
  | _ => cases read

/-- A table entry is supported when its word is one of the 45 instructions and
its AST has exactly the word's fields. -/
def Supported (word : BitVec 32) (ast : instruction) : Prop :=
  ∃ fields, classify word = some fields ∧ ofInstruction ast = some fields

/-- `Supported`, computed. The linked-code check runs this. -/
def supportedCheck (word : BitVec 32) (ast : instruction) : Bool :=
  match classify word, ofInstruction ast with
  | some classified, some read => decide (classified = read)
  | _, _ => false

theorem supportedCheck_iff {word : BitVec 32} {ast : instruction} :
    supportedCheck word ast = true ↔ Supported word ast := by
  unfold supportedCheck Supported
  cases classify word <;> cases ofInstruction ast <;> simp [eq_comm]

instance (word : BitVec 32) (ast : instruction) : Decidable (Supported word ast) :=
  decidable_of_iff _ supportedCheck_iff

theorem Supported.ast {word : BitVec 32} {ast : instruction} (supported : Supported word ast) :
    ∃ fields, classify word = some fields ∧ toInstruction fields = ast := by
  obtain ⟨fields, classified, read⟩ := supported
  exact ⟨fields, classified, ofInstruction_sound read⟩

/-- `unimp`, which Sail decodes as an illegal instruction. -/
def trapWord : BitVec 32 := 0xc0001073

/-- A table entry for the trap marker: `unimp` with the AST Sail decodes it to. -/
def isTrapEntry (word : BitVec 32) (ast : instruction) : Bool :=
  word == trapWord && match ast with
    | .ILLEGAL decoded => decoded == word
    | _ => false

/-- An illegal instruction stops a run: `step` fails, so `run` returns `none`. -/
theorem illegalStops (state : Machine) (word : BitVec 32)
    (fetched : fetch () state = .ok (.F_Base word) state)
    (decoded : ext_decode word state = .ok (.ILLEGAL word) state) :
    step state = none := by
  simp only [step, fetched, decoded]
  simp only [execute_instruction, execute, execute_ILLEGAL]
  split
  · rename_i executed retiring
    exfalso
    revert retiring
    simp only [bind, EStateM.bind, pure, EStateM.pure]
    split <;> (try split) <;> simp
  · rfl

/-- The excluded family of an unsupported word, for diagnostics. -/
def excluded (word : BitVec 32) : String :=
  let opcode := field word 6 0
  let funct3 := field word 14 12
  if word.toNat % 4 != 3 then "a compressed (16-bit) instruction"
  else match opcode with
  | 0x2f => "an atomic or reservation instruction (A extension)"
  | 0x07 | 0x27 => "a floating-point or vector load or store"
  | 0x43 | 0x47 | 0x4b | 0x4f | 0x53 => "a floating-point instruction"
  | 0x57 => "a vector instruction"
  | 0x0f => if funct3 = 1 then "an instruction fence (fence.i)" else "a memory fence"
  | 0x73 =>
    if funct3 = 0 then
      match field word 31 20 with
      | 0 => "a system call (ecall)"
      | 1 => "a breakpoint (ebreak)"
      | _ => "a privileged or system instruction"
    else "a CSR instruction"
  | 0x0b | 0x2b | 0x5b | 0x7b => "a custom instruction"
  | 0x1b | 0x3b => "an RV64-only instruction"
  | _ => "an instruction outside the supported RV32IM subset (another extension, or a \
      reserved or unknown encoding)"

end Riscfree.RV32
