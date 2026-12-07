import Riscfree.RV32.Effects
import Riscfree.StateRun
import Lean

/-!
Exact Sail decoding of the uncompressed RV32IM encoding classes. The
theorems expose dispatch and extension-state premises and leave operand
fields symbolic. The original Sail decoder determines the result and its
priority over any later patterns.
-/

namespace Riscfree.RV32.DecodeClasses

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree Riscfree.RV32

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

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

private theorem sliceSlice {word : BitVec 32} {start width offset length : Nat}
    (contained : offset + length ≤ width) :
    (word.extractLsb' start width).extractLsb' offset length =
      word.extractLsb' (start + offset) length := by
  ext bit hbit
  simp [show bit + offset < width by omega, Nat.add_assoc, Nat.add_comm offset bit]

private theorem project {word : BitVec 32} {start width offset length : Nat}
    {value : BitVec width} (field : word.extractLsb' start width = value)
    (contained : offset + length ≤ width) :
    word.extractLsb' (start + offset) length = value.extractLsb' offset length := by
  rw [← sliceSlice contained, field]

private theorem reject {word : BitVec 32} {start width offset length : Nat}
    {literal : BitVec width} {value : BitVec length}
    (field : word.extractLsb' (start + offset) length = value)
    (contained : offset + length ≤ width)
    (different : literal.extractLsb' offset length ≠ value) :
    (word.extractLsb' start width == literal) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro equality
  apply different
  rw [← equality, sliceSlice contained, field]

private theorem nonPrefix {word : BitVec 32} {literal : BitVec 32}
    (reject : (word.extractLsb' 0 32 == literal) = false) : (word == literal) = false := by
  simpa only [BitVec.extractLsb'_eq_self] using reject

private theorem mEnabled (state : Machine) {misa : RegisterType Register.misa}
    (read : Sail.readReg Register.misa state = .ok misa state)
    (enabled : _get_Misa_M misa = 1#1) :
    currentlyEnabled .Ext_M state = .ok true state := by
  simp only [currentlyEnabled.eq_57, hartSupports.eq_1, bind_run, pure_run,
    continueWith_ok, read, enabled, Bool.true_and, BEq.rfl]

private theorem mmulEnabled (state : Machine)
    (enabled : currentlyEnabled .Ext_M state = .ok true state) :
    currentlyEnabled .Ext_Zmmul state = .ok true state := by
  simp only [currentlyEnabled.eq_58, bind_run, pure_run, continueWith_ok, enabled, Bool.or_true]

/-- The first Sail pattern shadows ORI in precisely these cases. -/
def prefetchGuard (word : BitVec 32) : Bool :=
  encdec_cbop_zicbop_backwards_matches (word.extractLsb' 20 5) &&
    (word.extractLsb' 0 15 == 0x6013#15)

/-- The second Sail pattern shadows ADD in precisely these cases. On the
ADD class, funct7 is already zero. -/
def ntlGuard (word : BitVec 32) : Bool :=
  encdec_ntl_backwards_matches (word.extractLsb' 20 5) &&
    (word.extractLsb' 0 20 == 0x33#20)

private theorem shiftBit (word : BitVec 32) :
    Sail.BitVec.access (word.extractLsb' 20 6) 5 = word.extractLsb' 25 1 := by
  ext bit bound
  have : bit = 0 := by omega
  subst bit
  simp [Sail.BitVec.access, BitVec.getElem_extractLsb']

open Lean Elab Tactic in
private def numeral (value : Nat) : TSyntax `num :=
  ⟨Syntax.mkNumLit (toString value)⟩

-- The comparisons in Sail before the REM branch. This only guides proof search:
-- every projection and rejection is proved locally, and simp checks the full
-- decoder including its branch order.
private def earlierComparisons : List (Nat × Nat × Nat) :=
  [(0, 7, 0x3), (0, 7, 0xf), (0, 7, 0x13), (0, 7, 0x1b), (0, 7, 0x23),
   (0, 7, 0x2f), (0, 7, 0x33), (0, 7, 0x3b), (0, 7, 0x63), (0, 7, 0x67),
   (0, 7, 0x6f),
   (0, 12, 0x17),
   (0, 15, 0x73), (0, 15, 0x6013),
   (0, 20, 0x33),
   (0, 32, 0x73), (0, 32, 0x100073), (0, 32, 0x100000f), (0, 32, 0x10200073), (0, 32, 0x10500073),
   (0, 32, 0x30200073), (0, 32, 0x8330000f),
   (12, 3, 0x0), (12, 3, 0x1), (12, 3, 0x2), (12, 3, 0x3), (12, 3, 0x4),
   (12, 3, 0x5), (12, 3, 0x6), (12, 3, 0x7),
   (13, 2, 0x2), (13, 2, 0x3),
   (14, 1, 0x0),
   (20, 5, 0x0),
   (25, 7, 0x0), (25, 7, 0x1), (25, 7, 0x9), (25, 7, 0x20),
   (26, 6, 0x0), (26, 6, 0x10),
   (27, 5, 0x2), (27, 5, 0x3)]

declare_syntax_cat decodeField
syntax "(" ident "," num "," num "," num ")" : decodeField

open Lean Elab Tactic in
elab "prove_rv32im_decode" word:ident state:ident privilege:ident landingPad:ident
     "[" fields:decodeField,* "]"
     "using" "[" extra:term,* "]" : tactic => do
  let fields : Array (TSyntax `ident × Nat × Nat × Nat) ← fields.getElems.mapM fun field => do
    let `(decodeField| ($proof:ident, $start:num, $width:num, $value:num)) := field
      | throwUnsupportedSyntax
    return (proof, start.getNat, width.getNat, value.getNat)
  let mut facts := extra.getElems
  let mut fixed : Array (Nat × Nat) := #[]
  let guards := earlierComparisons.map fun (comparison : Nat × Nat × Nat) =>
    (comparison.1, comparison.2.1)
  -- LOAD and STORE use subfields of funct3. RV32 shifts also test bit 25.
  let slices := (guards ++ [(12, 1), (12, 2), (25, 1)]).eraseDups
  for (start, width) in slices do
    if fields.any (fun (_, fieldStart, fieldWidth, _) =>
        start == fieldStart && width == fieldWidth) then
      continue
    if let some (proof, fieldStart, _, value) := fields.find? (fun (_, fieldStart, fieldWidth, _) =>
        fieldStart ≤ start && start + width ≤ fieldStart + fieldWidth) then
      let name := mkIdent (Name.mkSimple s!"project{start}x{width}")
      let offset := start - fieldStart
      let startTerm := numeral start
      let widthTerm := numeral width
      let valueTerm := numeral ((value >>> offset) % (2 ^ width))
      let offsetTerm := numeral offset
      evalTactic (← `(tactic|
        have $name : BitVec.extractLsb' $startTerm $widthTerm $word = BitVec.ofNat $widthTerm $valueTerm :=
          project (offset := $offsetTerm) $proof (by decide)))
      facts := facts.push (← `($name:ident))
      fixed := fixed.push (start, width)
  for (proof, start, width, _) in fields do
    facts := facts.push (← `($proof:ident))
    fixed := fixed.push (start, width)
  for (start, width, literal) in earlierComparisons do
    if fixed.contains (start, width) then
      continue
    for (proof, fieldStart, fieldWidth, value) in fields do
      let overlapStart := max start fieldStart
      let overlapEnd := min (start + width) (fieldStart + fieldWidth)
      if overlapStart ≥ overlapEnd then
        continue
      let overlapWidth := overlapEnd - overlapStart
      let fieldOffset := overlapStart - fieldStart
      let literalOffset := overlapStart - start
      if (value >>> fieldOffset) % (2 ^ overlapWidth) ==
          (literal >>> literalOffset) % (2 ^ overlapWidth) then
        continue
      let lengthTerm := numeral overlapWidth
      let fieldOffsetTerm := numeral fieldOffset
      let projected ← if fieldOffset == 0 && overlapWidth == fieldWidth then
        `($proof:ident)
      else
        `(project (offset := $fieldOffsetTerm) (length := $lengthTerm) $proof (by decide))
      let offsetTerm := numeral literalOffset
      let checked ← `(reject (offset := $offsetTerm) $projected (by decide) (by decide))
      let startTerm := numeral start
      let widthTerm := numeral width
      let literalTerm := numeral literal
      let name := mkIdent (Name.mkSimple s!"reject{start}x{width}x{literal}")
      if width == 32 then
        evalTactic (← `(tactic|
          have $name : ($word == BitVec.ofNat $widthTerm $literalTerm) = false := nonPrefix $checked))
      else
        evalTactic (← `(tactic|
          have $name : (BitVec.extractLsb' $startTerm $widthTerm $word == BitVec.ofNat $widthTerm $literalTerm) =
            false := $checked))
      facts := facts.push (← `($name:ident))
      break
  let rules ← facts.mapM fun fact => `(Lean.Parser.Tactic.simpLemma| $fact:term)
  let rules : Array (TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase,
    `Lean.Parser.Tactic.simpLemma]) := rules.map fun rule => ⟨rule.raw⟩
  evalTactic (← `(tactic| (
    have filp := filpDisabled $state $privilege $landingPad
    unfold ext_decode encdec_backwards
    -- The same finite list of guards serves every path.
    set_option linter.unusedSimpArgs false in
    simp only [filp, currentlyEnabled.eq_47, hartSupports.eq_21, regMatches, regDecode, extractNat,
      Nat.reduceSub, Nat.reduceAdd, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, Bool.or_true, Bool.true_or, Bool.or_false, BitVec.reduceBEq,
      ↓reduceIte, ↓reduceDIte, ↓bind_run, ↓pure_run, ↓continueWith_ok, ↓ite_run, ↓dite_run,
      $rules,*])))

theorem decodeLUI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 55#7) :
    ext_decode word state =
      .ok (.UTYPE (word.extractLsb' 12 20, .Regidx (word.extractLsb' 7 5), .LUI)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x37)]
    using [(show encdec_uop_backwards_matches 55#7 = true from by decide),
      (show encdec_uop_backwards 55#7 = pure .LUI from rfl)]

theorem decodeAUIPC (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 23#7) :
    ext_decode word state =
      .ok (.UTYPE (word.extractLsb' 12 20, .Regidx (word.extractLsb' 7 5), .AUIPC)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x17)]
    using [(show encdec_uop_backwards_matches 23#7 = true from by decide),
      (show encdec_uop_backwards 23#7 = pure .AUIPC from rfl)]

theorem decodeJAL (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 111#7) :
    ext_decode word state =
      .ok (.JAL ((((word.extractLsb' 31 1 ++ word.extractLsb' 12 8) ++ word.extractLsb' 20 1) ++
        word.extractLsb' 21 10) ++ 0#1, .Regidx (word.extractLsb' 7 5))) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x6f)]
    using [(show encdec_uop_backwards_matches 111#7 = false from by decide)]

theorem decodeJALR (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 103#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    ext_decode word state =
      .ok (.JALR (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5))) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x67), (funct3, 12, 3, 0x0)]
    using [(show encdec_uop_backwards_matches 103#7 = false from by decide)]

theorem decodeBEQ (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BEQ)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x0)]
    using [(show encdec_bop_backwards_matches 0#3 = true from by decide),
      (show encdec_bop_backwards 0#3 = pure .BEQ from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeBNE (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 1#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BNE)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x1)]
    using [(show encdec_bop_backwards_matches 1#3 = true from by decide),
      (show encdec_bop_backwards 1#3 = pure .BNE from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeBLT (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 4#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BLT)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x4)]
    using [(show encdec_bop_backwards_matches 4#3 = true from by decide),
      (show encdec_bop_backwards 4#3 = pure .BLT from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeBGE (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 5#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BGE)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x5)]
    using [(show encdec_bop_backwards_matches 5#3 = true from by decide),
      (show encdec_bop_backwards 5#3 = pure .BGE from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeBLTU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 6#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BLTU)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x6)]
    using [(show encdec_bop_backwards_matches 6#3 = true from by decide),
      (show encdec_bop_backwards 6#3 = pure .BLTU from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeBGEU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 99#7)
    (funct3 : word.extractLsb' 12 3 = 7#3) :
    ext_decode word state =
      .ok (.BTYPE ((((word.extractLsb' 31 1 ++ word.extractLsb' 7 1) ++ word.extractLsb' 25 6) ++
        word.extractLsb' 8 4) ++ 0#1, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), .BGEU)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x63), (funct3, 12, 3, 0x7)]
    using [(show encdec_bop_backwards_matches 7#3 = true from by decide),
      (show encdec_bop_backwards 7#3 = pure .BGEU from rfl),
      (show encdec_uop_backwards_matches 99#7 = false from by decide)]

theorem decodeADDI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .ADDI)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x0)]
    using [(show encdec_iop_backwards_matches 0#3 = true from by decide),
      (show encdec_iop_backwards 0#3 = pure .ADDI from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeSLTI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 2#3) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLTI)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x2)]
    using [(show encdec_iop_backwards_matches 2#3 = true from by decide),
      (show encdec_iop_backwards 2#3 = pure .SLTI from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeSLTIU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 3#3) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLTIU)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x3)]
    using [(show encdec_iop_backwards_matches 3#3 = true from by decide),
      (show encdec_iop_backwards 3#3 = pure .SLTIU from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeXORI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 4#3) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .XORI)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x4)]
    using [(show encdec_iop_backwards_matches 4#3 = true from by decide),
      (show encdec_iop_backwards 4#3 = pure .XORI from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeORI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 6#3)
    (noAlias : prefetchGuard word = false) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .ORI)) state := by
  unfold prefetchGuard at noAlias
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x6)]
    using [noAlias,
      (show encdec_iop_backwards_matches 6#3 = true from by decide),
      (show encdec_iop_backwards 6#3 = pure .ORI from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeANDI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 7#3) :
    ext_decode word state =
      .ok (.ITYPE (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .ANDI)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x7)]
    using [(show encdec_iop_backwards_matches 7#3 = true from by decide),
      (show encdec_iop_backwards 7#3 = pure .ANDI from rfl),
      (show encdec_uop_backwards_matches 19#7 = false from by decide)]

theorem decodeSLLI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 1#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.SHIFTIOP (word.extractLsb' 20 6, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLLI)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x1), (funct7, 25, 7, 0x0)]
    using [(show encdec_iop_backwards_matches 1#3 = false from by decide),
      (show encdec_uop_backwards_matches 19#7 = false from by decide),
      shiftBit,
      Functions.xlen,
      Nat.reduceBEq]

theorem decodeSRLI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 5#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.SHIFTIOP (word.extractLsb' 20 6, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SRLI)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x5), (funct7, 25, 7, 0x0)]
    using [(show encdec_iop_backwards_matches 5#3 = false from by decide),
      (show encdec_uop_backwards_matches 19#7 = false from by decide),
      shiftBit,
      Functions.xlen,
      Nat.reduceBEq]

theorem decodeSRAI (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 19#7)
    (funct3 : word.extractLsb' 12 3 = 5#3)
    (funct7 : word.extractLsb' 25 7 = 32#7) :
    ext_decode word state =
      .ok (.SHIFTIOP (word.extractLsb' 20 6, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SRAI)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x13), (funct3, 12, 3, 0x5), (funct7, 25, 7, 0x20)]
    using [(show encdec_iop_backwards_matches 5#3 = false from by decide),
      (show encdec_uop_backwards_matches 19#7 = false from by decide),
      shiftBit,
      Functions.xlen,
      Nat.reduceBEq]

theorem decodeADD (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 0#3)
    (funct7 : word.extractLsb' 25 7 = 0#7)
    (noAlias : ntlGuard word = false) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .ADD)) state := by
  unfold ntlGuard at noAlias
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x0), (funct7, 25, 7, 0x0)]
    using [noAlias,
      (show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSUB (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 0#3)
    (funct7 : word.extractLsb' 25 7 = 32#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SUB)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x0), (funct7, 25, 7, 0x20)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSLL (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 1#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLL)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x1), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSLT (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 2#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLT)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x2), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSLTU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 3#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SLTU)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x3), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeXOR (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 4#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .XOR)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x4), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSRL (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 5#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SRL)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x5), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeSRA (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 5#3)
    (funct7 : word.extractLsb' 25 7 = 32#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .SRA)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x5), (funct7, 25, 7, 0x20)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeOR (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 6#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .OR)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x6), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeAND (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 7#3)
    (funct7 : word.extractLsb' 25 7 = 0#7) :
    ext_decode word state =
      .ok (.RTYPE (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), .AND)) state := by
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x7), (funct7, 25, 7, 0x0)]
    using [(show encdec_uop_backwards_matches 51#7 = false from by decide)]

theorem decodeLB (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 3#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    ext_decode word state =
      .ok (.LOAD (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), false, 1)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x3), (funct3, 12, 3, 0x0)]
    using [(show bool_bit_backwards 0#1 = false from by decide),
      (show bool_bit_backwards_matches 0#1 = true from by decide),
      (show width_enc_backwards_matches 0#2 = true from by decide),
      (show width_enc_backwards 0#2 = 1 from by decide),
      (show valid_load_encdec (Int.toNat 1) false = true from by decide),
      (show encdec_uop_backwards_matches 3#7 = false from by decide)]

theorem decodeLH (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 3#7)
    (funct3 : word.extractLsb' 12 3 = 1#3) :
    ext_decode word state =
      .ok (.LOAD (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), false, 2)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x3), (funct3, 12, 3, 0x1)]
    using [(show bool_bit_backwards 0#1 = false from by decide),
      (show bool_bit_backwards_matches 0#1 = true from by decide),
      (show width_enc_backwards_matches 1#2 = true from by decide),
      (show width_enc_backwards 1#2 = 2 from by decide),
      (show valid_load_encdec (Int.toNat 2) false = true from by decide),
      (show encdec_uop_backwards_matches 3#7 = false from by decide)]

theorem decodeLW (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 3#7)
    (funct3 : word.extractLsb' 12 3 = 2#3) :
    ext_decode word state =
      .ok (.LOAD (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), false, 4)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x3), (funct3, 12, 3, 0x2)]
    using [(show bool_bit_backwards 0#1 = false from by decide),
      (show bool_bit_backwards_matches 0#1 = true from by decide),
      (show width_enc_backwards_matches 2#2 = true from by decide),
      (show width_enc_backwards 2#2 = 4 from by decide),
      (show valid_load_encdec (Int.toNat 4) false = true from by decide),
      (show encdec_uop_backwards_matches 3#7 = false from by decide)]

theorem decodeLBU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 3#7)
    (funct3 : word.extractLsb' 12 3 = 4#3) :
    ext_decode word state =
      .ok (.LOAD (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), true, 1)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x3), (funct3, 12, 3, 0x4)]
    using [(show bool_bit_backwards 1#1 = true from by decide),
      (show bool_bit_backwards_matches 1#1 = true from by decide),
      (show width_enc_backwards_matches 0#2 = true from by decide),
      (show width_enc_backwards 0#2 = 1 from by decide),
      (show valid_load_encdec (Int.toNat 1) true = true from by decide),
      (show encdec_uop_backwards_matches 3#7 = false from by decide)]

theorem decodeLHU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 3#7)
    (funct3 : word.extractLsb' 12 3 = 5#3) :
    ext_decode word state =
      .ok (.LOAD (word.extractLsb' 20 12, .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), true, 2)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x3), (funct3, 12, 3, 0x5)]
    using [(show bool_bit_backwards 1#1 = true from by decide),
      (show bool_bit_backwards_matches 1#1 = true from by decide),
      (show width_enc_backwards_matches 1#2 = true from by decide),
      (show width_enc_backwards 1#2 = 2 from by decide),
      (show valid_load_encdec (Int.toNat 2) true = true from by decide),
      (show encdec_uop_backwards_matches 3#7 = false from by decide)]

theorem decodeSB (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 35#7)
    (funct3 : word.extractLsb' 12 3 = 0#3) :
    ext_decode word state =
      .ok (.STORE (word.extractLsb' 25 7 ++ word.extractLsb' 7 5, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), 1)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x23), (funct3, 12, 3, 0x0)]
    using [(show width_enc_backwards_matches 0#2 = true from by decide),
      (show width_enc_backwards 0#2 = 1 from by decide),
      (show ((1 : Int) ≤b (↑Functions.xlen_bytes : Int)) = true from by decide),
      (show encdec_uop_backwards_matches 35#7 = false from by decide)]

theorem decodeSH (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 35#7)
    (funct3 : word.extractLsb' 12 3 = 1#3) :
    ext_decode word state =
      .ok (.STORE (word.extractLsb' 25 7 ++ word.extractLsb' 7 5, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), 2)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x23), (funct3, 12, 3, 0x1)]
    using [(show width_enc_backwards_matches 1#2 = true from by decide),
      (show width_enc_backwards 1#2 = 2 from by decide),
      (show ((2 : Int) ≤b (↑Functions.xlen_bytes : Int)) = true from by decide),
      (show encdec_uop_backwards_matches 35#7 = false from by decide)]

theorem decodeSW (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    (opcode : word.extractLsb' 0 7 = 35#7)
    (funct3 : word.extractLsb' 12 3 = 2#3) :
    ext_decode word state =
      .ok (.STORE (word.extractLsb' 25 7 ++ word.extractLsb' 7 5, .Regidx (word.extractLsb' 20 5),
        .Regidx (word.extractLsb' 15 5), 4)) state := by
  prove_rv32im_decode word state privilege landingPad [(opcode, 0, 7, 0x23), (funct3, 12, 3, 0x2)]
    using [(show width_enc_backwards_matches 2#2 = true from by decide),
      (show width_enc_backwards 2#2 = 4 from by decide),
      (show ((4 : Int) ≤b (↑Functions.xlen_bytes : Int)) = true from by decide),
      (show encdec_uop_backwards_matches 35#7 = false from by decide)]

theorem decodeMUL (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 0#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.MUL (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5),
        { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) state := by
  have enabled := mEnabled state misaRead misaM
  have mmul := mmulEnabled state enabled
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x0), (funct7, 25, 7, 0x1)]
    using [(show encdec_mul_op_backwards 0#3 =
        pure { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl),
      (show encdec_mul_op_backwards_matches 0#3 = true from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled,
      mmul]

theorem decodeMULH (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 1#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.MUL (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5),
        { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed })) state := by
  have enabled := mEnabled state misaRead misaM
  have mmul := mmulEnabled state enabled
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x1), (funct7, 25, 7, 0x1)]
    using [(show encdec_mul_op_backwards 1#3 =
        pure { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed } from rfl),
      (show encdec_mul_op_backwards_matches 1#3 = true from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled,
      mmul]

theorem decodeMULHSU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 2#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.MUL (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5),
        { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned })) state := by
  have enabled := mEnabled state misaRead misaM
  have mmul := mmulEnabled state enabled
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x2), (funct7, 25, 7, 0x1)]
    using [(show encdec_mul_op_backwards 2#3 =
        pure { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned } from rfl),
      (show encdec_mul_op_backwards_matches 2#3 = true from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled,
      mmul]

theorem decodeMULHU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 3#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.MUL (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5),
        { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })) state := by
  have enabled := mEnabled state misaRead misaM
  have mmul := mmulEnabled state enabled
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x3), (funct7, 25, 7, 0x1)]
    using [(show encdec_mul_op_backwards 3#3 =
        pure { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned } from rfl),
      (show encdec_mul_op_backwards_matches 3#3 = true from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled,
      mmul]

theorem decodeDIV (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 4#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.DIV (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), false)) state := by
  have enabled := mEnabled state misaRead misaM
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x4), (funct7, 25, 7, 0x1)]
    using [(show bool_bit_backwards_matches 0#1 = true from by decide),
      (show bool_bit_backwards 0#1 = false from by decide),
      (show encdec_mul_op_backwards_matches 4#3 = false from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled]

theorem decodeDIVU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 5#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.DIV (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), true)) state := by
  have enabled := mEnabled state misaRead misaM
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x5), (funct7, 25, 7, 0x1)]
    using [(show bool_bit_backwards_matches 1#1 = true from by decide),
      (show bool_bit_backwards 1#1 = true from by decide),
      (show encdec_mul_op_backwards_matches 5#3 = false from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled]

theorem decodeREM (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 6#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.REM (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), false)) state := by
  have enabled := mEnabled state misaRead misaM
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x6), (funct7, 25, 7, 0x1)]
    using [(show bool_bit_backwards_matches 0#1 = true from by decide),
      (show bool_bit_backwards 0#1 = false from by decide),
      (show encdec_mul_op_backwards_matches 6#3 = false from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled]

theorem decodeREMU (word : BitVec 32) (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state)
    {misa : RegisterType Register.misa}
    (misaRead : Sail.readReg Register.misa state = .ok misa state)
    (misaM : _get_Misa_M misa = 1#1)
    (opcode : word.extractLsb' 0 7 = 51#7)
    (funct3 : word.extractLsb' 12 3 = 7#3)
    (funct7 : word.extractLsb' 25 7 = 1#7) :
    ext_decode word state =
      .ok (.REM (.Regidx (word.extractLsb' 20 5), .Regidx (word.extractLsb' 15 5),
        .Regidx (word.extractLsb' 7 5), true)) state := by
  have enabled := mEnabled state misaRead misaM
  prove_rv32im_decode word state privilege landingPad
    [(opcode, 0, 7, 0x33), (funct3, 12, 3, 0x7), (funct7, 25, 7, 0x1)]
    using [(show bool_bit_backwards_matches 1#1 = true from by decide),
      (show bool_bit_backwards 1#1 = true from by decide),
      (show encdec_mul_op_backwards_matches 7#3 = false from by decide),
      (show encdec_uop_backwards_matches 51#7 = false from by decide),
      enabled]

/-! The higher-priority outcomes for the two overlapping base classes. -/

theorem decodePrefetch (word : BitVec 32) (state : Machine) (operation : cbop_zicbop)
    (prefixBits : word.extractLsb' 0 15 = 0x6013#15)
    (guardMatches : encdec_cbop_zicbop_backwards_matches (word.extractLsb' 20 5) = true)
    (selected : encdec_cbop_zicbop_backwards (word.extractLsb' 20 5) = pure operation) :
    ext_decode word state =
      .ok (.ZICBOP (operation, .Regidx (word.extractLsb' 15 5), word.extractLsb' 25 7 ++ 0#5)) state := by
  unfold ext_decode encdec_backwards
  simp only [extractNat, Nat.reduceSub, Nat.reduceAdd, regMatches, regDecode, prefixBits,
    guardMatches, selected, currentlyEnabled.eq_45, hartSupports.eq_13, BitVec.reduceBEq, Bool.and_true,
    ↓reduceIte, ↓bind_run, ↓pure_run, ↓continueWith_ok, ↓ite_run]

theorem decodeNtl (word : BitVec 32) (state : Machine) (operation : ntl_type)
    (prefixBits : word.extractLsb' 0 20 = 0x33#20)
    (funct7 : word.extractLsb' 25 7 = 0#7)
    (guardMatches : encdec_ntl_backwards_matches (word.extractLsb' 20 5) = true)
    (selected : encdec_ntl_backwards (word.extractLsb' 20 5) = pure operation) :
    ext_decode word state = .ok (.NTL operation) state := by
  have opcode : word.extractLsb' 0 7 = 0x33#7 := project (offset := 0) prefixBits (by decide)
  have notPrefetch : (word.extractLsb' 0 15 == 0x6013#15) = false :=
    reject (offset := 0) opcode (by decide) (by decide)
  unfold ext_decode encdec_backwards
  simp only [extractNat, Nat.reduceSub, Nat.reduceAdd, regMatches, notPrefetch, prefixBits,
    funct7, guardMatches, selected, currentlyEnabled.eq_46, hartSupports.eq_20, BitVec.reduceBEq,
    Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, ↓bind_run, ↓pure_run, ↓continueWith_ok, ↓ite_run]

end Riscfree.RV32.DecodeClasses
