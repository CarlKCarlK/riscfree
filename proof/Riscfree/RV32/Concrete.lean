import Riscfree.RV32.Instructions
import Riscfree.RV32.Witness
import Riscfree.RV32.CallContract

namespace Riscfree.RV32.Concrete

open LeanRV32D LeanRV32D.Functions RV32IM

structure Snapshot where
  pc : BitVec 32
  value : Fin 32 → BitVec 32

instance : RegisterView Snapshot where
  tracked := (List.finRange 32).drop 1
  pc := Snapshot.pc
  value := Snapshot.value
  distinct := by decide
  nonzero := by decide

def Snapshot.write (state : Snapshot) (target : BitVec 32) (dest : Fin 32)
    (value : BitVec 32) : Snapshot :=
  ⟨target, fun other => if other = dest then value else state.value other⟩

theorem writes {state : Snapshot} {target written value : BitVec 32} {dest : Fin 32}
    (pc : state.pc + 4 = target) (register : written = value) :
    Writes state (state.write target dest value) dest written := by
  cases pc
  cases register
  exact ⟨rfl, fun _ _ => rfl⟩

theorem jumps {state : Snapshot} {target nextPC : BitVec 32} (pc : target = nextPC) :
    Jumps state { state with pc := nextPC } target :=
  ⟨pc.symm, fun _ _ => rfl⟩

private theorem readTracked (state : Snapshot) {index : Fin 32}
    (member : index ∈ tracked Snapshot) {frame : Machine} :
    read_xreg index (sync 0 frame state) = .ok (state.value index) (sync 0 frame state) :=
  syncRead state member

structure System (frame : Machine) : Prop where
  mode : MachineState frame
  misa : Sail.readReg Register.misa frame = .ok Witness.misaValue frame
  config : Sail.readReg Register.mseccfg frame = .ok 0 frame
  status : Sail.readReg Register.mstatus frame = .ok 0 frame
  regions : Sail.readReg Register.pma_regions frame = .ok [wholeSpaceRegion] frame

theorem System.withMemory {frame : Machine} (system : System frame) (mem : ByteMemory) :
    System { frame with mem } :=
  ⟨system.mode.withMemory mem, readReg_succ.mpr ((readReg_succ (state := frame)).mp system.misa),
    readReg_succ.mpr ((readReg_succ (state := frame)).mp system.config), readReg_succ.mpr ((readReg_succ (state := frame)).mp system.status),
    readReg_succ.mpr ((readReg_succ (state := frame)).mp system.regions)⟩

theorem witnessSystem (code : Code) (data : List (Nat × BitVec 32)) (base : BitVec 32) :
    System (Witness.machine code data [] base) := by
  have valid : Witness.Valid [] := by intro entry member; cases member
  exact ⟨(Witness.mode code data valid).toMachineState,
    Witness.systemRead code data valid (by decide) (by simp [Witness.system, Std.ExtDHashMap.get?_insert]),
    Witness.systemRead code data valid (by decide) (by simp [Witness.system, Std.ExtDHashMap.get?_insert]),
    Witness.systemRead code data valid (by decide) (by simp [Witness.system, Std.ExtDHashMap.get?_insert]),
    Witness.systemRead code data valid (by decide) (by simp [Witness.system])⟩

/-- A contiguous run of initial bytes at a physical address. -/
structure MemoryBlock where
  start : Nat
  bytes : List (BitVec 8)

private def wordBytes (value : BitVec 32) : List (BitVec 8) :=
  List.ofFn (fun index : Fin 4 => value.extractLsb' (8 * index.val) 8)

/-- The four little-endian bytes of an RV32 word. -/
def MemoryBlock.word (address : Nat) (value : BitVec 32) : MemoryBlock :=
  ⟨address, wordBytes value⟩

/-- Lay out consecutive RV32 words in little-endian byte order. -/
def MemoryBlock.words (start : Nat) (values : List (BitVec 32)) : List MemoryBlock :=
  values.zipIdx.map fun (value, index) => MemoryBlock.word (start + index * 4) value

theorem MemoryBlock.wordMember (start : Nat) (values : List (BitVec 32))
    (index : Nat) (bound : index < values.length) :
    MemoryBlock.word (start + index * 4) values[index] ∈ MemoryBlock.words start values :=
  List.mem_map.mpr ⟨(values[index], index),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound), rfl⟩

private def MemoryBlock.entries (block : MemoryBlock) : List (Nat × BitVec 8) :=
  block.bytes.zipIdx.map fun (value, index) => (block.start + index, value)

private theorem MemoryBlock.entry {block : MemoryBlock} {index : Nat} {value : BitVec 8}
    (selected : block.bytes[index]? = some value) :
    (block.start + index, value) ∈ block.entries :=
  List.mem_map.mpr ⟨(value, index), List.mk_mem_zipIdx_iff_getElem?.mpr selected, rfl⟩

/-- The routine's entry, linked text, and constant pool come from the image.
Caller data and any preinitialized stack bytes use the same byte map. -/
structure Initial where
  image : ExecutableImage
  resume : BitVec 32 := Witness.returnTo
  stackTop : BitVec 32 := 0x5000
  registers : List (Fin 32 × BitVec 32) := []
  memory : List MemoryBlock := []

def Initial.snapshot (initial : Initial) : Snapshot :=
  ⟨initial.image.entry, fun index =>
    if index = 1 then initial.resume else if index = 2 then initial.stackTop else
      ((initial.registers.find? fun entry => entry.1 == index).map Prod.snd).getD 0⟩

def Initial.blocks (initial : Initial) : List MemoryBlock :=
  ((initial.image.program.images initial.image.entry).flatMap fun text =>
    MemoryBlock.words text.base.toNat (text.code.map Prod.fst)) ++
  (initial.image.constants.toList.map fun pool =>
    ⟨pool.address, pool.bytes.map fun byte => BitVec.ofNat 8 byte.toNat⟩) ++ initial.memory

private def byteMemory (entries : List (Nat × BitVec 8)) : ByteMemory :=
  entries.foldr (fun (address, value) memory => memory.insert address value) ∅

private theorem byteMemoryGet (entries : List (Nat × BitVec 8)) (address : Nat) :
    (byteMemory entries)[address]? = (entries.find? fun entry => entry.1 == address).map Prod.snd := by
  induction entries with
  | nil => simp [byteMemory]
  | cons entry rest previous =>
    obtain ⟨key, value⟩ := entry
    change ((byteMemory rest).insert key value)[address]? =
      (((key, value) :: rest).find? fun entry => entry.1 == address).map Prod.snd
    rw [Std.ExtHashMap.getElem?_insert, List.find?_cons]
    by_cases same : key = address
    · subst key
      simp
    · have unequal : (key == address) = false := by simpa using same
      simp [unequal, previous]

def Initial.frame (initial : Initial) : Machine :=
  { Witness.machine [] [] [] initial.image.entry with
    mem := byteMemory (initial.blocks.flatMap MemoryBlock.entries) }

def Initial.machine (initial : Initial) : Machine :=
  sync 0 initial.frame initial.snapshot

theorem Initial.system (initial : Initial) : System initial.frame :=
  (witnessSystem [] [] initial.image.entry).withMemory _

theorem Initial.frameByte (initial : Initial) (address : Nat) :
    initial.frame.mem[address]? =
      ((initial.blocks.flatMap MemoryBlock.entries).find? fun entry => entry.1 == address).map Prod.snd :=
  byteMemoryGet _ _

/-- Check actual byte agreement, allowing overlapping views with equal bytes.
Registers x0, ra and sp get their values from the ABI. -/
def Initial.valid (initial : Initial) : Bool :=
  let entries := initial.blocks.flatMap MemoryBlock.entries
  ((initial.registers.all fun entry => entry.1.val ≥ 3) &&
    (initial.registers.map Prod.fst).Nodup &&
    (initial.blocks.all fun block => block.start + block.bytes.length ≤ 2 ^ 32)) &&
    (entries.all fun (address, value) =>
      ((entries.find? fun entry => entry.1 == address).map Prod.snd) == some value)

theorem Initial.blockByte {initial : Initial} (valid : initial.valid = true)
    {block : MemoryBlock} (member : block ∈ initial.blocks)
    {index : Nat} {value : BitVec 8} (selected : block.bytes[index]? = some value) :
    initial.frame.mem[block.start + index]? = some value := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2
    (block.start + index, value) (List.mem_flatMap.mpr ⟨block, member, block.entry selected⟩)
  rw [Initial.frameByte]
  exact beq_iff_eq.mp checked

theorem Initial.blockFits {initial : Initial} (valid : initial.valid = true)
    {block : MemoryBlock} (member : block ∈ initial.blocks) :
    block.start + block.bytes.length ≤ 2 ^ 32 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2 block member)

theorem Initial.wordAt {initial : Initial} (valid : initial.valid = true)
    {address : Nat} {value : BitVec 32}
    (member : MemoryBlock.word address value ∈ initial.blocks) :
    WordAt initial.frame.mem address value := by
  intro byte
  apply initial.blockByte valid member
  rw [MemoryBlock.word, wordBytes, List.getElem?_ofFn, dif_pos byte.isLt]

theorem System.misaAt {frame : Machine} (system : System frame) (state : Snapshot) :
    Sail.readReg Register.misa (sync 0 frame state) = .ok Witness.misaValue (sync 0 frame state) :=
  syncReadFrame state _ (by decide) (by decide) (by decide) system.misa

theorem System.configAt {frame : Machine} (system : System frame) (state : Snapshot) :
    Sail.readReg Register.mseccfg (sync 0 frame state) = .ok 0 (sync 0 frame state) :=
  syncReadFrame state _ (by decide) (by decide) (by decide) system.config

theorem System.fetchWord {frame : Machine} (system : System frame) (state : Snapshot)
    (word : BitVec 32) (aligned : state.pc.toNat % 4 = 0)
    (low : state.pc.toNat + 2 ≤ 2 ^ 32) (high : (state.pc + 2#32).toNat + 2 ≤ 2 ^ 32)
    (bytes : WordAt frame.mem state.pc.toNat word)
    (uncompressed : isRVC (word.extractLsb' 0 16) = false) :
    fetch () (sync 0 frame state) = .ok (.F_Base word) (sync 0 frame state) := by
  have mapped := instructionWordOfMemory (sync 0 frame state) state.pc word 0 [wholeSpaceRegion]
    (system.mode.atSync 0 state).privilege
    (syncReadFrame state _ (by decide) (by decide) (by decide) system.status)
    (syncReadFrame state _ (by decide) (by decide) (by decide) system.regions)
    (system.mode.atSync 0 state).htif aligned (wholeSpaceExecutable _ low)
    (wholeSpaceExecutable _ high) (by simpa only [syncMem] using bytes)
  exact mapped.fetch (by
    have read := syncReadPC (base := 0#32) (frame := frame) state
    change Sail.readReg Register.PC _ = .ok (0#32 + state.pc) _ at read
    rwa [BitVec.zero_add] at read)
    (system.misaAt state) uncompressed

theorem System.decodeEntry {frame : Machine} (system : System frame) (state : Snapshot)
    {code : Code} (decodes : TableDecodes code) (entry : BitVec 32 × instruction)
    (member : entry ∈ code) :
    ext_decode entry.1 (sync 0 frame state) = .ok entry.2 (sync 0 frame state) :=
  let mode := system.mode.atSync 0 state
  decodes _ mode.privilege mode.landingPad (system.misaAt state) (by decide) entry member

def System.store {frame : Machine} (system : System frame) (state : Snapshot)
    (address value : BitVec 32) (fits : address.toNat + 4 ≤ 2 ^ 32)
    (aligned : address.toNat % 4 = 0) :=
  system.mode.storeWord (base := 0) state (0 + state.pc + 4) address value _ _
    system.regions (wholeSpaceMatches address 4 (by decide) fits) rfl aligned

def System.load {frame : Machine} (system : System frame) (state : Snapshot)
    (address offset : BitVec 32) {byte0 byte1 byte2 byte3 : BitVec 8}
    (fits : address.toNat + 4 ≤ 2 ^ 32) (aligned : address.toNat % 4 = 0)
    (read0 : frame.mem[address.toNat]? = some byte0)
    (read1 : frame.mem[address.toNat + 1]? = some byte1)
    (read2 : frame.mem[address.toNat + 2]? = some byte2)
    (read3 : frame.mem[address.toNat + 3]? = some byte3) := by
  let values : Fin 4 → BitVec 8 := ![byte0, byte1, byte2, byte3]
  have bytes : WordAt frame.mem address.toNat (wordOfBytes values) := by
    intro byte
    rw [wordOfBytesByte]
    fin_cases byte
    · exact read0
    · exact read1
    · exact read2
    · exact read3
  exact system.mode.loadWord (base := 0) state (0 + state.pc + 4) offset address _ _ _
    system.regions (wholeSpaceMatches address 4 (by decide) fits) rfl aligned bytes

def System.loadByte {frame : Machine} (system : System frame) (state : Snapshot)
    (address offset : BitVec 32) {byte : BitVec 8}
    (fits : address.toNat + 1 ≤ 2 ^ 32)
    (read : frame.mem[address.toNat]? = some byte) :=
  system.mode.loadByte (base := 0) state (0 + state.pc + 4) offset address byte _ _
    system.regions (wholeSpaceMatches address 1 (by decide) fits) rfl read

end Riscfree.RV32.Concrete

namespace Riscfree.RV32.Concrete

open LeanRV32D

/-- A Sail execution prefix whose starting state for every step is before
the caller's return address. The endpoint may be the first return. -/
inductive Prefix (resume : BitVec 32) : Nat → Machine → Machine → Prop where
  | done (state : Machine) : Prefix resume 0 state state
  | next {count : Nat} {start middle final : Machine}
      (stepped : step start = some middle)
      (before : start.regs.get? Register.PC ≠ some resume)
      (rest : Prefix resume count middle final) :
      Prefix resume (count + 1) start final

theorem Prefix.finalAgrees {resume : BitVec 32} {images range policy prefixCount start endpoint}
    (execution : Prefix resume prefixCount start endpoint) {count final}
    (trace : LinkedTrace images range policy resume count start final)
    (returns : final.regs.get? Register.PC = some resume) :
    ∃ restCount, LinkedTrace images range policy resume restCount endpoint final := by
  induction execution generalizing count final with
  | done state => exact ⟨count, trace⟩
  | next stepped before _ previous =>
    cases trace with
    | done _ _ => exact False.elim (before returns)
    | next _ _ _ _ _ _ _ _ _ retired _ rest =>
      cases Option.some.inj (stepped.symm.trans retired)
      exact previous rest returns

theorem Prefix.returnUnique {resume : BitVec 32} {images range policy prefixCount start endpoint}
    (execution : Prefix resume prefixCount start endpoint)
    (atResume : endpoint.regs.get? Register.PC = some resume) {count final}
    (trace : LinkedTrace images range policy resume count start final)
    (returns : final.regs.get? Register.PC = some resume) :
    endpoint = final := by
  obtain ⟨_, rest⟩ := execution.finalAgrees trace returns
  cases rest with
  | done => rfl
  | next _ _ _ pc before _ _ _ _ _ _ _ =>
    exact False.elim (before (Option.some.inj (pc.symm.trans atResume)))

theorem Prefix.stackViolation {resume : BitVec 32} {images range policy prefixCount start endpoint}
    (execution : Prefix resume prefixCount start endpoint) (outside : ¬ range.spWithin endpoint)
    {count final} (trace : LinkedTrace images range policy resume count start final)
    (returns : final.regs.get? Register.PC = some resume) : False := by
  obtain ⟨_, rest⟩ := execution.finalAgrees trace returns
  cases rest with
  | done _ stack => exact outside stack
  | next _ _ _ _ _ stack _ _ _ _ _ _ => exact outside stack

end Riscfree.RV32.Concrete

namespace Riscfree.RV32.Concrete

open Lean Lean.Elab Lean.Elab.Tactic Lean.Meta
open LeanRV32D LeanRV32D.Functions RV32IM

theorem pcAt {frame : Machine} (state : Snapshot) :
    (sync 0 frame state).regs.get? Register.PC = some state.pc := by
  have read := readReg_succ.mp (syncReadPC (base := 0#32) (frame := frame) state)
  change _ = some (0#32 + state.pc) at read
  rwa [BitVec.zero_add] at read

theorem jumpRegister {frame : Machine} {state : Snapshot} {word pointer : BitVec 32}
    {source : regidx} {imm : BitVec 12} (system : System frame)
    (fetched : fetch () (sync 0 frame state) = .ok (.F_Base word) (sync 0 frame state))
    (decoded : ext_decode word (sync 0 frame state) =
      .ok (.JALR (imm, source, .Regidx 0)) (sync 0 frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync 0 frame state) =
      .ok pointer (sync 0 frame state))
    (halfword : BitVec.ofBool (pointer + imm.signExtend 32)[1] = 0#1) :
    step (sync 0 frame state) =
      some (sync 0 frame { state with pc := 0xfffffffe#32 &&& (pointer + imm.signExtend 32) }) :=
  Step.jalr fetched decoded sourceRead (system.misaAt state) (system.mode.atSync 0 state).privilege
    (system.configAt state) halfword (BitVec.zero_add _) (jumps rfl)

theorem jumpRegisterLink {frame : Machine} {state : Snapshot} {word pointer : BitVec 32}
    {source dest : regidx} {imm : BitVec 12} (system : System frame)
    (fetched : fetch () (sync 0 frame state) = .ok (.F_Base word) (sync 0 frame state))
    (decoded : ext_decode word (sync 0 frame state) =
      .ok (.JALR (imm, source, dest)) (sync 0 frame state))
    (sourceRead : read_xreg (regidx_to_fin source) (sync 0 frame state) =
      .ok pointer (sync 0 frame state))
    (halfword : BitVec.ofBool (pointer + imm.signExtend 32)[1] = 0#1)
    (member : regidx_to_fin dest ∈ tracked Snapshot) :
    step (sync 0 frame state) = some (sync 0 frame (state.write
      (0xfffffffe#32 &&& (pointer + imm.signExtend 32)) (regidx_to_fin dest) (0 + state.pc + 4))) :=
  Step.jalrLink fetched decoded sourceRead (system.misaAt state)
    (system.mode.atSync 0 state).privilege (system.configAt state) halfword
    (BitVec.zero_add _) member rfl (fun _ _ => rfl)

theorem System.afterStore {frame : Machine} (system : System frame)
    (address : Nat) (value : BitVec 32) : System (setWord frame address value) :=
  system.withMemory _

private partial def systemProof (frame : Expr) : MetaM Expr := do
  let arguments := frame.getAppArgs
  if frame.isAppOfArity ``setWord 3 then
    mkAppM ``System.afterStore #[← systemProof arguments[0]!, arguments[1]!, arguments[2]!]
  else if frame.isAppOfArity ``Witness.machine 4 then
    mkAppM ``witnessSystem #[arguments[0]!, arguments[1]!, arguments[3]!]
  else if frame.isAppOfArity ``Initial.frame 1 then
    mkAppM ``Initial.system #[arguments[0]!]
  else
    throwError "expected a concrete initial frame or a word store over it"

macro "concrete_byte" : tactic => `(tactic|
  (simp only [setWord, storeWord, Witness.machine, wordMemoryGet, Initial.frameByte, Std.ExtHashMap.getElem?_insert]
   rfl))

macro "concrete_read" : tactic => `(tactic|
  first | exact readTracked _ (by decide) | rfl)

-- Normalize the PC and the written register at each step. This keeps a long
-- trace from repeatedly reducing arithmetic expressions from earlier steps.
private def bitVec32Literal (expression : Expr) : MetaM Expr := do
  let some value ← getNatValue? (← whnf (← mkAppM ``BitVec.toNat #[expression]))
    | throwError "could not reduce a concrete 32-bit value"
  mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit value]

elab "concrete_literal" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "expected a concrete value equality"
  let value ← bitVec32Literal lhs
  let proof ← Term.exprToSyntax (← mkEqRefl value)
  evalTactic (← `(tactic| exact $proof))

private def instructionLocation (initial : Initial) (pc : Nat) : Option (Nat × Nat) := do
  let images := initial.image.program.images initial.image.entry
  let imageIndex ← images.findIdx? fun image => decide (image.base.toNat ≤ pc ∧ pc < image.base.toNat + 4 * image.code.length)
  let image ← images[imageIndex]?
  let offset := pc - image.base.toNat
  if offset % 4 = 0 then some (imageIndex, offset / 4) else none

private theorem linkedDecodes {program : Program} (decodes : ProgramDecodes program)
    {entry : BitVec 32} {text : LinkedImage} (member : text ∈ program.images entry) :
    TableDecodes text.code := by
  simp only [Program.images, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨helper, member, rfl⟩
  · exact decodes.1
  · exact decodes.2 helper member

private inductive TraceSource where
  | contiguous (base : Nat) (code decodes : Term)
  | linked (initial decodes : Term)

private def TraceSource.instruction (source : TraceSource) (pc : Nat) : TacticM (Term × Term × TSyntax `num) := do
  match source with
  | .contiguous base code decodes =>
    if pc < base || (pc - base) % 4 != 0 then
      throwError "PC {pc} is not a word address in the supplied instruction table"
    return (code, decodes, Syntax.mkNumLit (toString ((pc - base) / 4)))
  | .linked initial decodes =>
    let location ← elabTerm (← `(term| instructionLocation $initial $(Syntax.mkNatLit pc))) none
    let location ← withTransparency .all (whnf location)
    unless location.isAppOfArity ``Option.some 2 do
      throwError "PC {pc} is not an instruction address in the linked image"
    let location ← whnf location.appArg!
    let some imageIndex ← getNatValue? (← whnf location.getAppArgs[2]!)
      | throwError "could not reduce the linked image index"
    let some instructionIndex ← getNatValue? (← whnf location.getAppArgs[3]!)
      | throwError "could not reduce the linked instruction index"
    let imageIndex := Syntax.mkNumLit (toString imageIndex)
    let images ← `(term| Program.images (Initial.image $initial).program (Initial.image $initial).entry)
    let code ← `(term| ($images[$imageIndex]).code)
    let decodes ← `(term| linkedDecodes $decodes (show $images[$imageIndex] ∈ $images from List.getElem_mem _))
    return (code, decodes, Syntax.mkNumLit (toString instructionIndex))

private def proveStep (frame state : Expr) (source : TraceSource) : TacticM Unit := do
  let stateSyntax ← Term.exprToSyntax state
  let pcSyntax ← `(term| (Snapshot.pc $stateSyntax).toNat)
  let system ← Term.exprToSyntax (← systemProof frame)
  let some pc ← getNatValue? (← whnf (← elabTerm pcSyntax (some (mkConst ``Nat))))
    | throwError "could not reduce snapshot PC"
  let (code, decodes, index) ← source.instruction pc
  evalTactic (← `(tactic| (
    have concreteSystem := $system
    have concreteFetched := System.fetchWord concreteSystem $stateSyntax
      ($code[$index]).1 (by decide) (by decide) (by decide)
      (by intro byte; fin_cases byte <;> concrete_byte) (by decide)
    have concreteDecoded := System.decodeEntry concreteSystem $stateSyntax $decodes
      ($code[$index]) (by exact List.getElem_mem _)
    first
    | exact Step.nop concreteFetched concreteDecoded (by apply jumps; concrete_literal)
    | exact Step.addi concreteFetched concreteDecoded (by concrete_read) (by decide) (by apply writes <;> concrete_literal)
    | exact Step.andi concreteFetched concreteDecoded (by concrete_read) (by decide) (by apply writes <;> concrete_literal)
    | exact Step.lui concreteFetched concreteDecoded (by decide) (by apply writes <;> concrete_literal)
    | exact Step.auipc concreteFetched concreteDecoded (by decide) (by apply writes <;> concrete_literal)
    | exact Step.sub concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (by decide) (by apply writes <;> concrete_literal)
    | exact Step.add concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (by decide) (by apply writes <;> concrete_literal)
    | exact Step.or concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (by decide) (by apply writes <;> concrete_literal)
    | exact Step.srli concreteFetched concreteDecoded (by concrete_read) (by decide)
        (by apply writes <;> concrete_literal)
    | exact Step.slli concreteFetched concreteDecoded (by concrete_read) (by decide)
        (by apply writes <;> concrete_literal)
    | exact Step.beq concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (concreteSystem.misaAt _) (by decide) (by apply jumps; concrete_literal)
    | exact Step.bne concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (concreteSystem.misaAt _) (by decide) (by apply jumps; concrete_literal)
    | exact Step.bgeu concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (concreteSystem.misaAt _) (by decide) (by apply jumps; concrete_literal)
    | exact Step.bltu concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (concreteSystem.misaAt _) (by decide) (by apply jumps; concrete_literal)
    | exact Step.jal concreteFetched concreteDecoded (concreteSystem.misaAt _) (by decide) (by apply jumps; concrete_literal)
    | refine Step.jalLink concreteFetched concreteDecoded (concreteSystem.misaAt _) (by decide)
        (by decide) ?_ ?_
      · exact (show Snapshot.pc (Snapshot.write _ _ _ _) = _ from rfl)
      · intro register _
        rfl
    | exact jumpRegister concreteSystem concreteFetched concreteDecoded (by concrete_read) (by decide)
    | exact jumpRegisterLink concreteSystem concreteFetched concreteDecoded (by concrete_read)
        (by decide) (by decide)
    | exact Step.sw concreteFetched concreteDecoded (by concrete_read) (by concrete_read)
        (concreteSystem.store _ _ _ (by decide) (by decide)) (by apply jumps; concrete_literal)
    | exact Step.lw concreteFetched concreteDecoded (by concrete_read)
        (concreteSystem.load _ _ _ (by decide) (by decide)
          (by concrete_byte) (by concrete_byte) (by concrete_byte) (by concrete_byte))
        (by decide) (by apply writes <;> concrete_literal)
    | exact Step.lbu concreteFetched concreteDecoded (by concrete_read)
        (concreteSystem.loadByte _ _ _ (by decide) (by concrete_byte)) (by decide) (by apply writes <;> concrete_literal)
    | fail "no concrete step lemma applies")))

private def runSteps (steps : Nat) (source : TraceSource) : TacticM Unit := do
  let isPrefix := (← getMainTarget).getAppFn.isConstOf ``Prefix
  for remaining in (List.range steps).reverse do
    let count := Syntax.mkNumLit (toString remaining)
    if isPrefix then
      evalTactic (← `(tactic| apply (Prefix.next (count := $count))))
    else
      evalTactic (← `(tactic| apply (runStep (count := $count))))
    let goals ← getUnsolvedGoals
    let some stepGoal ← goals.findM? fun goal => do
      let some (_, lhs, _) := (← goal.getType).eq? | return false
      return lhs.isAppOfArity ``step 1
      | throwError "expected a Sail step goal"
    setGoals (stepGoal :: goals.erase stepGoal)
    withMainContext do
      let target ← getMainTarget
      let some (_, lhs, _) := target.eq? | throwError "expected a concrete Sail step"
      let machine ← instantiateMVars lhs.appArg!
      let machine ← if machine.isAppOfArity ``Initial.machine 1 then
          unfoldDefinition machine
        else pure machine
      unless machine.getAppFn.isConstOf ``sync do
        throwError "expected a synchronized snapshot, got {machine}"
      proveStep machine.appFn!.appArg! machine.appArg! source
    if isPrefix then
      let goals ← getUnsolvedGoals
      let some before ← goals.findM? fun goal => return (← goal.getType).isAppOfArity ``Ne 3
        | throwError "expected a before-return goal"
      setGoals (before :: goals.erase before)
      evalTactic (← `(tactic| simp only [Initial.machine, pcAt]; decide))
    let goals ← getUnsolvedGoals
    let some rest ← goals.findM? fun goal => do
      let target ← goal.getType
      if isPrefix then
        return target.isAppOfArity ``Prefix 4
      let some (_, lhs, _) := target.eq? | return false
      return lhs.isAppOfArity ``run 2
      | throwError "expected a remaining execution goal"
    setGoals (rest :: goals.erase rest)
  if isPrefix then
    evalTactic (← `(tactic| exact Prefix.done _))
  else
    evalTactic (← `(tactic| rfl))

/-- Prove a concrete Sail `run` equality or a `Concrete.Prefix` by applying
the existing step theorems. The initial state is `sync 0 frame snapshot`.
The supplied code table is contiguous, beginning at the given byte address. -/
elab "concrete_run" steps:num "from" base:num "using" code:term "," decodes:term : tactic =>
  runSteps steps.getNat (.contiguous base.getNat code decodes)

/-- Prove a concrete Sail run using the witness's linked instruction tables. -/
elab "concrete_run" steps:num "using" initial:term "," decodes:term : tactic =>
  runSteps steps.getNat (.linked initial decodes)

end Riscfree.RV32.Concrete
