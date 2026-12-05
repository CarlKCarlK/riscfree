import Riscfree.Elf
import Riscfree.RV32.Decode
import Riscfree.RV32.Supported
import Riscfree.RV32.ABI

/-!
# Connecting verified routines to linked executables

A `Routine` names a linked symbol, the instruction table its proof decodes,
the theorem that proves its approved statement, and the routines it calls.
The checks here run outside the proofs, in the linked-byte check that
`just prove` runs: they compare an executable's bytes with the table and
resolve every control transfer in the table.

## Control transfers fail closed

A static check cannot determine the target of an arbitrary indirect jump, so
`transfers` accepts only these forms and rejects everything else:

* a conditional branch or `jal x0` whose target is an instruction of the
  routine (not the `jalr` of a call pair);
* `ret` (`jalr x0, 0(ra)`), whose target is the caller's return address,
  which the theorem's premises and conclusion govern;
* a call or tail call to another routine, either `jal` with a link register
  or a tail `jal x0` that leaves the routine, or an `auipc r` immediately
  followed by `jalr rd, imm(r)`; its target is computed from the immediates.

Every call and tail-call target must be the first instruction of one of the
routine's helper images, or a declared callee, at the byte offset the proof
assumes. Helper images are checked the same way: their exact bytes at their
symbols, their offsets from the routine, and their own control transfers. The last instruction must end the routine (`ret`, a jump,
or a tail call), so execution never runs past the checked bytes. Any other
`jalr` is rejected with an explanation.

## Instructions fail closed

Before any of that, every entry must be `RV32.Supported`: its word must be one
of the 45 supported RV32IM instructions (`RV32.classify`, an allowlist read
from the word's bits), and its AST must have exactly that word's fields. Every
other word, including atomic, floating-point, vector, compressed, fence, CSR,
system, privileged, custom, and unknown encodings, is rejected with the word,
its byte offset, and its excluded family. The one exception is the trap
marker `unimp`, recorded with an exact `ILLEGAL` placeholder. A step
fetching the actual word fails (`RV32.trapStops`), so successful runs
never reach it. The encoding check uses the linked bytes independently of
the compiler's target settings. See
`docs/supported-instructions.md`.
-/

namespace Riscfree

open LeanRV32D LeanRV32D.Functions RV32IM

structure Routine where
  /-- The linked symbol, a global function of the `routines` crate. -/
  symbol : String
  /-- The table whose words the proof decodes. -/
  instructions : List (BitVec 32 × instruction)
  /-- The theorem that proves `statement`. -/
  correctness : Lean.Name
  /-- The reviewed statement, a `def ... : Prop` in a `Spec` module. -/
  statement : Lean.Name
  /-- Theorems that exhibit machines satisfying the statement's premises. -/
  nonvacuity : List Lean.Name
  /-- Each routine this one calls or tail-calls, with the byte offset from this
  routine's first instruction to the callee's that the proof assumes. -/
  callees : List (String × Int) := []
  /-- A theorem `<statement namespace>.Correct <program> n` for a literal `n`:
  the proven stack requirement in bytes, a bound on every stack byte the
  routine reads or writes, including in nested calls. The checks report it
  beside the reviewed budget. -/
  stack : Option Lean.Name := none
  /-- Helper images the routine executes within its own trace, each with its
  linked symbol. Their tables and offsets are the statement's
  `Program.helpers`, in this order. -/
  helpers : List (String × RV32.Image) := []

/-- A resolved transfer out of the routine: the instruction index and the
target's byte offset from the routine's first instruction. -/
structure ExternalTransfer where
  index : Nat
  offset : Int
  /-- Whether the low bit of the target is cleared, as `jalr` does. -/
  masked : Bool

def isZero (register : regidx) : Bool := register == RV32.reg 0

def isReturn : instruction → Bool
  | .JALR (immediate, source, destination) =>
    immediate == 0 && source == RV32.reg 1 && isZero destination
  | _ => false

/-- The index of the `jalr` that consumes an `auipc` at `index - 1`, if any. -/
def callPair (instructions : List (BitVec 32 × instruction)) (index : Nat) : Option Int :=
  match instructions[index - 1]?, instructions[index]? with
  | some (_, .UTYPE (high, link, .AUIPC)), some (_, .JALR (low, source, _)) =>
    if index > 0 && source == link && !isZero link then
      some (4 * (index - 1 : Nat) + high.toInt * 4096 + low.toInt)
    else none
  | _, _ => none

def unsupported (symbol : String) (index : Nat) (reason : String) : Except String Unit :=
  .error s!"{symbol}: instruction {index} (byte offset {4 * index}): {reason}"

def hexWord (word : BitVec 32) : String :=
  let digits := Nat.toDigits 16 word.toNat
  "0x" ++ String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

/-- Require a supported word and its exact AST, or the exact trap placeholder. -/
def checkSupported (symbol : String) (index : Nat) (word : BitVec 32) (operation : instruction) :
    Except String Unit :=
  if RV32.isTrapEntry word operation then pure () else
  match RV32.classify word with
  | none => unsupported symbol index s!"word {hexWord word} is {RV32.excluded word}, which is not \
      one of the 45 supported RV32IM instructions (docs/supported-instructions.md)"
  | some fields =>
    unless RV32.supportedCheck word operation do
      unsupported symbol index s!"word {hexWord word} is `{fields.mnemonic.name}`, but the table \
        gives it a different Sail AST"

/-- Check control transfers with a final-call exception supplied by the
terminal graph check. -/
private def transfersWith (routine : Routine) (terminates : ExternalTransfer → Bool) :
    Except String (List ExternalTransfer) := do
  let instructions := routine.instructions
  let length := instructions.length
  let symbol := routine.symbol
  if length == 0 then throw s!"{symbol}: empty instruction table"
  -- Indices of `jalr`s that complete a call pair; nothing may branch to them.
  let pairEnds := (List.range length).filter fun index => (callPair instructions index).isSome
  let checkLocal (index : Nat) (offset : Int) : Except String Unit := do
    let target := 4 * (index : Int) + offset
    unless 0 ≤ target && target < 4 * length && target % 4 == 0 do
      unsupported symbol index s!"branch target {target} is outside the routine"
    if pairEnds.contains (target / 4).toNat then
      unsupported symbol index "branch into the middle of a call pair"
  for ((word, operation), index) in instructions.zipIdx do
    checkSupported symbol index word operation
  let mut external := []
  for ((_, operation), index) in instructions.zipIdx do
    match operation with
    | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .LOAD _ | .STORE _ | .MUL _ | .DIV _ | .REM _ => pure ()
    | .UTYPE (_, _, .LUI) | .UTYPE (_, _, .AUIPC) => pure ()
    | .ILLEGAL _ => pure ()
    | .BTYPE (immediate, _, _, _) => checkLocal index immediate.toInt
    | .JAL (immediate, destination) =>
      let target := 4 * (index : Int) + immediate.toInt
      if isZero destination && 0 ≤ target && target < 4 * length then
        checkLocal index immediate.toInt
      else
        external := external ++ [{ index, offset := target, masked := false }]
    | .JALR _ =>
      if isReturn operation then pure ()
      else match callPair instructions index with
        | some target => external := external ++ [{ index, offset := target, masked := true }]
        | none => unsupported symbol index ("indirect jump whose target is not determined by \
            an auipc/jalr pair; only `ret` and resolved calls are supported")
    -- `checkSupported` has already rejected every other instruction.
    | _ => unsupported symbol index "instruction outside the supported RV32IM subset"
  let some (_, last) := instructions.getLast? | throw s!"{symbol}: empty instruction table"
  let ends := match last with
    | .JAL (_, destination) => isZero destination
    | .JALR (_, _, destination) => isZero destination
    | .ILLEGAL _ => true
    | _ => false
  unless ends || external.any (fun transfer => transfer.index + 1 == length && terminates transfer) do
    throw s!"{symbol}: the last instruction does not end the routine, so execution could run \
      past the checked bytes"
  return external

/-- The original control-flow rule for routines with a returning certificate. -/
def transfers (routine : Routine) : Except String (List ExternalTransfer) :=
  transfersWith routine (fun _ => false)

/-- The Sail executors of the instructions in a table, the `--root` arguments
of `scripts/AxiomPaths.lean`. -/
def executors (instructions : List (BitVec 32 × instruction)) : List Lean.Name :=
  let name : instruction → Option String
    | .RTYPE _ => "RTYPE" | .ITYPE _ => "ITYPE" | .SHIFTIOP _ => "SHIFTIOP" | .LOAD _ => "LOAD"
    | .STORE _ => "STORE" | .MUL _ => "MUL" | .DIV _ => "DIV" | .REM _ => "REM"
    | .UTYPE _ => "UTYPE" | .BTYPE _ => "BTYPE" | .JAL _ => "JAL" | .JALR _ => "JALR"
    | _ => none
  let names := instructions.filterMap fun (_, operation) => name operation
  (names.foldl (fun found item => if found.contains item then found else found ++ [item]) []).map
    fun item => (`LeanRV32D.Functions).str s!"execute_{item}"

/-- The address of a defined text symbol, read with GNU `nm`. -/
def symbolAddress (path symbol : String) : IO Nat := do
  let symbols ← IO.Process.run { cmd := "nm", args := #["--defined-only", path] }
  let rows := (symbols.splitOn "\n").map columns |>.filter fun row => row.getLast? == some symbol
  let [[address, kind, _]] := rows
    | throw (IO.userError s!"Expected one {symbol} symbol in {path}")
  unless kind == "T" || kind == "t" do
    throw (IO.userError s!"Expected {symbol} to be a text symbol in {path}")
  hex address

/-- The routine's images: its own table at offset 0, then its helper images,
each with its linked symbol. -/
def Routine.images (routine : Routine) : List (String × Int × List (BitVec 32 × instruction)) :=
  (routine.symbol, 0, routine.instructions) ::
    routine.helpers.map fun (symbol, image) => (symbol, image.offset, image.code)

private def fixedAddress (entry : Nat) (relative : Int) : Nat :=
  Int.toNat ((entry + relative) % 2 ^ 32)

private def transferAddress (entry : Nat) (relative : Int) (masked : Bool) : Nat :=
  let target := fixedAddress entry relative
  if masked then target - target % 2 else target

/-- Check the terminal graph starting from a resolved target. Both branch
arms must reach the designated canonical word. Returns, unresolved jumps,
out-of-image fallthrough and fuel exhaustion fail closed. -/
private def reachesDesignatedTrap (images : List (String × Int × RV32.Code))
    (entry trap : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    let found := images.findSome? fun (symbol, offset, code) =>
      let first := fixedAddress entry offset
      if first ≤ pc && pc < first + 4 * code.length && (pc - first) % 4 == 0 then
        let index := (pc - first) / 4
        code[index]?.map fun instruction => (symbol, offset, code, index, instruction)
      else none
    match found with
    | none => false
    | some (symbol, offset, code, index, (word, op)) =>
      match checkSupported symbol index word op with
      | .error _ => false
      | .ok () =>
        let follow := reachesDesignatedTrap images entry trap fuel
        let here := offset + 4 * (index : Int)
        let followNext := index + 1 < code.length && follow (fixedAddress entry (here + 4))
        if RV32.isTrapEntry word op then pc == trap else
        match op with
        | .BTYPE (imm, _, _, _) =>
          follow (fixedAddress entry (here + imm.toInt)) && followNext
        | .JAL (imm, _) => follow (fixedAddress entry (here + imm.toInt))
        | .JALR _ =>
          if isReturn op then false else
            match callPair code index with
            | some relative => follow (transferAddress entry (offset + relative) true)
            | none => false
        | _ => followNext

/-- Allow final calls with an exact trap target reached along every checked
route from the callee entry. The linked checker also checks all image bytes
and resolved targets. The outcome theorem checks the actual execution. -/
def checkedTransfers (routine : Routine) (symbol : String) (offset : Int) (code : RV32.Code)
    (entry : Nat) (trap : Option Nat) : Except String (List ExternalTransfer) :=
  transfersWith { routine with symbol, instructions := code } fun transfer =>
    match trap with
    | none => false
    | some address =>
      let target := transferAddress entry (offset + transfer.offset) transfer.masked
      reachesDesignatedTrap routine.images entry address 1024 target

/-- Check a routine in a linked executable: the exact bytes of its own table
and of each helper image at its symbol, each helper at the offset the proof
assumes, and that every call and tail call from any image reaches the first
instruction of a helper image or a declared callee at the offset the proof
assumes. -/
def verifyRoutine (path : String) (routine : Routine) (trap : Option Nat := none) : IO Unit := do
  let address ← symbolAddress path routine.symbol
  let mut resolved := 0
  for (symbol, imageOffset, instructions) in routine.images do
    let external ← match checkedTransfers routine symbol imageOffset instructions address trap with
      | .ok external => pure external
      | .error message => throw (IO.userError message)
    let imageAddress ← verifyElfSymbol path symbol (instructions.map Prod.fst)
    unless (imageAddress : Int) - address == imageOffset do
      throw (IO.userError s!"{routine.symbol}: helper {symbol} is at offset \
        {(imageAddress : Int) - address}, but its proof assumes {imageOffset}")
    for transfer in external do
      let relative := imageOffset + transfer.offset
      let target := transferAddress address relative transfer.masked
      let helper := routine.helpers.any fun (_, image) =>
        (address : Int) + image.offset == (target : Int)
      let declared ← routine.callees.filterMapM fun (callee, offset) => do
        let calleeAddress ← symbolAddress path callee
        pure (if calleeAddress == target && (address : Int) + offset == (calleeAddress : Int) then
          some callee else none)
      -- A resolved call back to this image's entry is a recursive call.
      let selfCall := (address : Int) + imageOffset == (target : Int)
      unless selfCall || helper || !declared.isEmpty do
        throw (IO.userError s!"{symbol}: the transfer at byte offset {4 * transfer.index} \
          reaches 0x{String.ofList (Nat.toDigits 16 target)}, which is neither a helper image of \
          {routine.symbol} nor a declared callee at the offset its proof assumes")
      resolved := resolved + 1
  IO.println s!"{routine.symbol}: {routine.instructions.length} instructions and \
    {routine.helpers.length} helper images, {resolved} resolved calls, every control transfer checked"

end Riscfree
