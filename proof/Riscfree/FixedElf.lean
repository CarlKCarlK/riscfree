import Riscfree.Linked
import Riscfree.RV32.CallContract

namespace Riscfree

open RV32

structure FixedRoutine where
  symbol : String
  image : ExecutableImage
  helperSymbols : List String := []
  statement : Lean.Name
  theoremName : Lean.Name
  decoding : Lean.Name

def FixedRoutine.linked (routine : FixedRoutine) : Routine where
  symbol := routine.symbol
  instructions := routine.image.program.main
  helpers := routine.helperSymbols.zip routine.image.program.helpers
  correctness := routine.theoremName
  statement := routine.statement
  nonvacuity := []

private structure LoadSegment where
  address : Nat
  size : Nat
  offset : Nat
  fileSize : Nat
  flags : List Char

private def loadField (value : String) : IO Nat := do
  unless value.startsWith "0x" do
    throw (IO.userError s!"malformed ELF load field {value}")
  hex (value.drop 2).toString

def parseLoadFlags (tokens : List String) : List Char :=
  (String.join tokens).toList

def isWritableExecutable (flags : List Char) : Bool :=
  flags.contains 'W' && flags.contains 'E'

def isWritableStaticFlags (flags : List Char) : Bool :=
  flags == ['R', 'W']

private def loadSegments (path : String) (fileSize : Nat) : IO (List LoadSegment) := do
  let output ← IO.Process.run { cmd := "readelf", args := #["-lW", path] }
  let rows := (output.splitOn "\n").map columns
  unless rows.any (fun row => row.take 5 == ["Elf", "file", "type", "is", "EXEC"]) &&
      !rows.any (fun row => row.head? == some "DYNAMIC" || row.head? == some "INTERP") do
    throw (IO.userError "expected a static ELF executable")
  let segments ← (rows.filter (fun row => row.head? == some "LOAD")).mapM fun row => do
    let _ :: offset :: virtual :: physical :: files :: memory :: tail := row
      | throw (IO.userError "malformed ELF LOAD header")
    let address ← loadField virtual
    let physical ← loadField physical
    let size ← loadField memory
    let offset ← loadField offset
    let files ← loadField files
    unless address == physical && address + size ≤ 2^32 && files ≤ size &&
        offset + files ≤ fileSize do
      throw (IO.userError "ELF LOAD header disagrees with the fixed physical loader")
    let flags := parseLoadFlags tail.dropLast
    if isWritableExecutable flags then
      throw (IO.userError "ELF LOAD segment is both writable and executable")
    return { address, size, offset, fileSize := files, flags }
  if segments.isEmpty then throw (IO.userError "no ELF LOAD headers")
  return segments

private def checkMapping (loads : List LoadSegment) (address size offset : Nat)
    (flags : List Char) : IO Unit := do
  let hits := loads.filter fun load =>
    load.size != 0 && load.address < address + size && address < load.address + load.size
  let [load] := hits
    | throw (IO.userError "expected one ELF LOAD mapping for the checked bytes")
  unless 0 < size && load.flags == flags && load.address ≤ address &&
      address + size ≤ load.address + load.fileSize &&
      offset == load.offset + (address - load.address) do
    throw (IO.userError "checked bytes do not match the expected ELF LOAD mapping")

private structure Section where
  address : Nat
  offset : Nat
  size : Nat

private def readSection (path name : String) (required forbidden : List Char) :
    IO (Option Section) := do
  let output ← IO.Process.run { cmd := "readelf", args := #["-SW", path] }
  let rows := (output.splitOn "\n").filterMap fun line =>
    match line.splitOn "]" with
    | [_, fields] => some (columns fields)
    | _ => none
  let found := rows.filter (fun row => row.head? == some name)
  if found.isEmpty then return none
  let [[_, "PROGBITS", address, offset, size, _, flags, _, _, _]] := found
    | throw (IO.userError s!"expected one file-backed {name} section")
  unless required.all (fun flag => flags.contains flag) && !forbidden.any (fun flag => flags.contains flag) do
    throw (IO.userError s!"unexpected permissions on {name}")
  return some ⟨← hex address, ← hex offset, ← hex size⟩

def constantSection (path : String) : IO (Option (Nat × Nat × Nat)) := do
  return (← readSection path ".riscfree_constants" ['A'] ['W', 'X', 'T']).map fun pool =>
    (pool.address, pool.offset, pool.size)

private def isWritableStatic (load : LoadSegment) : Bool :=
  isWritableStaticFlags load.flags

def verifyFixedRoutine (path : String) (routine : FixedRoutine) : IO Unit := do
  unless routine.helperSymbols.length == routine.image.program.helpers.length do
    throw (IO.userError "every helper image must name exactly one linked symbol")
  let elf ← IO.FS.readBinFile path
  let loads ← loadSegments path elf.size
  let address ← symbolAddress path routine.symbol
  unless address == routine.image.entry.toNat do
    throw (IO.userError s!"{routine.symbol}: fixed entry address differs from the proof")
  let some text ← readSection path ".text" ['A', 'X'] ['W', 'T']
    | throw (IO.userError "missing .text")
  for (symbol, relative, code) in routine.linked.images do
    let actual ← symbolAddress path symbol
    unless (actual : Int) == (address : Int) + relative && text.address ≤ actual &&
        actual + code.length * 4 ≤ text.address + text.size do
      throw (IO.userError s!"{symbol}: fixed text range differs from the proof")
    let size := code.length * 4
    let offset := text.offset + (actual - text.address)
    checkMapping loads actual size offset ['R', 'E']
    unless (elf.extract offset (offset + size)).data.toList == instructionBytes (code.map Prod.fst) do
      throw (IO.userError s!"The linked {symbol} bytes differ from the Lean proof")
  match ← constantSection path, routine.image.constants with
  | none, none => pure ()
  | some (address, offset, size), some data =>
    unless address == data.address do
      throw (IO.userError "fixed constant address differs from the proof")
    checkMapping loads address size offset ['R']
    unless size == data.bytes.length &&
        (elf.extract offset (offset + size)).data.toList == data.bytes do
      throw (IO.userError "linked constant bytes differ from the proof")
    IO.println s!"constant pool: verified all {size} linked bytes at {address}"
  | _, _ => throw (IO.userError "ELF and proof disagree on the presence of a constant pool")
  let protectedRanges := (loads.filter (!isWritableStatic ·)).map fun load => (⟨load.address, load.size⟩ : ByteRange)
  let writableStatic := (loads.filter isWritableStatic).map fun load => (⟨load.address, load.size⟩ : ByteRange)
  unless protectedRanges == routine.image.reserved do
    throw (IO.userError "ELF protected load ranges differ from the proof")
  unless writableStatic == routine.image.writableStatic do
    throw (IO.userError "ELF writable static load ranges differ from the proof")
  verifyRoutine path routine.linked

end Riscfree
