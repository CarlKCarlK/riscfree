import Lean
import Riscfree.Elf
import Helpers.Memmove.Code
import Helpers.Memmove.Shim

/-!
# Locating a pinned compiler helper in a linked executable

Trusted checker code, not proof. A routine that calls a compiler helper
reaches it through the helper's unmangled C symbol (`memmove`), a two-word
trampoline `auipc t1, hi; jr lo(t1)` that tail-calls the Rust body. The
body's mangled name carries a crate hash that changes between builds, so the
registry names it by its demangled path. `resolve` finds the body and the
trampoline and checks everything the certificate's premises depend on, or
throws:

* exactly one defined text symbol demangles to the registered path, once
  crate disambiguators (`[e68231bfee7728f5]`) are removed;
* that symbol's size and every byte equal the pinned table
  (`verifyElfSymbol`);
* exactly one text symbol has the shim's name, its size is 8, and its two
  words are exactly `shimUpperWord hi` and `shimJumpWord lo` for the `hi`
  and `lo` they encode;
* the trampoline's target, `shimBase + shimTarget hi lo`, is the body's
  address.

The result supplies the certificate's `reaches` premise and the two images'
placement. Nothing here is imported by a proof.
-/

namespace Riscfree.Helpers

/-- A pinned helper body and the certificate about it. -/
structure Entry where
  /-- The body's demangled path without crate disambiguators. -/
  path : String
  /-- The unmangled C symbol whose trampoline tail-calls the body. -/
  shim : String
  body : List (BitVec 32)
  certificate : Lean.Name

def registry : List Entry :=
  [{ path := "compiler_builtins::mem::memmove", shim := "memmove",
     body := Memmove.body.map Prod.fst, certificate := `Riscfree.Helpers.Memmove.call }]

/-- Where a resolved helper lies, and the trampoline's immediates. -/
structure Binding where
  shimAddress : Nat
  bodySymbol : String
  bodyAddress : Nat
  hi : BitVec 20
  lo : BitVec 12

/-- Remove every bracketed crate disambiguator from a demangled Rust path. -/
def stripDisambiguators (demangled : String) : String := Id.run do
  let mut result := ""
  let mut depth := 0
  for character in demangled.toList do
    if character == '[' then
      depth := depth + 1
    else if character == ']' then
      depth := depth - 1
    else if depth == 0 then
      result := result.push character
  return result

/-- Name, address and size of every defined text symbol. -/
def textSymbols (path : String) : IO (List (String × Nat × Nat)) := do
  let output ← IO.Process.run { cmd := "nm", args := #["-S", "--defined-only", path] }
  let rows := (output.splitOn "\n").map columns
  rows.filterMapM fun
    | [address, size, kind, name] =>
      if kind == "T" || kind == "t" then
        return some (name, ← hex address, ← hex size)
      else
        return none
    | _ => return none

/-- Demangle `names` in one `c++filt` run, one name per line. -/
def demangle (names : List String) : IO (List String) := do
  let output ← IO.Process.output { cmd := "c++filt", args := #["--format=rust"] }
    (some ("\n".intercalate names ++ "\n"))
  unless output.exitCode == 0 do
    throw (IO.userError s!"c++filt failed: {output.stderr}")
  let lines := (output.stdout.splitOn "\n").dropLast
  unless lines.length == names.length do
    throw (IO.userError "c++filt returned a different number of names")
  return lines

/-- The little-endian words of `count` words of `.text` from `address`. -/
def textWords (path : String) (address count : Nat) : IO (List (BitVec 32)) := do
  let sections ← IO.Process.run { cmd := "objdump", args := #["-h", "-j", ".text", path] }
  let [(_ :: ".text" :: sizeText :: baseText :: _ :: offsetText :: _)] :=
    (sections.splitOn "\n").map columns |>.filter (fun row => row[1]? == some ".text")
    | throw (IO.userError "Expected one .text section")
  let size ← hex sizeText
  let base ← hex baseText
  let offset ← hex offsetText
  unless base ≤ address && address + 4 * count ≤ base + size do
    throw (IO.userError "the trampoline lies outside .text")
  let elf ← IO.FS.readBinFile path
  let start := offset + (address - base)
  unless start + 4 * count ≤ elf.size do
    throw (IO.userError "the trampoline lies beyond the end of the file")
  return (List.range count).map fun index =>
    let byte (position : Nat) : Nat := (elf.get! (start + 4 * index + position)).toNat
    BitVec.ofNat 32 (byte 0 + byte 1 * 256 + byte 2 * 65536 + byte 3 * 16777216)

/-- Find and check `entry`'s body and trampoline in the executable at `path`. -/
def resolve (path : String) (entry : Entry) : IO Binding := do
  let symbols ← textSymbols path
  let demangled ← demangle (symbols.map (·.1))
  let bodies := (symbols.zip demangled).filter fun (_, name) => stripDisambiguators name == entry.path
  let [((bodySymbol, _, _), _)] := bodies
    | throw (IO.userError s!"expected one text symbol for {entry.path}, found {bodies.length}: \
        {bodies.map (·.1.1)}")
  let bodyAddress ← verifyElfSymbol path bodySymbol entry.body
  let shims := symbols.filter (·.1 == entry.shim)
  let [(_, shimAddress, shimSize)] := shims
    | throw (IO.userError s!"expected one text symbol {entry.shim}, found {shims.length}")
  unless shimSize == 8 do
    throw (IO.userError s!"{entry.shim} is {shimSize} bytes, not an 8-byte trampoline")
  let [upper, jump] ← textWords path shimAddress 2
    | throw (IO.userError s!"could not read the {entry.shim} trampoline")
  let hi := upper.extractLsb' 12 20
  let lo := jump.extractLsb' 20 12
  discard <| verifyElfSymbol path entry.shim [Memmove.shimUpperWord hi, Memmove.shimJumpWord lo]
  let target := (shimAddress + (Memmove.shimTarget hi lo).toNat) % 2 ^ 32
  unless target == bodyAddress do
    throw (IO.userError s!"the {entry.shim} trampoline reaches {target}, not {bodySymbol} at {bodyAddress}")
  IO.println s!"{entry.shim}: trampoline at {shimAddress} reaches {bodySymbol} at {bodyAddress}"
  return { shimAddress, bodySymbol, bodyAddress, hi, lo }

open Lean in
/-- Fail closed on a malformed registry: unique paths and shims, and each
certificate is a theorem in the environment. -/
def checkRegistry : CoreM Unit := do
  unless (registry.map (·.path)).Nodup && (registry.map (·.shim)).Nodup do
    throwError "helper registry: duplicate path or shim"
  for entry in registry do
    let some (.thmInfo _) := (← getEnv).find? entry.certificate
      | throwError "helper registry: {entry.certificate} is not a theorem"
    if entry.body.isEmpty then
      throwError "helper registry: {entry.path} has an empty body"

end Riscfree.Helpers
