import Helpers.Resolve

/-!
Untrusted drafting convenience for routines that call a certified compiler
helper (Step 6 Option 6A).

Runs `Riscfree.Helpers.resolve` on a linked ELF to confirm the pinned helper
bytes and trampoline, then prints the symbol names, addresses, offsets, and
`(hi, lo)` immediates needed in `Code.lean` and `Routines.lean`.

This script is not part of `RoutineChecks.lean` or the trusted base: `just
prove` still verifies every linked byte of the caller, trampoline, and helper
body independently via `verifyFixedRoutine`.
-/

namespace HelperBindings

open Riscfree.Helpers

private def hex32 (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

private def signedOffset (fromAddr toAddr : Nat) : Int :=
  (toAddr : Int) - (fromAddr : Int)

private def formatSignedHex (offset : Int) : String :=
  if offset < 0 then
    "-0x" ++ String.ofList (Nat.toDigits 16 (-offset).toNat)
  else
    "0x" ++ String.ofList (Nat.toDigits 16 offset.toNat)

def run (elfPath : String) (callerSymbol? : Option String := none) : IO Unit := do
  let symbols ← textSymbols elfPath
  let callerAddr? ← match callerSymbol? with
    | none => pure none
    | some sym =>
      match symbols.filter (·.1 == sym) with
      | [(_, addr, _)] => pure (some (sym, addr))
      | foundSyms =>
        throw (IO.userError s!"expected one text symbol {sym}, found {foundSyms.length}")
  let mut found := 0
  for entry in registry do
    let result ← (resolve elfPath entry).toBaseIO
    match result with
    | .error err =>
      IO.eprintln s!"skip {entry.shim} ({entry.path}): {err}"
    | .ok binding =>
      found := found + 1
      let bodyRelShim := signedOffset binding.shimAddress binding.bodyAddress
      IO.println s!"helper: {entry.shim} ({entry.path})"
      IO.println s!"  certificate:  {entry.certificate}"
      IO.println s!"  shim symbol:  {entry.shim} @ {hex32 binding.shimAddress}"
      IO.println s!"  body symbol:  {binding.bodySymbol} @ {hex32 binding.bodyAddress}"
      IO.println s!"  hi := {hex32 binding.hi.toNat}, lo := {hex32 binding.lo.toNat}"
      IO.println s!"  body offset from shim: {formatSignedHex bodyRelShim}"
      if let some (callerSym, callerAddr) := callerAddr? then
        let shimOff := signedOffset callerAddr binding.shimAddress
        let bodyOff := signedOffset callerAddr binding.bodyAddress
        IO.println s!"  caller:       {callerSym} @ {hex32 callerAddr}"
        IO.println s!"  Code.lean helpers:"
        IO.println s!"    [⟨{formatSignedHex shimOff}, Memmove.shimAt {hex32 binding.hi.toNat} {hex32 binding.lo.toNat}⟩, ⟨{formatSignedHex bodyOff}, Memmove.body⟩]"
        IO.println s!"  Routines.lean helper symbols:"
        IO.println s!"    [\"{entry.shim}\", \"{binding.bodySymbol}\"]"
  if found == 0 then
    throw (IO.userError s!"no registered compiler helpers resolved in {elfPath}")

end HelperBindings
