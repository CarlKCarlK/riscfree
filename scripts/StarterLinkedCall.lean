import InstructionTests.StarterLinkedCall

open Riscfree InstructionTests.StarterLinkedCall

def expectAccepted (path : String) (call : Call) (what : String) : IO Unit := do
  verifyUncompressed path
  verifyFixedRoutine path (routine call)
  IO.println s!"{what} accepted"

-- Use each wrong ELF's actual instruction words, so a byte mismatch cannot
-- mask a regression in the check for call targets.
def expectRejected (path : String) (call : Call) (what : String) : IO Unit := do
  verifyUncompressed path
  let rejection ← try
    verifyFixedRoutine path (routine call)
    pure none
  catch error =>
    pure (some error.toString)
  match rejection with
  | some message =>
    unless (message.splitOn "which is neither a helper image").length == 2 do
      throw (IO.userError message)
    IO.println s!"{what} rejected: {message}"
  | none => throw (IO.userError s!"{what} was accepted")

#eval show IO Unit from do
  let some scratch ← IO.getEnv "RISCFREE_LINKED_CALL_DIR"
    | throw (IO.userError "set RISCFREE_LINKED_CALL_DIR to the directory containing the fixture ELFs")
  expectAccepted (scratch ++ "/correct.elf") .helper "a call to the helper's entry"
  expectAccepted (scratch ++ "/own-entry.elf") .ownEntry "a recursive call to the routine's own entry"
  expectRejected (scratch ++ "/incorrect.elf") .helperMiddle "a call into the middle of the helper"
  expectRejected (scratch ++ "/own-middle.elf") .ownMiddle "a call into the middle of the routine itself"
  expectRejected (scratch ++ "/undeclared.elf") .undeclared "a call to an undeclared linked function"
