import InstructionTests.StarterLinkedCall

open Riscfree InstructionTests.StarterLinkedCall

def checkElfs (good bad : String) : IO Unit := do
  verifyUncompressed good
  verifyFixedRoutine good (routine false)
  verifyUncompressed bad
  -- Use the wrong ELF's actual instruction words, so a byte mismatch
  -- cannot mask a regression in the check for helper entry addresses.
  let rejection ← try
    verifyFixedRoutine bad (routine true)
    pure none
  catch error =>
    pure (some error.toString)
  match rejection with
  | some message =>
    unless (message.splitOn "which is neither a helper image").length == 2 do
      throw (IO.userError message)
    IO.println s!"wrong call target rejected: {message}"
  | none => throw (IO.userError "call into the middle of callee was accepted")

#eval show IO Unit from do
  let some scratch ← IO.getEnv "RISCFREE_LINKED_CALL_DIR"
    | throw (IO.userError "set RISCFREE_LINKED_CALL_DIR to the directory containing the fixture ELFs")
  checkElfs (scratch ++ "/correct.elf") (scratch ++ "/incorrect.elf")
