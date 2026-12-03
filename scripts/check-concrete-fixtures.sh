#!/usr/bin/env bash
# Run from the riscfree root after building the concrete fixture code modules.
set -euo pipefail

export RISCFREE_CONCRETE_WRONG_ELF=${1:?pass the linked four-222 starter executable}
export RISCFREE_CONCRETE_RECURSIVE_ELF=${2:?pass the linked recursive starter executable}
export RISCFREE_CONCRETE_ORIGINAL_RECURSIVE_ELF=${3:?pass the linked original recursive starter executable}

{
    printf 'import InstructionTests.ConcreteWrongCode\nimport InstructionTests.ConcreteRecursiveCode\n'
    printf 'import InstructionTests.ConcreteOriginalRecursiveCode\n'
    cat proof/Riscfree/FixedElf.lean
    cat <<'LEAN'

open Riscfree Riscfree.RV32.Concrete

def checkConcreteFixtures : IO Unit := do
  let some wrongResult ← IO.getEnv "RISCFREE_CONCRETE_WRONG_ELF"
    | throw (IO.userError "missing wrong-result ELF path")
  let some recursive ← IO.getEnv "RISCFREE_CONCRETE_RECURSIVE_ELF"
    | throw (IO.userError "missing recursive ELF path")
  let some original ← IO.getEnv "RISCFREE_CONCRETE_ORIGINAL_RECURSIVE_ELF"
    | throw (IO.userError "missing original recursive ELF path")
  for (name, path, image, helpers) in
      [("four-222", wrongResult, Wrong.image, ["memcmp"]),
        ("recursive", recursive, Recursive.image, ["count_words"]),
        ("original-recursive", original, OriginalRecursive.image, [])] do
    IO.println s!"checking concrete fixture {name}"
    verifyUncompressed path
    verifyFixedRoutine path {
      symbol := "popcount128"
      image
      helperSymbols := helpers
      -- The byte checker uses the image and symbols. These names are used by the
      -- separate starter approval and proof checker.
      statement := .anonymous
      theoremName := .anonymous
      decoding := .anonymous }
#eval checkConcreteFixtures
LEAN
} | lake env lean --stdin
