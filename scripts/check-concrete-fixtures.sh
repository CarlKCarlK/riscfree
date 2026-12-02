#!/usr/bin/env bash
# Run from the riscfree root after building the two concrete fixture code modules.
set -euo pipefail

export RISCFREE_CONCRETE_WRONG_ELF=${1:?pass the linked four-222 starter executable}
export RISCFREE_CONCRETE_RECURSIVE_ELF=${2:?pass the linked recursive starter executable}

{
    printf 'import InstructionTests.ConcreteWrongCode\nimport InstructionTests.ConcreteRecursiveCode\n'
    cat proof/Riscfree/FixedElf.lean
    cat <<'LEAN'

open Riscfree Riscfree.RV32.Concrete

def checkConcreteFixtures : IO Unit := do
  let some wrongResult ← IO.getEnv "RISCFREE_CONCRETE_WRONG_ELF"
    | throw (IO.userError "missing wrong-result ELF path")
  let some recursive ← IO.getEnv "RISCFREE_CONCRETE_RECURSIVE_ELF"
    | throw (IO.userError "missing recursive ELF path")
  for (path, image, helper) in
      [(wrongResult, Wrong.image, "memcmp"), (recursive, Recursive.image, "count_words")] do
    verifyUncompressed path
    verifyFixedRoutine path {
      symbol := "popcount128"
      image
      helperSymbols := [helper]
      -- The byte checker uses the image and symbols. These names are used by the
      -- separate starter approval and proof checker.
      statement := .anonymous
      theoremName := .anonymous
      decoding := .anonymous }
#eval checkConcreteFixtures
LEAN
} | lake env lean --stdin
