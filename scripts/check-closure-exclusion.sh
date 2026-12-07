#!/usr/bin/env bash
# Check that no approved statement can depend on a compiler-helper
# certificate or a proof-only lemma library.
#
# Evaluates the starter's own `StatementDigest.lean` in an environment that
# imports the memmove certificate, the layer-2 lemmas, the byte-memory models
# and the starter's approved specification. It must reject:
#   - a declaration closure that reaches a certificate (`Helpers`);
#   - a declaration closure that reaches a layer-2 lemma (`Memory`);
#   - a specification whose imports reach a certificate.
# It must still accept a closure that uses `Riscfree.Mem.move` and compute
# the digest of the approved specification. Run after `build-proofs`, as
# `just closure-exclusion` does.
set -euo pipefail
cd "$(dirname "$0")/.." || exit 1
{ printf 'import Helpers.Memmove.Certificate\nimport Memory.Move\n'
  printf 'import Riscfree.Memory.Model\nimport Routines.Popcount128.Spec\n'
  cat starter/infrastructure/scripts/StatementDigest.lean
  cat <<'EOF'
open Lean in
def expectExcluded (what reason : String) (check : CoreM Unit) : CoreM Unit := do
  let failure ← try
      check
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some message := failure
    | throwError "closure exclusion: {what} was accepted, but must be rejected"
  unless (message.splitOn reason).length > 1 do
    throwError "closure exclusion: {what} was rejected for an unexpected reason: {message}"
  IO.println s!"closure exclusion: {what}: rejected as expected"

open Lean in
#eval show CoreM Unit from do
  StatementDigest.exclusionSelfTest
  let env ← getEnv
  expectExcluded "a closure that uses the memmove certificate's frame"
    "outside every approval closure (Helpers)"
    (discard <| StatementDigest.declarations env `Routines.Probe [`Riscfree.Helpers.Memmove.frame] {} #[])
  expectExcluded "a closure that uses a layer-2 lemma"
    "outside every approval closure (Memory)"
    (discard <| StatementDigest.declarations env `Routines.Probe [`Riscfree.Mem.moveByte] {} #[])
  expectExcluded "a specification that imports the memmove certificate"
    "outside every approval closure (Helpers)"
    (StatementDigest.checkImports env `Routines.Probe [`Helpers.Memmove.Certificate] {})
  discard <| StatementDigest.declarations env `Routines.Probe [`Riscfree.Mem.move] {} #[]
  IO.println "closure exclusion: a closure that uses Riscfree.Mem.move is accepted"
  let digest ← StatementDigest.compute "popcount128" `Routines.Popcount128.Spec
  IO.println s!"closure exclusion: the approved specification still digests ({digest})"
EOF
} | lake env lean -DwarningAsError=true --stdin
