#!/usr/bin/env bash
# Run from riscfree after seeding a disposable, clean starter export.
set -euo pipefail

fixture=$(realpath -- "${1:?pass the seeded starter export}")
source_directory=$PWD
mkdir -p "$fixture/proof/InstructionTests" "$fixture/results"
cp proof/InstructionTests/Concrete*.lean "$fixture/proof/InstructionTests/"
# Reuse the development build where Lake validates the copied traces.
for directory in lib/lean ir; do
    artifacts=.lake/build/$directory/InstructionTests
    mkdir -p "$fixture/$artifacts"
    cp -a --reflink=auto "$artifacts"/Concrete* "$fixture/$artifacts/"
done
# Build every copied fixture module before the declaration audit scans them.
sed -i '/^globs = /s/]$/, "InstructionTests.+"]/' "$fixture/lakefile.toml"

cd -- "$fixture" || exit 1
# The export has no Git metadata and can live inside another checkout.
export GIT_CEILING_DIRECTORIES
GIT_CEILING_DIRECTORIES=$(dirname -- "$fixture")

register() {
    local module=$1 namespace=$2 helpers=$3 certificate=$4
    cat > proof/Routines.lean <<LEAN
import Riscfree.Composition
import Riscfree.FixedElf
import InstructionTests.$module

namespace Routines

open Riscfree
open Riscfree.RV32.Concrete.$namespace

def registry : List FixedRoutine :=
  [ { symbol := "popcount128"
      image := image
      helperSymbols := $helpers
      theoremName := \`\`$certificate
      statement := \`\`Popcount128.Spec
      decoding := \`\`programDecodes } ]

def compositions : List CompositionStatement := []

end Routines
LEAN
}

expect_failure() {
    local name=$1 reason=$2
    shift 2
    if "$@" > "results/$name.log" 2>&1; then
        printf 'Unexpected success in %s\n' "$name" >&2
        exit 1
    fi
    grep -F -- "$reason" "results/$name.log" || { cat "results/$name.log" >&2; exit 1; }
}

evaluate_checker() {
    bash infrastructure/scripts/lake_rehash.sh +Routines
    { printf 'import Routines\n'
      cat infrastructure/scripts/StatementDigest.lean infrastructure/scripts/RoutineChecks.lean
      printf '%s\n' "$@"
    } | lake env lean -DwarningAsError=true --stdin
}

# Recheck a deliberately corrupted executable against the very same registry,
# object and certificate as the successful CLI invocation.
check_executable() {
    local object=$1 executable=$2 scratch=$3
    mkdir -p "$scratch"
    evaluate_checker "#eval RoutineChecks.runLinked \"$object\" \"$executable\" \"$scratch\" 0 1"
}

check_fixture() {
    local name=$1 module=$2 namespace=$3 helpers=$4
    local patch=$source_directory/scripts/fixtures/starter-popcount128-$name.patch
    git apply "$patch"
    register "$module" "$namespace" "$helpers" noCertificate
    if [[ "$name" == recursive ]]; then
        # This fixture intentionally compiles count_words with a global symbol.
        # Its outer certificate covers the helper call, while the helper has no
        # standalone approved contract for arbitrary external callers.
        expect_failure exported-helper '`count_words` is not verified yet' just check-counterexamples
        local logs
        logs=$(sed -n 's/^check-counterexamples: FAIL .* Logs: //p' results/exported-helper.log)
        evaluate_checker '#eval do' '  let _ ← RoutineChecks.checkStatements' \
            "  verifyUncompressed \"$logs/checked-executable\"" \
            "  for routine in Routines.registry do verifyFixedRoutine \"$logs/checked-executable\" routine"
    else
        just check-counterexamples | tee "results/$name.log"
    fi
    if [[ "$name" == four-222 ]]; then
        local checked
        checked=$(sed -n 's/^check-counterexamples: PASS .* Logs: //p' results/four-222.log)
        # The linked worker writes its negative fixtures in its own directory.
        test -f "$checked/linked-0/executable-popcount128-0.elf"
        test -f "$checked/linked-0/executable-popcount128-constant.elf"
        expect_failure changed-instructions 'bytes differ from the Lean proof' \
            check_executable "$checked/checked-routines.o" \
            "$checked/linked-0/executable-popcount128-0.elf" results/changed-instructions
        grep -q '^FAIL ' results/changed-instructions/linked-bytes.timing
        expect_failure changed-constants 'linked constant bytes differ' \
            check_executable "$checked/checked-routines.o" \
            "$checked/linked-0/executable-popcount128-constant.elf" results/changed-constants
        grep -q '^FAIL ' results/changed-constants/linked-bytes.timing
        expect_failure verify-incorrect 'one or more routines are proven incorrect' just verify
        register "$module" "$namespace" "$helpers" noZeroCertificate
        expect_failure zero-stack-only 'must prove VerifiedCall or IncorrectCall' just check-counterexamples
    fi
    git apply --reverse "$patch"
}

check_fixture four-222 ConcreteWrongContract Wrong '["memcmp"]'
check_fixture recursive ConcreteRecursiveContract Recursive '["count_words"]'
check_fixture original-recursive ConcreteOriginalRecursiveRun OriginalRecursive '[]'
