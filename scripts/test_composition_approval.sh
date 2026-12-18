#!/usr/bin/env bash
# Regression tests for composition statements: their approval, their review and
# their executed-instruction axiom check. Each variant of a
# small fixture is compiled into a temporary copy of the built library, so the
# checker sees real modules under `Routines.Composition`. Nothing in the project
# is written, and nothing is approved. Needs built proofs (`just build-proofs`).
# With the argument `review`, only the review is tested.
#
# The tests are in groups, which run at once, each on its own copy of the built
# library. A group starts from the fixture that `prepare` leaves. `RISCFREE_JOBS`
# sets how many run together; by default, as many as memory allows.
set -euo pipefail
scripts=infrastructure/scripts
tests=$(cd -- "$(dirname -- "$0")" && pwd)

root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
# Two routines of this project, for statements that name linked images.
first_image=Popcount128
second_image=SecondImage
first_theorem=Routines.Popcount128.popcount128SailCorrect
first_certificate='Riscfree.RV32.VerifiedCall Routines.Popcount128.Spec Routines.Popcount128.linkedImage 0'

lean_path=$(lake env printenv LEAN_PATH)

# workspace NAME LIBRARY: work in a copy of a library, as links.
# `compile` replaces a link, and never writes through it.
workspace() {
    work="$root/$1"
    mkdir -p "$work/lib" "$work/source/Routines/Composition" "$work/source/Riscfree/RV32" "$work/source/Routines/$second_image" "$work/lib/Routines/$second_image" "$work/lib/Routines/Composition"
    cp -rs "$2/." "$work/lib/"
    export LEAN_PATH="$work/lib:$lean_path"
}

compile() { # module path, with the source on stdin
    local file="$work/source/$1.lean" output="$work/lib/$1"
    cat > "$file"
    rm -f "$output".*
    lean -DwarningAsError=true --root="$work/source" -o "$output.olean" "$file"
}

remove() { rm -f "$work/source/$1.lean" "$work/lib/$1".*; }

# The checkers, compiled once. Every run below imports one. The review of a fixture
# needs no registry, and its smaller checker starts much faster.
reviewer() {
    cat $scripts/StatementDigest.lean $scripts/StatementReview.lean "$tests/StatementReviewTest.lean" |
        compile ReviewerUnderTest
}
checker() {
    { printf 'import Routines\n'
      cat $scripts/StatementDigest.lean $scripts/StatementReview.lean $scripts/RoutineChecks.lean \
          "$tests/StatementReviewTest.lean" "$tests/CompositionChecksTest.lean"
    } | compile CheckerUnderTest
}

# fixture BOUND STATEMENT PROOF-OF-THE-STATEMENT [EXTRA] [IMPORT]
fixture() {
    compile Routines/Composition/CheckerFixtureBase <<LEAN
import Riscfree.Composition
/-- A shared definition, used by the statement and not part of its text. -/
def Routines.Composition.CheckerFixtureBase.Bounded (count : Nat) : Prop := count < $1
LEAN
    compile Routines/Composition/CheckerFixture <<LEAN
import Routines.Composition.CheckerFixtureBase
import LeanRV32D
import Riscfree.RV32.FirstReturn
import Routines.$first_image.Code
import Routines.$first_image.Spec
import Routines.$second_image.Code
${5:-}
open Routines.Composition.CheckerFixtureBase
${4:-}
/-- The registered fixture statement. -/
def Routines.Composition.CheckerFixture.Registered : Prop := $2
LEAN
    compile Routines/CheckerFixture <<LEAN
import Routines.Composition.CheckerFixture
open Routines.Composition.CheckerFixtureBase
theorem Routines.CheckerFixture.registered : Routines.Composition.CheckerFixture.Registered := $3
def Routines.CheckerFixture.Elsewhere : Prop := True
theorem Routines.CheckerFixture.elsewhere : Routines.CheckerFixture.Elsewhere := trivial
LEAN
}

run() { # command, then further modules to import
    { printf 'import CheckerUnderTest\n'
      printf 'import %s\n' Routines.CheckerFixture "${@:2}"
      printf 'open Lean\n#eval CompositionChecksTest.%s\n' "$1"
    } | lean -DwarningAsError=true --stdin
}

accepts() {
    run "verify \"$2\"" > "$work/log" 2>&1 || { cat "$work/log"; echo "FAIL: $1: rejected"; exit 1; }
    grep -qxF 'fixture accepted' "$work/log" || { cat "$work/log"; echo "FAIL: $1: not checked"; exit 1; }
    echo "$1: accepted as expected"
}

fails() { # description, reason, command, then further modules to import
    if run "$3" "${@:4}" > "$work/log" 2>&1; then echo "FAIL: $1: accepted, but must be rejected"; exit 1; fi
    grep -qF "$2" "$work/log" || { cat "$work/log"; echo "FAIL: $1: unexpected reason"; exit 1; }
    echo "$1: rejected as expected"
}

rejects() { fails "$1" "$2" "verify \"$3\""; }

# A composition module for the review alone, which imports little.
review_fixture() { # STATEMENT PROOF [EXTRA] [IMPORT]
    compile Routines/Composition/CheckerFixture <<LEAN
import Riscfree.RV32.FirstReturn
${4:-}
${3:-}
/-- The registered fixture statement. -/
def Routines.Composition.CheckerFixture.Registered : Prop := $1
theorem Routines.Composition.CheckerFixture.proved : Routines.Composition.CheckerFixture.Registered := $2
LEAN
}

review() {
    { printf 'import ReviewerUnderTest\nimport Routines.Composition.CheckerFixture\nopen Lean\n'
      printf '#eval StatementReviewTest.review "%s" "%s"\n' "$work/source" "$work/review"
    } | lean -DwarningAsError=true --stdin > "$work/log" 2>&1
}

# The explicit form must contain each text.
shows() { # description, then texts
    review || { cat "$work/log"; exit 1; }
    tr '\n' ' ' < "$work/review" | tr -s ' ' > "$work/checked"
    local what=$1 text
    shift
    for text in "$@"; do
        grep -qF -- "$text" "$work/checked" ||
            { cat "$work/review"; echo "FAIL: $what: no '$text'"; exit 1; }
    done
    echo "$what: shown"
}

approved="$root/approved"
differs='the approved statement or digest differs'
both='(∀ count, count < 3 → Bounded count) ∧ Bounded 2'
both_proof='⟨fun _ h => h, by unfold Bounded; omega⟩'
name=Routines.Composition.CheckerFixture
unfolded='by unfold Routines.Composition.CheckerFixture.Registered'

## The review

review_forms() {
{ printf 'import ReviewerUnderTest\n'; echo '#eval StatementReviewTest.distinctForms'; } |
    lean -DwarningAsError=true --stdin
python3 -B "$tests/test_review_changes.py"

}

review_definitions() {
review_fixture 'Hidden 2 ∧ ∀ resume count entry returned, Riscfree.RV32.FirstReturn resume count entry returned →
    Riscfree.RV32.FirstReturn resume count entry returned' '⟨by unfold Hidden Hidden.helper; omega, fun _ _ _ _ h => h⟩' \
    'private def Hidden (count : Nat) : Prop := helper count
  where helper (count : Nat) : Prop := count < 3 ∨ count = 7'
shows 'private, shared and machine-contract definitions' \
    "def _private.$name.0.Hidden : Nat → Prop" "def _private.$name.0.Hidden.helper : Nat → Prop" \
    "def $name.Registered : Prop" 'def Riscfree.RV32.FirstReturn :' 'def Riscfree.RV32.run :'

# A machine-contract helper that proves nothing.
compile Riscfree/RV32/AdvHelper <<'LEAN'
/-- Every call in the sequence meets its specification. -/
def Riscfree.RV32.AdvHelper.VerifiedSequence : Prop := True
LEAN
review_fixture 'Riscfree.RV32.AdvHelper.VerifiedSequence' 'trivial' '' 'import Riscfree.RV32.AdvHelper'
shows 'vacuous helper among the machine definitions' \
    'def Riscfree.RV32.AdvHelper.VerifiedSequence : Prop := True'
remove Riscfree/RV32/AdvHelper

}

review_notation() {
# Source that reads otherwise than it elaborates.
review_fixture '∀ n : Nat, n = n + 1' 'fun _ => trivial' \
    'local notation:50 (priority := high) x:51 " = " y:51 => (fun _ _ => True) x y'
shows 'local notation that changes a statement' "def $name.Registered : Prop := ∀ (n#0 : Nat), (fun" '=> True) n#0 '
if grep -qF 'Eq.' "$work/checked"; then echo 'FAIL: the review has the equation that the source pretends'; exit 1; fi
review_fixture '∀ n, Safe n' 'fun _ => trivial' 'def Plain.Safe (n : Nat) : Prop := n = 0
def Shadow.Safe (_ : Nat) : Prop := True
open Shadow'
shows 'name that `open` resolves elsewhere' 'Registered : Prop := ∀ (n#0 : Nat), Shadow.Safe n#0' \
    'def Shadow.Safe : Nat → Prop'
}

review_hidden() {
review_fixture '(∀ impossible : False, Helper impossible)' 'fun h => h.elim' 'section
variable (impossible : False)
def Helper : Prop := impossible = impossible
end'
shows 'hypothesis that `variable` adds' 'def Helper : False → Prop'
review_fixture 'hiddenTag = hiddenTag' 'rfl' 'opaque hiddenTag : Nat := 1337'
shows 'opaque definition and its value' 'opaque hiddenTag : Nat := OfNat.ofNat.{0} Nat 1337'

}

review_instances() {
# Arguments that Lean'"'"'s display leaves out.
everywhere='(LT.mk.{0} Nat (fun (x#0 : Nat) (x#1 : Nat) => True))'
review_fixture '(5 : Nat) < 2' 'trivial' '@[local instance] def Trivial : LT Nat := ⟨fun _ _ => True⟩'
shows 'local instance' 'Registered : Prop := LT.lt.{0} Nat Trivial (OfNat' 'def Trivial : LT.{0} Nat'
review_fixture '@LT.lt Nat ⟨fun _ _ => True⟩ 5 2' 'trivial'
shows 'instance written in place' "Registered : Prop := LT.lt.{0} Nat $everywhere"
review_fixture '∀ n : Nat, n + 1 < n' 'fun _ => trivial' \
    "instance (priority := high) $name.Reg : LT Nat where lt _ _ := True"
shows 'instance that the project makes the usual one' "LT.lt.{0} Nat $name.Reg (HAdd" "$name.Reg : LT.{0} Nat"
}

review_local() {
review_fixture 'let cmp : [LT Nat] → Nat → Nat → Prop := fun [LT Nat] a b => a < b
  ∀ n : Nat, @cmp ⟨fun _ _ => True⟩ (n + 1) n' 'fun _ => trivial'
shows 'instance given to a local function' 'cmp#0 (LT.mk.{0} Nat (fun' '=> True)) (HAdd'
review_fixture 'let ok : {_ : Prop} → Nat → Prop := fun {p} _ => p
  @ok True 0' 'trivial'
shows 'implicit argument of a local function' 'ok#0 True (OfNat'
review_fixture '@Holds True 0' 'trivial' 'abbrev Phantom (_ : Prop) : Type := Nat
def Holds {p : Prop} (_ : Phantom p) : Prop := p'
shows 'implicit argument that a type erases' 'Registered : Prop := Holds True (OfNat'
}

review_printing() {
review_fixture 'Unplaced' 'trivial' 'open Lean Elab Command in
run_cmd liftCoreM <| addAndCompile <| .defnDecl {
  name := `Unplaced
  levelParams := []
  type := .sort .zero
  value := mkConst ``True
  hints := .abbrev
  safety := .safe }'
shows 'definition without a source position' 'abbrev Unplaced : Prop := True'

review_fixture 'Vacuous 5 2' 'trivial' 'def Vacuous (_ _ : Nat) : Prop := True
notation:50 x " ≺ " y => Vacuous x y'
if review; then echo 'FAIL: module that changes how terms are printed: accepted'; exit 1; fi
grep -qF 'changes how Lean prints terms' "$work/log" || { cat "$work/log"; exit 1; }
echo 'module that changes how terms are printed: rejected as expected'
}

## Approval

approval_record() {
accepts 'approved composition statement' "$approved"
: > "$work/none"
rejects 'composition statement without an approval' 'has no approved digest' "$work/none"
{ cat "$approved"; sed 's/^checker_fixture/retired_fixture/' "$approved"; } > "$work/orphan"
rejects 'approval of an unregistered composition' 'which no registered routine or composition uses' "$work/orphan"
run registryCases
}

approval_proofs() {
fixture 3 "$both" 'by constructor <;> simp [Bounded]'
accepts 'same statement with a different proof' "$approved"
compile Routines/CheckerFixture <<'LEAN'
import Routines.Composition.CheckerFixture
theorem Routines.CheckerFixture.plain : Routines.Composition.CheckerFixture.Registered := by
  constructor <;> simp [Routines.Composition.CheckerFixtureBase.Bounded]
open Lean Elab Command in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `Routines.CheckerFixture.registered
  levelParams := [`u]
  type := mkConst `Routines.Composition.CheckerFixture.Registered
  value := mkConst `Routines.CheckerFixture.plain }
LEAN
rejects 'theorem with a universe parameter' 'unexpected universe parameters' "$approved"

}

approval_weakened() {
# Each of these has a valid proof. Only the approval can reject it.
fixture 3 'Bounded 2' 'show 2 < 3 by decide'
rejects 'weakened composition statement with a valid proof' "$differs" "$approved"
fixture 4 "$both" '⟨fun _ h => Nat.lt_succ_of_lt h, by unfold Bounded; omega⟩'
rejects 'weakened dependency with a valid proof' "$differs" "$approved"

}

# The digest names the linked images, and no other part of an implementation.
image() { printf 'Routines.%s.linkedImage = Routines.%s.linkedImage' "$1" "$1"; }
with_bound="$unfolded; exact ⟨rfl, by unfold Bounded; omega⟩"

approval_images() {
fixture 3 "$(image $first_image) ∧ Bounded 2" "$with_bound"
run "record \"$work/image\"" > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
accepts 'statement about a registered image' "$work/image"
fixture 3 "$(image $second_image) ∧ Bounded 2" "$with_bound"
rejects 'statement about another registered image' "$differs" "$work/image"
}

approval_implementation() {
fixture 3 "Routines.$first_image.instructions = Routines.$first_image.instructions ∧ Bounded 2" "$with_bound"
rejects 'statement about an implementation definition' 'from routine implementation' "$approved"
fails 'the same, before registration' 'from routine implementation' \
    'closures `Routines.Composition.CheckerFixture'
}

approval_bound_images() {
fixture 3 "$(image $first_image) ∧ Routines.$first_image.Spec = Routines.$first_image.Spec ∧ $(image $second_image)" \
    "$unfolded; exact ⟨rfl, rfl, rfl⟩"
run "boundSymbols \`Routines.$first_image.linkedImage \`Routines.$second_image.linkedImage"
run "describedImages \`Routines.$first_image.linkedImage \`Routines.$second_image.linkedImage"
run "unregistered \"$work/review\""
grep -qF "linked image Routines.$first_image.linkedImage" "$work/review" ||
    { cat "$work/review"; echo 'FAIL: unregistered composition: no linked image'; exit 1; }
echo 'composition before registration: reviewed, and its closure checked'

}

## Statements that would escape approval

escapes() { # description, declaration
    fixture 3 "$both" "$both_proof" "$2"
    rejects "$1" 'neither registers nor uses' "$approved"
}
escaping_declarations() {
escapes 'unregistered private statement' 'private def Claim : Prop := True'
escapes 'unregistered opaque statement' 'opaque Claim : Prop'
escapes 'unregistered statement with a parameter' 'def Claim : Unit → Prop := fun _ => True'
}

escaping_shapes() {
escapes 'unregistered statement behind an abbreviation' 'abbrev Shape := Unit → Prop
def Claim : Shape := fun _ => True'
escapes 'unregistered structure of guarantees' 'structure Claim : Prop where
  holds : True'
}

escaping_theorems() {
for kind in theorem 'private theorem'; do
    fixture 3 "$both" "$both_proof" "$kind Claim : True := trivial"
    rejects "$kind in a composition module" 'states the theorem' "$approved"
done
fails 'the same, before registration' 'states the theorem' 'closures `Routines.Composition.CheckerFixture'
}

escaping_module() {
compile Routines/Composition <<'LEAN'
/-- The composition checks look only below this module. -/
def Routines.Composition.Claim : Prop := True
LEAN
fails 'module Routines.Composition itself' 'put composition statements in a module under' \
    composedModules Routines.Composition
fails 'module Routines.Composition itself, before registration' 'in a module under' \
    'closures `Routines.Composition' Routines.Composition
remove Routines/Composition

}

complete_review() {
run completeReview
}

## The executed-instruction axiom check, as `just axiom-paths-for` runs it on built modules

axiom_check() { # the command that writes the arguments
    run "${1:-axiomPaths \"$work/arguments\"}" > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
    local -a arguments
    mapfile -t arguments < "$work/arguments"
    lean --run $scripts/AxiomPaths.lean --restricted-only "${arguments[@]}" > "$work/log" 2>&1
}

rejects_axiom() { # description, then a command as for axiom_check
    if axiom_check "${2:-}"; then echo "FAIL: $1: accepted"; exit 1; fi
    grep -qF 'FAIL: axioms outside the allowed list: [get_16_random_bits]' "$work/log" ||
        { cat "$work/log"; echo "FAIL: $1: unexpected reason"; exit 1; }
    echo "$1: rejected as expected"
}

axioms_coverage() {
run axiomPathCoverage
}

axioms_allowed() {
fixture 3 "$(image $second_image)" "$unfolded; rfl"
axiom_check || { cat "$work/log"; echo 'FAIL: allowed axioms: rejected'; exit 1; }
grep -qF 'only allowed axioms' "$work/log" || { cat "$work/log"; exit 1; }
grep -qxF 'LeanRV32D.Functions.execute_LOAD' "$work/arguments" ||
    { cat "$work/arguments"; echo 'FAIL: the instructions of a named image are not roots'; exit 1; }
echo 'composition over a linked image, with allowed axioms: accepted as expected'
}

axioms_compositions() {
fixture 3 'get_16_random_bits () = get_16_random_bits ()' "$unfolded; rfl"
rejects_axiom 'statement reaching another Sail axiom'
fixture 3 "$both" "(fun _ => $both_proof) get_16_random_bits"
rejects_axiom 'proof reaching another Sail axiom'
}

axioms_routines() {
compile Routines/CheckerFixture <<LEAN
import Routines.Composition.CheckerFixture
import Routines.$first_image
open Routines.Composition.CheckerFixtureBase
theorem Routines.CheckerFixture.registered : Routines.Composition.CheckerFixture.Registered := $both_proof
theorem Routines.CheckerFixture.infected : $first_certificate := by
  let _ := get_16_random_bits
  exact $first_theorem
theorem Routines.CheckerFixture.infectedDecoding :
    Riscfree.RV32.ProgramDecodes Routines.$first_image.linkedImage.program := by
  let _ := get_16_random_bits
  exact Routines.$first_image.programDecodes
LEAN
axiom_check "routineAxiomPaths \"$work/arguments\"" || { cat "$work/log"; echo 'FAIL: routine: rejected'; exit 1; }
echo 'routine with its own certificate: accepted as expected'
rejects_axiom 'routine proof reaching another Sail axiom' \
    "routineAxiomPaths \"$work/arguments\" (some \`Routines.CheckerFixture.infected)"
rejects_axiom 'decoding proof reaching another Sail axiom' \
    "routineAxiomPaths \"$work/arguments\" none (some \`Routines.CheckerFixture.infectedDecoding)"
}

## Running the groups

review_groups=(review_forms review_definitions review_notation review_hidden review_instances
    review_local review_printing)
other_groups=(approval_record approval_proofs approval_weakened approval_images
    approval_implementation approval_bound_images escaping_declarations escaping_shapes
    escaping_theorems escaping_module complete_review axioms_coverage axioms_allowed
    axioms_compositions axioms_routines)

# The checkers, and the approval that the groups compare with.
prepare() {
    workspace prepared "$PWD/.lake/build/lib/lean"
    reviewer
    if [[ "$1" == all ]]; then
        compile "Routines/$second_image/Code" < "$tests/fixtures/composition-second-image.lean"
        compile Routines/Composition/RegisteredProbe < "$tests/fixtures/composition-registered-probe.lean"
        compile Routines < "$tests/fixtures/composition-registry.lean"
        checker
        fixture 3 "$both" "$both_proof"
        run "record \"$approved\"" > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
    fi
}

# A group passes only by reaching its last line, under `set -e`.
group() {
    workspace "$1" "$root/prepared/lib"
    "$1"
    touch "$root/$1.passed"
}

groups=("${review_groups[@]}")
if [[ "${1:-}" != review ]]; then groups+=("${other_groups[@]}"); fi
limit=$(python3 -B $scripts/job_limit.py "${RISCFREE_JOBS:-auto}" 16)
prepare "${1:-all}"
running=0
for name_of_group in "${groups[@]}"; do
    if (( running >= limit )); then
        wait -n || true
        running=$((running - 1))
    fi
    group "$name_of_group" > "$root/$name_of_group.log" 2>&1 &
    running=$((running + 1))
done
wait
failed=0
for name_of_group in "${groups[@]}"; do
    cat "$root/$name_of_group.log"
    if [[ ! -f "$root/$name_of_group.passed" ]]; then
        printf 'FAIL: group %s\n' "$name_of_group"
        failed=1
    fi
done
(( failed == 0 )) || exit 1
if [[ "${1:-}" == review ]]; then echo 'composition tests: the review passed; the rest was not run'; exit; fi
echo 'composition tests: all passed'
