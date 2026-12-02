#!/usr/bin/env bash
# Usage: scripts/starter-behavioral-experiments.sh DEV_COPY SEEDED_PATCH STACK_PATCH [CANARY_PATCH [OPT0_PATCH]]
# CANARY_PATCH is the CANARY loophole implementation with its proof ported to
# the current contract (scripts/fixtures/starter-popcount128-canary-ported.patch).
# Use absolute paths. The dev copy must contain the current starter export.
# The approval gate is expected to reject an export awaiting owner approval.
# Check the proof and linked bytes separately so the experiments can run then.
set -euo pipefail

dev=${1:?dev copy}
seeded=${2:?seeded patch}
stack=${3:?stack patch}
canary=${4:-}
opt0=${5:-}
cd "$dev" || exit 1
exec {lock}>"$(git rev-parse --git-path riscfree-behavioral-experiments.lock)"
flock -n "$lock" || { echo "A behavioral experiment is already running in this dev copy." >&2; exit 1; }

log_root="$HOME/deldir/riscfree-starter/logs"
mkdir -p "$log_root"
logs=$(mktemp -d "$log_root/behavioral.XXXXXXXX")
approvals=proof/Routines/approved-statements.txt
spec=proof/Routines/Popcount128/Spec.lean
registry=proof/Routines.lean
source=src/lib.rs
active_patch=
original_file=

log() { printf '[%s] %s\n' "$(date +%H:%M:%S)" "$*"; }

# Restore an edited file before reversing a patch: the CANARY test edits a
# file that its patch created or changed.
restore_source() {
    if [[ -n "$original_file" ]]; then
        cp "$logs/original" "$original_file" || return
        original_file=
    fi
    if [[ -n "$active_patch" ]]; then
        git apply --reverse "$active_patch" || return
        active_patch=
    fi
}

backup_source() {
    cp "$1" "$logs/original"
    original_file=$1
}

expect_reject() {
    local reason=$1 name=$2
    shift 2
    if "$@" > "$logs/$name.log" 2>&1; then
        log "FAIL $name was accepted"
        return 1
    fi
    if ! grep -Eq "$reason" "$logs/$name.log"; then
        log "FAIL $name was rejected for another reason"
        tail -15 "$logs/$name.log"
        return 1
    fi
    log "PASS $name rejected"
}

run_checker() {
    local mode=$1 output
    local -a paths
    local object= executable=
    if [[ "$mode" == candidate || "$mode" == linked ]]; then
        output=$(python3 infrastructure/scripts/build_harness.py infrastructure/emulator) || return
        mapfile -t paths <<< "$output"
        executable=${paths[0]}
        object=${paths[1]}
    fi
    {
        printf 'import Routines\n'
        cat infrastructure/scripts/{StatementDigest,RoutineChecks}.lean
        cat <<'LEAN'
#eval do
  let env ← Lean.getEnv
  let some (.defnInfo registryValue) := env.find? ``Routines.registry
    | throwError "Routines.registry must be a definition"
  let [routine] := Routines.registry | throwError "expected only popcount128"
  let [(table, images)] ← RoutineChecks.registryTables registryValue.value
    | throwError "expected one table"
LEAN
        case "$mode" in
            candidate)
                printf '  let (computed, program) ← RoutineChecks.checkContract routine table images\n'
                printf '  unless computed == "%s" do throwError "statement digest changed"\n' "$digest"
                printf '  IO.println (← RoutineChecks.stackReport routine program)\n'
                printf '  RoutineChecks.checkObject "%s"\n' "$object"
                printf '  Riscfree.verifyRoutine "%s" routine\n' "$executable"
                printf '  RoutineChecks.checkUncompressed "%s" "%s"\n' "$executable" "$logs"
                printf '  IO.FS.writeFile "%s/axiom-path-arguments" ("\\n".intercalate (← RoutineChecks.axiomPathArguments))\n' "$logs"
                ;;
            linked)
                printf '  Riscfree.verifyRoutine "%s" routine\n' "$executable"
                ;;
            edited)
                printf '  let (computed, _) ← RoutineChecks.checkContract routine table images\n'
                printf '  RoutineChecks.requireApproval routine computed [{ symbol := routine.symbol, statement := routine.statement, digest := "%s" }]\n' "$digest"
                ;;
            decoy)
                printf '  discard <| RoutineChecks.checkContract routine table images\n'
                ;;
        esac
    } | lake env lean -DwarningAsError=true --stdin
}

check_candidate() {
    local name=$1
    log "Checking $name"
    local -a arguments
    {
        just audit-proofs &&
        run_checker candidate &&
        mapfile -t arguments < "$logs/axiom-path-arguments" &&
        lake env lean --run infrastructure/scripts/AxiomPaths.lean "${arguments[@]}" &&
        just emulate &&
        [[ "$(sha256sum "$approvals")" == "$approval_fingerprint" ]]
    } > "$logs/$name.log" 2>&1 || { tail -25 "$logs/$name.log"; return 1; }
    log "PASS $name proof, linked bytes, axioms, QEMU, and identical digest;$(sed -n \
        's/^popcount128: proven stack requirement \([0-9]*\) bytes.*/ proven stack requirement \1 bytes/p' \
        "$logs/$name.log")"
}

trap restore_source EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
approval_fingerprint=$(sha256sum "$approvals")
record=$(just statement-digest popcount128 Routines.Popcount128.Spec | tail -1)
[[ "$record" =~ ^popcount128\ Routines\.Popcount128\.Spec\ ([a-f0-9]{64})$ ]]
digest=${BASH_REMATCH[1]}
log "Logs in $logs"
log "Candidate digest record $record"

check_candidate original
expect_reject 'expected a symbol, statement and SHA-256 digest|approved statement or digest differs|has no approved digest' \
    unapproved-export just verify

for fixture in "$seeded" "$stack"; do
    git apply "$fixture"
    active_patch=$fixture
    name=${fixture##*/}
    check_candidate "${name%.patch}"
    restore_source
done

if [[ -n "$opt0" ]]; then
    git apply "$opt0"
    active_patch=$opt0
    check_candidate opt0
    grep -Fq 'popcount128: proven stack requirement 48 bytes, within the reviewed budget of 64 bytes' \
        "$logs/opt0.log"
    # Replay with the fixture applied so the helper proofs are in the build.
    just kernel-check > "$logs/opt0-kernel.log" 2>&1 || { tail -25 "$logs/opt0-kernel.log"; exit 1; }
    log "PASS level-0 kernel-check ($(grep -c '^replayed' "$logs/opt0-kernel.log") replays)"
    restore_source
fi

backup_source "$source"
sed -i 's/^    total$/    total + 1/' "$source"
expect_reject 'bytes differ from the Lean proof' wrong-implementation run_checker linked
restore_source

backup_source "$spec"
sed -i '/^  entry : CallEntry /a\  extra : True := trivial' "$spec"
lake build Routines > "$logs/edited-build.log" 2>&1 || { tail -25 "$logs/edited-build.log"; exit 1; }
expect_reject 'approved statement or digest differs' edited-statement run_checker edited
restore_source

# Name a different table constant without changing the theorem.
backup_source "$registry"
sed -i 's|      instructions := Popcount128.instructions|      instructions := Popcount128Alias.instructions|' "$registry"
sed -i '/^namespace Routines$/a\namespace Popcount128Alias\ndef instructions : Riscfree.RV32.Code := Popcount128.instructions.take 27\nend Popcount128Alias' "$registry"
lake build Routines > "$logs/decoy-build.log" 2>&1 || { tail -25 "$logs/decoy-build.log"; exit 1; }
expect_reject 'must be exactly the registered table' decoy-table run_checker decoy
restore_source

# The CANARY loophole: a volatile store to a global at 0x80001f58 proved the
# earlier statement by choosing a 2 GiB stack. The reviewed budget rejects
# that stack, and with a stack within the budget the write rule rejects the
# store, because some admissible caller's stack excludes the global.
if [[ -n "$canary" ]]; then
    git apply "$canary"
    active_patch=$canary
    expect_reject 'stackBytes ≤ stackBudget' canary-over-budget lake build Routines.Popcount128
    backup_source proof/Routines/Popcount128.lean
    sed -i 's/^private def stackBytes : Nat := 0x80002000$/private def stackBytes : Nat := 64/' \
        proof/Routines/Popcount128.lean
    grep -q '^private def stackBytes : Nat := 64$' proof/Routines/Popcount128.lean
    expect_reject 'omega could not prove the goal' canary-within-budget lake build Routines.Popcount128
    restore_source
    lake build Routines > "$logs/canary-restore.log" 2>&1 || { tail -25 "$logs/canary-restore.log"; exit 1; }
fi

[[ "$(just statement-digest popcount128 Routines.Popcount128.Spec | tail -1)" == "$record" ]]
[[ "$(sha256sum "$approvals")" == "$approval_fingerprint" ]]
log "PASS digest stable and approval file untouched"

log "Replaying proofs through the kernel"
just kernel-check > "$logs/kernel.log" 2>&1 || { tail -25 "$logs/kernel.log"; exit 1; }
log "PASS kernel-check ($(grep -c '^replayed' "$logs/kernel.log") replays)"
