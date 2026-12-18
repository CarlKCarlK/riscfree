#!/usr/bin/env bash
# Regression tests for how `just kernel-check` runs its replays and collects
# their results: a replay that fails or is killed, a module left out, and a
# module that is not part of the build must each fail the check, and the failure
# must name the module. Slow modules that are all the modules there are must
# not. A stand-in replaces the replay itself, through `just --set
# verify-scripts`, so each case takes seconds. The real replay is
# `just kernel-check`. Needs built proofs, and writes nothing here.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { cat "$work/log"; echo "FAIL: $*"; exit 1; }
cp infrastructure/scripts/{job_limit.py,lake_rehash.sh,check_proof_sources.py} "$work/"
cat > "$work/KernelCheck.lean" <<'LEAN'
/-- Reports each module as replayed, as the real one does, except as `STAND_IN` says. -/
def main (modules : List String) : IO UInt32 := do
  let mode := (← IO.getEnv "STAND_IN").getD ""
  for module in modules do
    IO.println s!"replaying {module}"
    if module == "Routines" then
      if mode == "fail" then
        IO.eprintln "stand-in: the kernel rejected a declaration"
        return 1
      if mode == "kill" then
        let _ ← IO.Process.output { cmd := "sh", args := #["-c", "kill -9 $PPID"] }
      if mode == "skip" then continue
    IO.println s!"replayed {module} in 0 ms"
  if mode == "extra" && modules.contains "Routines" then
    IO.println "replayed Routines.NotBuilt in 0 ms"
  return 0
LEAN
check() { # mode, jobs, batch, then other `just` options
    STAND_IN=$1 just --set verify-scripts "$work" "${@:4}" kernel-check "$2" "$3" > "$work/log" 2>&1
}
# One process per module, and several processes with batches of several.
for setting in "1 1" "8 3"; do
    check pass $setting || fail "complete replay rejected ($setting)"
done
grep -qF 'replayed Routines in 0 ms' "$work/log" || fail 'Routines not replayed'
echo 'complete replay: accepted as expected'
# Every module is a slow one, so no batch holds the others.
modules=$(just proof-targets | sed -e 's/^+//' -e 's|^proof/||' -e 's|\.lean$||' -e 's|/|.|g' | sort -u)
check pass 8 4 --set slowest-replays "$(tr '\n' ' ' <<< "$modules")" || fail 'only slow modules: rejected'
echo 'only slow modules: accepted as expected'
rejects() { # mode, then texts that must appear
    local text
    if check "$1" 4 4; then fail "$1: accepted"; fi
    for text in "${@:2}"; do
        grep -qF -- "$text" "$work/log" || fail "$1: rejected without saying $text"
    done
    echo "$1: rejected as expected"
}
rejects fail 'exit code 123' 'non-zero status 1' 'not replayed: Routines ' 'the kernel rejected a declaration'
rejects kill 'exit code 123' 'signal 9' 'not replayed:' ' Routines '
rejects skip 'not exactly the proof build'
rejects extra 'not exactly the proof build'
if check pass 4 0; then fail 'batch of 0: accepted'; fi
grep -qF 'expected a positive batch size' "$work/log" || fail 'batch of 0: rejected for another reason'
echo 'batch of 0: rejected as expected'
echo 'kernel-check tests: all passed'
