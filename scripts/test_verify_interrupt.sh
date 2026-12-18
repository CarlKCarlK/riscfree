#!/usr/bin/env bash
# Regression test: an interrupted `just prove` fails, prints no PASS, and leaves
# no worker running. For SIGTERM and for SIGINT, it starts the real checks in a
# session of their own, waits until several Lean workers run, sends the signal
# to the driver alone, as a timeout or a cancelled CI job may, and then requires
# a nonzero status, no PASS line, and no process left in the session. Needs
# built proofs. Writes logs only under a temporary directory.
set -euo pipefail
work=$(mktemp -d)
cleanup() {
    [[ -z "${session:-}" ]] || pkill -KILL -s "$session" 2> /dev/null || true
    rm -rf "$work"
}
trap cleanup EXIT
fail() { echo "FAIL: $*"; tail -n 20 "$work/out" 2> /dev/null; exit 1; }

interrupt() { # signal name, expected status
    local signal=$1 expected=$2 status=0 waited
    # Start in a new session. A background job ignores SIGINT, so restore it first.
    python3 -c 'import os, signal, sys
signal.signal(signal.SIGINT, signal.SIG_DFL)
os.setsid()
os.execvp(sys.argv[1], sys.argv[1:])' bash infrastructure/scripts/verify_starter.sh prove quiet "$work" \
        > "$work/out" 2>&1 &
    session=$!
    for (( waited = 0; waited < 600; waited++ )); do
        (( $(ps -e -o sid=,stat=,comm= | awk -v session="$session" \
            '$1 == session && $2 !~ /^Z/ && $3 == "lean"' | wc -l) >= 2 )) && break
        kill -0 "$session" 2> /dev/null || fail "$signal: the checks ended before any were interrupted"
        sleep 0.5
    done
    (( waited < 600 )) || fail "$signal: no Lean workers started"
    kill -"$signal" "$session"
    wait "$session" || status=$?
    (( status == expected )) || fail "$signal: exit status $status, expected $expected"
    if grep -q 'PASS —' "$work/out"; then fail "$signal: printed PASS"; fi
    grep -qF "interrupted by SIG$signal" "$work/out" || fail "$signal: no interruption reported"
    # Exited processes whose parent has gone wait for PID 1 to reap them, which in
    # some containers it never does. Only a process still running counts.
    sleep 1
    ps -e -o sid=,stat=,pid=,args= | awk -v session="$session" '$1 == session && $2 !~ /^Z/' > "$work/left"
    if [[ -s "$work/left" ]]; then cat "$work/left"; fail "$signal: processes left running"; fi
    session=
    echo "$signal during the parallel checks: exit $status, no PASS, no worker left, as expected"
}
interrupt TERM 143
interrupt INT 130
echo 'interrupt tests: all passed'
