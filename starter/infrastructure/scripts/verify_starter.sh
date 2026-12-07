#!/usr/bin/env bash
# Run from the starter root. Keep diagnostics for each stage, even on success.
set -euo pipefail

scope=$1
mode=$2
logs=
logs_root=$3/logs
failure_reason="verification checks failed"

now_ms() {
    python3 -c 'from time import monotonic_ns; print(monotonic_ns() // 1_000_000)'
}

started=$(now_ms)

report_time() {
    local result=$1 label=$2 elapsed=$3 detail=${4:-}
    printf '%-4s %-34s %5d.%03d s%s\n' "$result" "$label" \
        "$((elapsed / 1000))" "$((elapsed % 1000))" "$detail"
}

finish() {
    local status=$? ended
    ended=$(now_ms)
    if (( status == 0 )); then
        report_time "" "Total elapsed" "$((ended - started))"
        printf '%s: PASS — all checks passed. Logs: %s\n' "$scope" "$logs"
    else
        report_time "" "Total elapsed" "$((ended - started))" >&2
        printf '%s: FAIL — %s. Logs: %s\n' "$scope" "$failure_reason" "${logs:-not created}" >&2
    fi
}
trap finish EXIT

case "$mode" in
    quiet | verbose) ;;
    *) printf 'Use just %s or just %s verbose.\n' "$scope" "$scope" >&2; exit 2 ;;
esac

mkdir -p "$logs_root"
logs=$(mktemp -d "$logs_root/$scope.XXXXXXXX")

report_stage() {
    local log=$1 label=$2 status=$3 elapsed
    read -r elapsed < "$logs/$log.elapsed"
    if (( status == 0 )); then
        report_time PASS "$label" "$elapsed"
        if [[ "$mode" == verbose ]]; then cat "$logs/$log.log"; fi
    else
        report_time FAIL "$label" "$elapsed" " (exit $status). Log: $logs/$log.log" >&2
        show_failure "$log"
    fi
}

show_failure() {
    local log=$1
    if [[ "$mode" == verbose ]]; then
        cat "$logs/$log.log" >&2
    elif [[ "$log" == routine-checks ]]; then
        sed -e '/: rejected as expected$/d' \
            -e '/^self-test: .* is accepted$/d' \
            -e '/^self-test: .* resolves to its target$/d' "$logs/$log.log" | tail -n 18 >&2
    else
        tail -n 18 "$logs/$log.log" >&2
    fi
    if [[ "$log" == routine-checks ]] &&
        grep -qF "approved statement or digest differs" "$logs/$log.log"; then
        printf '%s\n' 'Review the change with `just statement NAME` before recording approval.' >&2
    fi
}

timed() {
    local timing=$1 status=0 start end
    shift
    start=$(now_ms) || return
    "$@" || status=$?
    end=$(now_ms) || return
    printf '%s\n' "$((end - start))" > "$timing" || return
    return "$status"
}

run_stage() {
    local log=$1 label=$2 status=0
    shift 2
    timed "$logs/$log.elapsed" "$@" > "$logs/$log.log" 2>&1 || status=$?
    report_stage "$log" "$label" "$status"
    return "$status"
}

report_routine_stage() {
    local stage=$1 label=$2 status elapsed detail=
    [[ -f "$logs/$stage.timing" ]] || return 0
    read -r status elapsed < "$logs/$stage.timing"
    if [[ "$stage" == self-tests ]]; then
        detail=$(awk '/: rejected as expected$/ { count++ }
            END { if (count) printf " (%d expected rejections)", count }' "$logs/routine-checks.log")
    fi
    if [[ "$status" == PASS ]]; then
        report_time PASS "$label" "$elapsed" "$detail"
        if [[ "$stage" == statements ]]; then
            sed -n -e 's/^\(.*: proven stack requirement .*\)$/     \1/p' \
                -e 's/^\(.*: stack requirement not registered .*\)$/     \1/p' "$logs/routine-checks.log"
        fi
    else
        routine_failure_reported=1
        report_time FAIL "$label" "$elapsed" "$detail (exit $routine_status). Log: $logs/routine-checks.log" >&2
    fi
}

check_routines() {
    local -a paths
    # This function runs in a tested command. Chain the pipeline explicitly.
    mapfile -t paths < "$logs/harness-paths" &&
        { printf 'import Routines\n' &&
          cat infrastructure/scripts/StatementDigest.lean infrastructure/scripts/RoutineChecks.lean &&
          printf '#eval RoutineChecks.run "%s" "%s" "%s"\n' "${paths[1]}" "${paths[0]}" "$logs"
        } | lake env lean -DwarningAsError=true --stdin
}

check_axiom_paths() {
    local -a arguments flags=()
    if [[ "$mode" == quiet ]]; then
        flags+=(--restricted-only)
    fi
    mapfile -t arguments < "$logs/axiom-path-arguments" &&
        just axiom-paths-for "${flags[@]}" "${arguments[@]}"
}

# Stream the one-time copy even in quiet mode and keep its diagnostics.
just seed-proof-cache 2>&1 | tee "$logs/cache-seed.log" >&2
run_stage dependencies "Lean dependencies" just fetch-proof-deps
run_stage proof-sources "Proof source audit" python3 infrastructure/scripts/check_proof_sources.py

snapshot_harness() {
    local -a built
    python3 infrastructure/scripts/build_harness.py infrastructure/emulator > "$logs/built-harness" &&
        mapfile -t built < "$logs/built-harness" &&
        cp "${built[0]}" "$logs/checked-executable" &&
        cp "${built[1]}" "$logs/checked-routines.o" &&
        sha256sum "$logs/checked-executable" > "$logs/checked-executable.sha256" &&
        printf '%s\n' "$logs/checked-executable" "$logs/checked-routines.o"
}

# Cargo builds while Lean builds. Wait for both so their logs are complete.
timed "$logs/harness.elapsed" snapshot_harness > "$logs/harness-paths" 2> "$logs/harness.log" &
harness_job=$!
build_status=0
run_stage lean-build "Lean proof build" just build-proofs || build_status=$?
harness_status=0
wait "$harness_job" || harness_status=$?
report_stage harness "RV32IM harness build" "$harness_status"
if (( build_status != 0 )); then exit "$build_status"; fi

# The declaration audit is independent of the linked-code checks. The build
# stage above built its modules, so do not start a second, concurrent build.
timed "$logs/axiom-audit.elapsed" just --no-deps axiom-audit > "$logs/axiom-audit.log" 2>&1 &
audit_job=$!
routine_status=$harness_status
if (( harness_status == 0 )); then
    timed "$logs/routine-checks.elapsed" check_routines > "$logs/routine-checks.log" 2>&1 ||
        routine_status=$?
    routine_failure_reported=0
    report_routine_stage statements "Statement approval"
    report_routine_stage linked-bytes "Linked-byte verification"
    report_routine_stage self-tests "Checker self-tests"
    if (( routine_status == 0 )); then
        if [[ "$mode" == verbose ]]; then cat "$logs/routine-checks.log"; fi
    elif (( routine_failure_reported )); then
        show_failure routine-checks
    else
        # Lean can fail during import or elaboration before a check starts.
        report_stage routine-checks "Routine checker" "$routine_status"
    fi
fi
# Wait for the declaration audit before `check_axiom_paths` invokes
# `lake build --rehash`, so no Lake build runs while `audit_job` reads `.olean`s.
audit_status=0
wait "$audit_job" || audit_status=$?
report_stage axiom-audit "Declaration axiom audit" "$audit_status"
if (( routine_status == 0 )); then
    run_stage axiom-paths "Executed-instruction axiom audit" check_axiom_paths ||
        routine_status=$?
fi
if (( routine_status != 0 || audit_status != 0 )); then exit 1; fi

mapfile -t counterexamples < "$logs/counterexamples"
for symbol in "${counterexamples[@]}"; do
    printf '%s: proven incorrect for the approved specification and linked executable.\n' "$symbol"
done
if [[ "$scope" == check-counterexamples ]]; then
    if (( ${#counterexamples[@]} == 0 )); then
        failure_reason="no counterexample certificate is registered"
        exit 1
    fi
elif (( ${#counterexamples[@]} != 0 )); then
    failure_reason="one or more routines are proven incorrect"
    exit 1
fi

if [[ "$scope" == verify ]]; then
    mapfile -t checked_harness < "$logs/harness-paths"
    run_stage qemu "QEMU tests" python3 infrastructure/scripts/run_harness.py "${checked_harness[0]}"
    if [[ -f infrastructure/scripts/run_panic_cases.py ]]; then
        run_stage qemu-panics "QEMU expected-trap tests" python3 -B infrastructure/scripts/run_panic_cases.py
    fi
fi
