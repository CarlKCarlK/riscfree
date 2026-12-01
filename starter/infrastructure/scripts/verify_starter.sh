#!/usr/bin/env bash
# Run from the starter root. Keep diagnostics for each stage, even on success.
set -euo pipefail

scope=$1
mode=$2
logs=
logs_root=$3/logs

finish() {
    if (( $? == 0 )); then
        printf '%s: PASS — all checks passed. Logs: %s\n' "$scope" "$logs"
    else
        printf '%s: FAIL — verification failed. Logs: %s\n' "$scope" "${logs:-not created}" >&2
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
    local log=$1 label=$2 status=$3 detail=
    if [[ "$log" == routine-checks ]]; then
        detail=$(awk '/: rejected as expected$/ { count++ }
            END { if (count) printf " (%d expected rejections)", count }' "$logs/$log.log")
    fi
    if (( status == 0 )); then
        printf 'PASS %s%s\n' "$label" "$detail"
        if [[ "$log" == routine-checks ]]; then
            sed -n -e 's/^\(.*: proven stack requirement .*\)$/     \1/p' \
                -e 's/^\(.*: stack requirement not registered .*\)$/     \1/p' "$logs/$log.log"
        fi
        if [[ "$mode" == verbose ]]; then cat "$logs/$log.log"; fi
    else
        printf 'FAIL %s%s (exit %s). Log: %s/%s.log\n' "$label" "$detail" "$status" "$logs" "$log" >&2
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
    fi
}

run_stage() {
    local log=$1 label=$2 status=0
    shift 2
    "$@" > "$logs/$log.log" 2>&1 || status=$?
    report_stage "$log" "$label" "$status"
    return "$status"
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
    local -a arguments
    mapfile -t arguments < "$logs/axiom-path-arguments" &&
        lake env lean --run infrastructure/scripts/AxiomPaths.lean "${arguments[@]}"
}

run_stage dependencies "Lean dependencies" just fetch-proof-deps
run_stage proof-sources "Proof source audit" python3 infrastructure/scripts/check_proof_sources.py

# Cargo builds while Lean builds. Wait for both so their logs are complete.
python3 infrastructure/scripts/build_harness.py infrastructure/emulator \
    > "$logs/harness-paths" 2> "$logs/harness.log" &
harness_job=$!
build_status=0
run_stage lean-build "Lean proof build" just build-proofs || build_status=$?
harness_status=0
wait "$harness_job" || harness_status=$?
report_stage harness "RV32IM harness build" "$harness_status"
if (( build_status != 0 )); then exit "$build_status"; fi

# The declaration audit is independent of the linked-code checks.
just axiom-audit > "$logs/axiom-audit.log" 2>&1 &
audit_job=$!
routine_status=$harness_status
if (( harness_status == 0 )); then
    run_stage routine-checks "Statement approval, linked bytes, and self-tests" check_routines ||
        routine_status=$?
    if (( routine_status == 0 )); then
        run_stage axiom-paths "Executed-instruction axiom audit" check_axiom_paths ||
            routine_status=$?
    fi
fi
audit_status=0
wait "$audit_job" || audit_status=$?
report_stage axiom-audit "Declaration axiom audit" "$audit_status"
if (( routine_status != 0 || audit_status != 0 )); then exit 1; fi

if [[ "$scope" == verify ]]; then
    run_stage qemu "QEMU tests" just emulate
fi
