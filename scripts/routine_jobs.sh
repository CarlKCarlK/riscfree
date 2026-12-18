# Run the statement checks and the linked-code checks as separate processes.
# Sourced by `verify_starter.sh`, from the project root.
#
# `RoutineChecks.lean` explains why these are processes. A failure anywhere
# fails the whole: every process must succeed, and the routines that the
# linked-code processes report must be exactly the registered ones.

# lean_checks EVAL [EXTRA.lean...]: run the checker with one command at its end.
lean_checks() {
    local evaluation=$1
    shift
    { printf 'import Routines\n' &&
      cat infrastructure/scripts/StatementDigest.lean infrastructure/scripts/RoutineChecks.lean "$@" &&
      printf '#eval %s\n' "$evaluation"
    } | lake env lean -DwarningAsError=true --stdin
}

# start_linked_jobs LOGS OBJECT EXECUTABLE COUNT
start_linked_jobs() {
    local logs=$1 object=$2 executable=$3 count=$4 index directory
    linked_pids=()
    for (( index = 0; index < count; index++ )); do
        directory="$logs/linked-$index"
        mkdir "$directory"
        lean_checks "RoutineChecks.runLinked \"$object\" \"$executable\" \"$directory\" $index $count" \
            > "$directory/checks.log" 2>&1 &
        linked_pids+=("$!")
        started 1 "$!"
    done
}

# finish_linked_jobs LOGS: wait for every process. Print their logs in order,
# and list those of failed processes in LOGS/failed-checks.
finish_linked_jobs() {
    local logs=$1 index status=0
    for index in "${!linked_pids[@]}"; do
        wait "${linked_pids[index]}" || {
            status=$?
            printf '%s\n' "$logs/linked-$index/checks.log" >> "$logs/failed-checks"
        }
        cat "$logs/linked-$index/checks.log"
    done
    return "$status"
}

# combine_timings LOGS STAGE: the worst result and the longest time of a stage.
combine_timings() {
    local logs=$1 stage=$2
    cat "$logs"/linked-*/"$stage.timing" 2>/dev/null |
        awk '{ if ($1 != "PASS") failed = 1; if ($2 > longest) longest = $2 }
            END { if (NR) print (failed ? "FAIL" : "PASS"), longest }' > "$logs/$stage.combined"
    if [[ -s "$logs/$stage.combined" ]]; then mv "$logs/$stage.combined" "$logs/$stage.timing"; fi
}

# require_coverage LOGS: the checked routines are exactly the registered ones.
require_coverage() {
    local logs=$1 registered checked
    registered=$(sort "$logs/registered-routines") &&
        checked=$(cat "$logs"/linked-*/checked-routines | sort) || return 1
    if [[ -z "$registered" || "$registered" != "$checked" ]]; then
        printf 'The linked-code processes did not check exactly the registered routines.\n' >&2
        diff <(printf '%s\n' "$registered") <(printf '%s\n' "$checked") >&2
        return 1
    fi
}

# finish_routine_checks LOGS STATEMENT-PID: wait for the statement process and
# the linked-code processes, then require that they covered every routine. Join
# every log, the coverage check's too, in `routine-checks.log`, and list the
# logs of failed checks in `failed-checks`. Return nonzero if anything failed.
finish_routine_checks() {
    local logs=$1 statement=$2 status=0
    finish_linked_jobs "$logs" > "$logs/linked-checks.log" || status=$?
    wait "$statement" || {
        status=$?
        printf '%s\n' "$logs/statement-checks.log" >> "$logs/failed-checks"
    }
    combine_timings "$logs" linked-bytes
    combine_timings "$logs" self-tests
    if (( status == 0 )); then
        require_coverage "$logs" 2> "$logs/coverage.log" || {
            status=$?
            printf '%s\n' "$logs/coverage.log" >> "$logs/failed-checks"
        }
    fi
    cat "$logs/statement-checks.log" "$logs/linked-checks.log" > "$logs/routine-checks.log"
    if [[ -s "$logs/coverage.log" ]]; then cat "$logs/coverage.log" >> "$logs/routine-checks.log"; fi
    return "$status"
}

# Background processes that count toward the limit, each with how many Lean
# processes it runs at once.
declare -A limited_weights=()

# started WEIGHT PID: count a process just started in the background.
started() { limited_weights[$2]=$1; }

# wait_for_room LIMIT WEIGHT: wait until WEIGHT more Lean processes fit within
# LIMIT beside the counted ones still running. One that needs more than LIMIT
# waits until none runs. A finished process keeps its status for `wait`.
wait_for_room() {
    local limit=$1 weight=$2 pid used running
    while :; do
        running=" $(jobs -rp | tr '\n' ' ') "
        used=0
        for pid in "${!limited_weights[@]}"; do
            if [[ "$running" == *" $pid "* ]]; then
                used=$(( used + limited_weights[$pid] ))
            else
                unset "limited_weights[$pid]"
            fi
        done
        if (( used == 0 || used + weight <= limit )); then return 0; fi
        sleep 0.2
    done
}

# descendants PID [EXCLUDED]: every process below PID, at any depth, except
# EXCLUDED and the processes below it.
descendants() {
    ps -e -o pid= -o ppid= | awk -v root="$1" -v excluded="${2:-0}" '
        { parent[$1] = $2 }
        END {
            for (process in parent) {
                above = process
                do above = parent[above]
                while (above != root && above != excluded && above in parent && above > 1)
                if (above == root && process != excluded) print process
            }
        }'
}

# stop_descendants: end every process this shell started, and every process they
# started: TERM, and KILL whatever is left after two seconds. Each Lean worker
# holds gigabytes, and one left behind would also keep checking after the run
# has ended. The list leaves out the subshell that makes it.
stop_descendants() {
    local -a processes
    local attempt
    mapfile -t processes < <(descendants $$ "$BASHPID")
    (( ${#processes[@]} )) || return 0
    kill -TERM "${processes[@]}" 2> /dev/null || true
    for (( attempt = 0; attempt < 20; attempt++ )); do
        mapfile -t processes < <(descendants $$ "$BASHPID")
        (( ${#processes[@]} )) || return 0
        sleep 0.1
    done
    kill -KILL "${processes[@]}" 2> /dev/null || true
}
