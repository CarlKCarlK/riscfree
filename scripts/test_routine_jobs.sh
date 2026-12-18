#!/usr/bin/env bash
# Regression tests for how the checks run as several processes:
# `infrastructure/scripts/routine_jobs.sh`, `job_limit.py` and `lake_rehash.sh`.
# No lost, failed, repeated or missing linked-code process may pass, every
# failure must be reported, no more processes may run than the limit, and the
# job limit must count what control groups allow. Stand-ins for Lean, Lake and
# the machine make each case quick. Needs nothing built, and writes nothing here.
set -euo pipefail
source infrastructure/scripts/routine_jobs.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { echo "FAIL: $*"; exit 1; }

## Linked-code processes

# Stands in for one process: `runLinked` writes the routines of its share.
lean_checks() {
    local words directory index
    read -ra words <<< "${1//\"/}"
    directory=${words[3]} index=${words[4]}
    echo "process $index"
    case "$mode-$index" in
        crash-2) return 3 ;;
        silent-2) return 0 ;;
        missing-2) : > "$directory/checked-routines"; return 0 ;;
        repeated-2) echo routine_1 > "$directory/checked-routines"; return 0 ;;
        extra-2) printf 'routine_2\nroutine_9\n' > "$directory/checked-routines"; return 0 ;;
    esac
    [[ "$index" == 3 ]] || echo "routine_$index" > "$directory/checked-routines"
    [[ "$index" != 3 ]] || : > "$directory/checked-routines" # More processes than routines.
}

# The statement process: writes the registered routines, or fails.
statements() {
    printf '%s' "$2" > "$1/registered-routines"
    echo 'statement checks'
    [[ "$mode" != statement-crash ]] || return 4
}

attempt() { # mode, registered routines
    mode=$1
    logs=$(mktemp -d "$work/XXXX")
    statements "$logs" "$2" > "$logs/statement-checks.log" 2>&1 &
    local statement=$!
    start_linked_jobs "$logs" object executable 4
    finish_routine_checks "$logs" "$statement"
}

all=$'routine_0\nroutine_1\nroutine_2\n'
attempt good "$all" || fail 'complete checks: rejected'
[[ "$(cat "$logs/linked-checks.log")" == $'process 0\nprocess 1\nprocess 2\nprocess 3' ]] || fail 'linked logs out of order'
grep -qx 'statement checks' "$logs/routine-checks.log" || fail 'statement log not joined'
echo 'complete checks: accepted as expected'
for case in crash silent missing repeated extra statement-crash; do
    if attempt "$case" "$all"; then fail "$case process: accepted"; fi
    echo "$case process: rejected as expected"
done
attempt crash "$all" || true
grep -qF linked-2 "$logs/failed-checks" || fail 'crashed process not listed'
attempt statement-crash "$all" || true
grep -qF statement-checks.log "$logs/failed-checks" || fail 'crashed statement process not listed'
if attempt good ''; then fail 'empty registry: accepted'; fi
if attempt good "${all}routine_4"$'\n'; then fail 'unchecked routine: accepted'; fi
echo 'empty registry, and unchecked routine: rejected as expected'
# `just prove` prints `routine-checks.log` in full: it must say what was not covered.
grep -qF 'did not check exactly the registered routines' "$logs/routine-checks.log" ||
    fail 'coverage failure missing from routine-checks.log'
grep -qF coverage.log "$logs/failed-checks" || fail 'coverage failure not listed'
echo 'coverage failure: in the joined log as expected'

## The limit on processes at once

# Each stand-in records its weight while it runs; a sampler sums them.
mkdir "$work/running"
pretend() { # id, weight
    echo "$2" > "$work/running/$1"
    sleep 0.6
    rm "$work/running/$1"
}
sample() {
    local most=0 now
    while [[ ! -e "$work/stop" ]]; do
        now=$(cat "$work/running"/* 2> /dev/null | awk '{ s += $1 } END { print s + 0 }')
        (( now > most )) && most=$now
        echo "$most" > "$work/most"
        sleep 0.05
    done
}
limited() { # limit, then weights
    local limit=$1 weight id=0 pid
    shift
    rm -f "$work/stop" "$work/most"
    sample &
    local sampler=$!
    for weight in "$@"; do
        wait_for_room "$limit" "$weight"
        id=$((id + 1))
        pretend "$id" "$weight" &
        started "$weight" "$!"
    done
    wait_for_room 1 999 # all done
    touch "$work/stop"
    wait "$sampler"
    cat "$work/most"
}
for limit in 1 2 3; do
    most=$(limited "$limit" 1 2 1 1 1)
    expected=$(( limit < 2 ? 2 : limit )) # a weight of 2 runs alone at a limit of 1
    (( most <= expected )) || fail "limit $limit: $most processes at once"
    echo "limit $limit: at most $most processes at once, as expected"
done
(( $(limited 4 1 1 1 1) == 4 )) || fail 'limit 4: did not run four at once'
# A process that finished while another was awaited keeps its status for `wait`.
( exit 7 ) &
quick=$!
started 1 "$quick"
sleep 0.3
wait_for_room 1 1
status=0
wait "$quick" || status=$?
(( status == 7 )) || fail "status of a finished process lost: $status"
echo 'finished process: status kept as expected'

## The job limit

limit=$(python3 -B infrastructure/scripts/job_limit.py auto 4)
(( limit >= 1 && limit <= 4 )) || fail "auto: $limit"
[[ "$(python3 -B infrastructure/scripts/job_limit.py 7 4)" == 7 ]] || fail 'a number was not used as it is'
for bad in 0 -1 x ''; do
    if python3 -B infrastructure/scripts/job_limit.py "$bad" 4 2> /dev/null; then fail "$bad jobs: accepted"; fi
done
GIB=1073741824
machine() { # MemAvailable GiB, then lines of /proc/self/cgroup
    root=$(mktemp -d "$work/machine.XXXX")
    mkdir -p "$root/proc/self" "$root/sys/fs/cgroup"
    echo "MemAvailable: $(( $1 * 1048576 )) kB" > "$root/proc/meminfo"
    printf '%s\n' "${@:2}" > "$root/proc/self/cgroup"
}
group() { # directory under the root, then FILE=CONTENT...
    local directory="$root/$1" pair
    mkdir -p "$directory"
    for pair in "${@:2}"; do printf '%s\n' "${pair#*=}" > "$directory/${pair%%=*}"; done
}
expect() { # jobs expected, cap, description
    local got
    # The fixture models a 32-processor machine independently of the host runner.
    got=$(RISCFREE_JOB_LIMIT_ROOT="$root" python3 -B -c '
import sys
from unittest.mock import patch
sys.path.insert(0, "infrastructure/scripts")
import job_limit
sys.argv = ["job_limit.py", "auto", sys.argv[1]]
with patch.object(job_limit.os, "cpu_count", return_value=32):
    job_limit.main()
' "$2")
    [[ "$got" == "$1" ]] || fail "job limit, $3: $got jobs, expected $1"
    echo "job limit, $3: $got jobs as expected"
}
machine 40 '0::/'
expect 30 64 'no control group limit'
expect 8 8 'cap'
group sys/fs/cgroup "memory.max=$(( 16 * GIB ))" "memory.current=$(( 8 * GIB ))" \
    "memory.stat=inactive_file $(( 1 * GIB ))"
expect 4 64 'cgroup v2 limit, less what it uses'   # 16 - (8 - 1) = 9 GiB free
group sys/fs/cgroup 'memory.max=max' 'cpu.max=300000 100000'
expect 3 64 'cgroup v2 processor quota'
machine 40 '0::/user/session'
group sys/fs/cgroup/user "memory.max=$(( 12 * GIB ))" 'memory.current=0'
group sys/fs/cgroup/user/session 'memory.max=max' "memory.current=$(( 2 * GIB ))"
expect 6 64 'limit of a parent group'              # 12 GiB free in the parent
machine 40 '5:cpu,cpuacct:/docker/x' '4:memory:/docker/x'
group sys/fs/cgroup/memory/docker/x "memory.limit_in_bytes=$(( 20 * GIB ))" \
    "memory.usage_in_bytes=$(( 10 * GIB ))" "memory.stat=total_inactive_file $(( 2 * GIB ))"
group sys/fs/cgroup/cpu/docker/x 'cpu.cfs_quota_us=-1' 'cpu.cfs_period_us=100000'
expect 6 64 'cgroup v1 limit, less what it uses'   # 20 - (10 - 2) = 12 GiB free
machine 40 '4:memory:/'
group sys/fs/cgroup/memory 'memory.limit_in_bytes=9223372036854771712' 'memory.usage_in_bytes=0'
expect 30 64 'cgroup v1 without a limit'
machine 3 '0::/'
expect 1 64 'too little memory still runs one'

## Rehashing takes turns

mkdir "$work/bin"
cat > "$work/bin/lake" <<'LAKE'
#!/usr/bin/env bash
echo "start $$ $*" >> "$LAKE_LOG"
sleep 0.5
echo "end $$" >> "$LAKE_LOG"
LAKE
chmod +x "$work/bin/lake"
mkdir -p "$work/project/.lake"
(
    cd "$work/project"
    export PATH="$work/bin:$PATH" LAKE_LOG="$work/lake.log"
    rehash=$OLDPWD/infrastructure/scripts/lake_rehash.sh
    bash "$rehash" --no-build A & bash "$rehash" -q --no-build B & wait
)
awk '$1 == "start" { if (open) bad = 1; open = 1 } $1 == "end" { open = 0 } END { exit bad }' "$work/lake.log" ||
    { cat "$work/lake.log"; fail 'two rehashes ran at once'; }
grep -qx "start [0-9]* build --rehash --no-build A" "$work/lake.log" || fail 'rehash arguments changed'
grep -qx "start [0-9]* -q build --rehash --no-build B" "$work/lake.log" || fail 'quiet rehash arguments changed'
echo 'rehashes: took turns as expected'
review_build() { # Python statements to run first
    python3 -B -c 'import sys; sys.path.insert(0, "infrastructure/scripts")
import review_statement
'"${1:-}"'
print(" ".join(review_statement.build_command("Routines")))'
}
[[ "$(review_build)" == 'bash infrastructure/scripts/lake_rehash.sh Routines' ]] || fail 'review build does not rehash'
# The variable that once marked a worker has no effect: nothing in the environment skips a rehash.
[[ "$(RISCFREE_REVIEW_NO_BUILD=1 review_build)" == 'bash infrastructure/scripts/lake_rehash.sh Routines' ]] ||
    fail 'the environment skipped a rehash'
[[ "$(review_build 'review_statement.TRUST_FRESH_HASHES = True')" == 'lake build --no-build Routines' ]] ||
    fail 'a review worker rewrites hashes or builds'
grep -qF '"review-after-rehash", name' infrastructure/scripts/review_statement.py || fail 'review-all workers are not marked'
echo 'review workers: check without rewriting hashes, as expected'
echo 'routine job tests: all passed'
