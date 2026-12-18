# Verification recipes shared by riscfree and the starter project that
# `just export-starter` writes. The importing justfile defines
# `slowest-replays`, the modules that `kernel-check` starts first. Recipes run
# in the importing justfile's directory, the project root; the scripts they
# use sit next to this file, which is at riscfree's root but under
# `infrastructure/` in the starter.

verify-scripts := source_directory() / "scripts"

# Scan the proof sources, build the proofs, and audit the axioms their declarations reach.
[private]
audit-proofs:
    #!/usr/bin/env bash
    set -euo pipefail
    just fetch-proof-deps
    python3 "{{verify-scripts}}/check_proof_sources.py"
    just axiom-audit

# Build the proofs, then audit the axioms their declarations reach.
[private]
axiom-audit: build-proofs
    #!/usr/bin/env bash
    set -euo pipefail
    dependency_modules=$(python3 "{{verify-scripts}}/check_proof_sources.py" --dependency-modules)
    # Lean module names are whitespace-free. Pass them as separate arguments.
    mapfile -t dependency_modules < <(printf '%s' "$dependency_modules")
    lake env lean --run "{{verify-scripts}}/AxiomAudit.lean" "${dependency_modules[@]}"

# Optional: replay every proof module through Lean's kernel with leanchecker's replay. Not part of `prove`.
# `auto` runs as many replays as memory allows, at most 8; a number overrides it.
# Each process replays a few modules in turn, each into a fresh environment of
# its own imports. Importing takes longer than replaying for most modules, and is
# quicker in a process that has imported before.
[doc("Replay every proof module through Lean's kernel")]
kernel-check jobs="auto" batch="4":
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs
    jobs=$(python3 -B "{{verify-scripts}}/job_limit.py" {{quote(jobs)}} 8)
    if [[ ! {{quote(batch)}} =~ ^[1-9][0-9]*$ ]]; then
        echo "kernel-check: expected a positive batch size, got {{quote(batch)}}" >&2
        exit 2
    fi
    echo "kernel-check: $jobs parallel replays" >&2
    modules=$(just proof-targets |
        sed -e 's/^+//' -e 's|^proof/||' -e 's|\.lean$||' -e 's|/|.|g' | sort -u)
    # Put the slow modules first, but require them to be in the build's list.
    for module in {{ slowest-replays }}; do
        if ! grep -Fxq -- "$module" <<< "$modules"; then
            printf 'kernel-check: %s is outside the proof build\n' "$module" >&2
            exit 1
        fi
    done
    results=$(mktemp -d)
    trap 'rm -r -- "$results"' EXIT
    status=0
    # One line for each process: a slow module alone, or a batch of the others.
    # The slow modules may be all there are: `grep` then selects nothing, which
    # is no error, and `xargs -r` starts no empty batch.
    { printf '%s\n' {{ slowest-replays }}
      { grep -Fxv -f <(printf '%s\n' {{ slowest-replays }}) <<< "$modules" || (( $? == 1 )); } |
          xargs -r -n {{quote(batch)}} echo
    } | lake env xargs -r -P "$jobs" -L 1 sh -c '
        results=$1 script=$2
        shift 2
        printf "%s\n" "$@" > "$results/$1.modules"
        /usr/bin/time -o "$results/$1.time" -f "peak %M KB" \
            lean --run "$script" "$@" > "$results/$1.log" 2>&1
    ' sh "$results" "{{verify-scripts}}/KernelCheck.lean" || status=$?
    # Each process writes its own files: several writing one stream interleave
    # and can lose lines, which made the count unreliable.
    for log in "$results"/*.log; do
        peak=$(tail -n 1 "${log%.log}.time" 2> /dev/null || echo 'peak unknown')
        sed -n "s/^replayed .*/&, $peak/p" "$log"
    done
    # For each process that failed: how it ended, the modules it did not report
    # replayed (output lost when a process is killed), and what it printed other
    # than progress.
    for time in "$results"/*.time; do
        ended=$(grep -m 1 '^Command ' "$time") || continue
        log=${time%.time}.log
        unfinished=$(sed -n 's/^replayed \([^ ]*\) in .*/\1/p' "$log" | grep -Fxv -f - "${time%.time}.modules" |
            tr '\n' ' ') || true
        printf 'kernel-check: a replay failed (%s), with these modules not replayed: %s\n' \
            "$ended" "${unfinished:-none}" >&2
        grep -v '^replay\(ing\|ed\) ' "$log" | tail -n 20 | sed 's/^/    /' >&2 || true
    done
    replayed=$(sed -n 's/^replayed \([^ ]*\) in .*/\1/p' "$results"/*.log | sort)
    echo "kernel-check: $(grep -c . <<< "$replayed") modules replayed" >&2
    if [[ "$status" == 0 && "$replayed" != "$(sort <<< "$modules")" ]]; then
        echo "kernel-check: the replayed modules are not exactly the proof build's" >&2
        status=1
    fi
    exit "$status"

# The starter may have been cloned after the container's entry point ran.
# Native riscfree and the image build stage have no prebuilt image cache here.
[private]
seed-proof-cache:
    #!/usr/bin/env bash
    set -euo pipefail
    prepare="{{verify-scripts}}/../container/riscfree-prepare"
    if [[ -x "$prepare" && -d /opt/riscfree-starter/lake ]]; then
        "$prepare" true
    fi

# Fetch the locked sources before restoring artifacts or scanning proof sources.
[private]
fetch-proof-deps: seed-proof-cache
    #!/usr/bin/env bash
    set -euo pipefail
    if diagnostics=$(lake --no-ansi env true 2>&1); then
        if [[ -n "$diagnostics" ]]; then
            printf '%s\n' "$diagnostics" >&2
        fi
        # The pinned Lake can warn and exit successfully using the old lockfile.
        [[ "$diagnostics" != *"warning: manifest out of date:"* ]]
    else
        printf '%s\n' "$diagnostics" >&2
        exit 1
    fi

# List every module the declaration audit and kernel replay read: each file
# under `proof/`, including those the default targets' roots do not import,
# and the audited mathematical dependency modules.
[private]
proof-targets:
    #!/usr/bin/env bash
    set -euo pipefail
    {
        find proof -name '*.lean'
        python3 "{{verify-scripts}}/check_proof_sources.py" --dependency-modules | sed '/^$/d; s/^/+/'
    } | sort -u

# Derive the build targets from the same module arguments the checker reads.
[private]
[positional-arguments]
axiom-paths-for *arguments:
    #!/usr/bin/env bash
    set -euo pipefail
    targets=()
    arguments=("$@")
    for index in "${!arguments[@]}"; do
        if [[ "${arguments[index]}" == --module ]]; then
            targets+=("+${arguments[index + 1]}")
        fi
    done
    if (( ${#targets[@]} )); then
        # The proofs are built before this runs, and other checks may be reading
        # them. So check every artifact again, and fail rather than rebuild one.
        bash "{{verify-scripts}}/lake_rehash.sh" --no-build "${targets[@]}"
    fi
    lake env lean --run "{{verify-scripts}}/AxiomPaths.lean" "$@"

# Fetch Mathlib's official artifacts when needed, then build the project proofs.
[private]
[positional-arguments]
build-proofs *targets: fetch-proof-deps
    #!/usr/bin/env bash
    set -euo pipefail
    rehash() { bash "{{verify-scripts}}/lake_rehash.sh" "$@"; }
    mathlib_ready() { rehash -q --no-build +Mathlib > /dev/null 2>&1; }
    # The completeness check rehashes all of Mathlib (about 4 s), and so does the
    # `lake build --rehash` below. After one check passes, the marker records the
    # pins it passed for, and the check is skipped while they and Mathlib's root
    # module remain. The marker only decides whether to download the cache: the
    # build below still rehashes every file and checks every trace, so a stale
    # marker can cost a rebuild, never accept a stale result. Delete it (or
    # `.lake`) to force the check.
    marker=.lake/riscfree-mathlib-ready
    pins=$(cat lake-manifest.json lean-toolchain | sha256sum)
    if [[ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean && -f "$marker" &&
        "$(cat "$marker")" == "$pins" ]]; then
        :
    elif mathlib_ready; then
        printf '%s\n' "$pins" > "$marker"
    else
        # Individual downloads can fail transiently, and the cache client can report
        # success with files missing. Each retry fetches only the missing files.
        for attempt in 1 2 3; do
            # The pinned cache client predates the current official endpoint.
            if MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}" lake exe cache get Mathlib && mathlib_ready; then
                break
            fi
            echo "Mathlib cache download or completeness check failed (attempt $attempt)" >&2
            if [[ "$attempt" == 3 ]]; then
                rehash -q --no-build +Mathlib
                exit 1
            fi
        done
        printf '%s\n' "$pins" > "$marker"
    fi
    targets=$(just proof-targets)
    mapfile -t targets <<< "$targets"
    # Use explicit module targets as well as the package's default build.
    # Lake must resolve and validate each artifact the checkers will read.
    rehash @ "${targets[@]}" "$@"
