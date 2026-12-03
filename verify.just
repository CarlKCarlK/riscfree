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
    just build-proofs
    just axiom-audit

# Audit the axioms that the built proofs' declarations reach. Run after `build-proofs`.
[private]
axiom-audit:
    #!/usr/bin/env bash
    set -euo pipefail
    dependency_modules=$(python3 "{{verify-scripts}}/check_proof_sources.py" --dependency-modules)
    # Lean module names are whitespace-free. Pass them as separate arguments.
    mapfile -t dependency_modules < <(printf '%s' "$dependency_modules")
    lake env lean --run "{{verify-scripts}}/AxiomAudit.lean" "${dependency_modules[@]}"

# Optional: replay every proof module through Lean's kernel with leanchecker's replay. Not part of `prove`.
# Each replay reports 6–7 GB resident, but that is mostly the memory-mapped Sail `.olean` files, which
# all jobs share. With 16 jobs, physical memory in use peaked 17 GiB above idle, with no swapping.
# For riscfree on a 32-thread machine, 16 jobs was the fastest of 12, 16, 24, and 32.
# `auto` runs as many as memory allows (about 1.2 GiB each beyond a 4 GiB
# reserve), at most one per processor and at most 16; a number overrides it.
[doc("Replay every proof module through Lean's kernel")]
kernel-check jobs="auto":
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs
    jobs="{{ jobs }}"
    if [[ "$jobs" == auto ]]; then
        available=$(awk '/^MemAvailable:/ { print int($2 / 1048576) }' /proc/meminfo)
        # In a container, /proc/meminfo shows the host; a memory limit is in the cgroup.
        limit=$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)
        if [[ "$limit" =~ ^[0-9]+$ ]] && (( limit / 1073741824 < available )); then
            available=$(( limit / 1073741824 ))
        fi
        jobs=$(( (available - 4) * 10 / 12 ))
        (( jobs > $(nproc) )) && jobs=$(nproc)
        (( jobs > 16 )) && jobs=16
        (( jobs < 1 )) && jobs=1
    fi
    echo "kernel-check: $jobs parallel replays" >&2
    results=$(mktemp -d)
    status=0
    dependency_modules=$(python3 "{{verify-scripts}}/check_proof_sources.py" --dependency-modules)
    { printf '%s\n' {{ slowest-replays }}; \
        { find proof -name '*.lean' | sed -e 's|^proof/||' -e 's|\.lean$||' -e 's|/|.|g'; \
        printf '%s\n' "$dependency_modules"; } | sort | \
        grep -vxF -e '' {{ prepend("-e ", slowest-replays) }}; } | \
        xargs -P "$jobs" -I {} sh -c '/usr/bin/time -o "$2/$1.time" -f "replayed $1 in %e s, peak %M KB" lake env lean --run "{{verify-scripts}}/KernelCheck.lean" "$1" > /dev/null' sh {} "$results" ||
        status=$?
    # Each replay writes its own result: parallel replays writing one stream
    # interleave and can lose lines, which made the count unreliable.
    cat "$results"/*.time
    echo "kernel-check: $(find "$results" -name '*.time' | wc -l) modules replayed" >&2
    rm -r "$results"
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

# Fetch Mathlib's official artifacts when needed, then build the project proofs.
[private]
build-proofs: seed-proof-cache
    #!/usr/bin/env bash
    set -euo pipefail
    mathlib_ready() { lake -q build --rehash --no-build +Mathlib > /dev/null 2>&1; }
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
                lake -q build --rehash --no-build +Mathlib
                exit 1
            fi
        done
        printf '%s\n' "$pins" > "$marker"
    fi
    lake build --rehash
