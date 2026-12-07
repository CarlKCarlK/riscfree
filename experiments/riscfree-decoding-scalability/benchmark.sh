#!/usr/bin/env bash
set -euo pipefail

experiment="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
worktree="$(git -C "$experiment" rev-parse --show-toplevel)"
cache="$HOME/.cache/riscfree-decoding-scalability"
logs="$HOME/deldir/riscfree-decoding-scalability"
replay="$worktree/scripts/KernelCheck.lean"
mkdir -p "$cache" "$logs"
# All phases share fixed artifact and timing paths.
exec {phase_lock}>"$cache/benchmark.lock"
if ! flock -n "$phase_lock"; then
    echo "Another decoding benchmark is using $cache" >&2
    exit 1
fi
cd "$worktree"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH
LEAN_PATH="$cache:$(lake env printenv LEAN_PATH)"

# Lean imports are large. Limit concurrent readers even on an eight-CPU slice.
workers=4
priority=(nice -n 19 ionice -c3 taskset -c 16-23)
report='wall=%e user=%U sys=%S peak_KiB=%M exit=%x'

measure() {
    local label="$1"
    shift
    "${priority[@]}" /usr/bin/time -o "$logs/$label.time" -f "$report" \
        "$@" > "$logs/$label.log" 2>&1
}

build() {
    local module="$1"
    # Remove the old artifact first, so a failed build cannot leave a stale
    # one for a later replay or audit to check in place of the current source.
    rm -f -- "$module.olean"
    measure "$phase.build.$module" lean --tstack=400000 -o "$module.olean" "$module.lean"
}

replay_module() {
    local module="$1"
    measure "$phase.replay.$module" lean --tstack=400000 --run "$replay" "$module"
}

run_chunks() {
    local action="$1"
    local first_chunk second_chunk
    for (( first_chunk = 0; first_chunk < 8; first_chunk += workers )); do
        local children=()
        for (( second_chunk = first_chunk; second_chunk < first_chunk + workers; second_chunk++ )); do
            "$action" "Chunk$second_chunk" &
            children+=("$!")
        done
        local status=0 child
        for child in "${children[@]}"; do
            wait "$child" || status=$?
        done
        (( status == 0 )) || return "$status"
    done
}

phase="${1:-}"
cd "$cache"
export TIMEFORMAT='wall=%3R user=%3U sys=%3S'
case "$phase" in
    baseline)
        python3 "$experiment/generate.py" "$cache"
        for module in Baseline10 Baseline; do
            build "$module"
            replay_module "$module"
        done
        ;;
    chunks)
        python3 "$experiment/generate.py" "$cache"
        { time { run_chunks build; build Chunked; }; } 2> "$logs/chunks.build.total.time"
        { time { run_chunks replay_module; replay_module Chunked; }; } 2> "$logs/chunks.replay.total.time"
        ;;
    compose)
        python3 "$experiment/generate.py" "$cache"
        build Chunked
        { time { run_chunks replay_module; replay_module Chunked; }; } 2> "$logs/chunks.replay.total.time"
        ;;
    edit)
        python3 "$experiment/generate.py" "$cache" --edit-first
        # Reuse unchanged chunk artifacts left by the chunks phase.
        { time { build Chunk0; build Chunked; }; } 2> "$logs/edit.build.total.time"
        { time { replay_module Chunk0; replay_module Chunked; }; } 2> "$logs/edit.replay.total.time"
        ;;
    aliases)
        # A top-level scratch name keeps Lean's Riscfree module prefix in the worktree.
        cp "$worktree/proof/Riscfree/RV32/Supported.lean" BenchSupported.lean
        cp "$experiment/Aliases.lean" Aliases.lean
        build BenchSupported
        replay_module BenchSupported
        build Aliases
        replay_module Aliases
        ;;
    families)
        cp "$experiment/Families.lean" Families.lean
        python3 "$experiment/generate.py" "$cache" --families
        for module in Families Fast10 Fast; do
            build "$module"
            replay_module "$module"
        done
        ;;
    replay-baseline)
        replay_module Baseline10
        replay_module Baseline
        ;;
    audit)
        # The audit walks this empty proof directory and the named experiment modules.
        mkdir -p proof
        measure audit lean --tstack=400000 --run "$worktree/scripts/AxiomAudit.lean" \
            Baseline Chunked Chunk{0..7} BenchSupported Aliases Families Fast10 Fast
        # The first two baseline artifacts were built with the same declaration names.
        measure audit-baseline10 lean --tstack=400000 --run "$worktree/scripts/AxiomAudit.lean" \
            Baseline10
        ;;
    *)
        echo "usage: bash $experiment/benchmark.sh {baseline|chunks|compose|edit|aliases|families|replay-baseline|audit}" >&2
        exit 2
        ;;
esac
