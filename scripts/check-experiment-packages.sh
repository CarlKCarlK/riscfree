#!/usr/bin/env bash
# Usage: scripts/check-experiment-packages.sh <release directory> <image> [verdicts]
#        scripts/check-experiment-packages.sh <release directory> --native [verdicts]
#
# Check every experiment bundle that `just package-release-experiments` wrote
# to <release directory>, each in its own disposable WSL Containers volume on
# <image> (see starter/infrastructure/container/wslc.sh test-volume), or, with
# `--native`, on this host's tools in a fresh clone seeded with riscfree's Lean
# artifacts (scripts/seed_starter_artifacts.py), one at a time and removed
# afterward, as hosted CI does:
#
# - proof-free: `just setup` and `just emulate` pass, every approved statement
#   reproduces its digest, and `just verify` fails only because the approvals
#   have no registered certificate;
# - solved, verdict "correct": `just verify` passes, with independent kernel
#   replay for the generic BoundedVec experiment;
# - solved, verdict "incorrect": `just check-counterexamples` passes and
#   `just verify` reports a routine proven incorrect.
#
# The verdict comes from starter-experiments/<name>/experiment.json at the
# riscfree commit recorded in the bundle, or, on a host without riscfree's
# history, from [verdicts], a JSON object mapping names to verdicts (written
# by `just experiment-verdicts`). Verdicts stay out of the release directory,
# which is published. Run the image form where `wslc.exe` is available (the
# laptop CI host), under the laptop build lock. Set RISCFREE_WSLC and
# RISCFREE_CI_CONTAINER_CPUS as for wslc.sh.
set -euo pipefail

release=$(realpath "${1:?usage: check-experiment-packages.sh <release directory> <image>}")
image=${2:?usage: check-experiment-packages.sh <release directory> <image>|--native}
verdicts=${3:+$(realpath "$3")}
riscfree=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

(cd "$release" && sha256sum --check --quiet SHA256SUMS)
checks=0
failures=()
for bundle in "$release"/*.bundle; do
    name=$(basename "$bundle" .bundle)
    checkout="$scratch/$name"
    git clone -q "$bundle" "$checkout"
    marker="$checkout/infrastructure/RISCFREE_EXPORT.toml"
    field() { sed -n "s/^$1 = \"\\(.*\\)\"$/\\1/p" "$marker"; }
    experiment=$(field experiment)
    variant=$(field variant)
    source=$(field commit)
    if [[ -n "$verdicts" ]]; then
        verdict=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' \
            "$verdicts" "$experiment")
    else
        verdict=$(git -C "$riscfree" show "$source:starter-experiments/$experiment/experiment.json" |
            python3 -c 'import json, sys; print(json.load(sys.stdin)["verdict"])')
    fi
    echo "=== $name: $experiment $variant (verdict $verdict) at $(git -C "$checkout" rev-parse HEAD)"
    check=$(cat <<'CHECK'
variant=$1 verdict=$2 experiment=$3
test "$(git rev-list --all --count)" = 1
test "$(git rev-parse experiment-baseline)" = "$(git rev-parse HEAD)"
test ! -e infrastructure/experiments.json
log=target/experiment-check.log
mkdir -p target
case "$variant:$verdict" in
proof-free:*)
    /usr/bin/time -f 'setup elapsed %e s' just setup
    just emulate
    awk '!/^#/ && NF {print $1, $2, $3}' proof/Routines/approved-statements.txt |
    while read -r symbol statement digest; do
        just statement-digest "$symbol" "$statement" | tee target/digest.txt
        grep -Fq "$digest" target/digest.txt
    done
    if /usr/bin/time -f 'verify elapsed %e s' just verify verbose > "$log" 2>&1; then
        echo "a proof-free variant passed just verify" >&2
        exit 1
    fi
    grep -E 'which no registered routine( or composition)? uses' "$log"
    ;;
solved:correct)
    if [[ "$experiment" == bounded-vec ]]; then
        just test
    fi
    /usr/bin/time -f 'verify elapsed %e s' just verify
    if [[ "$experiment" == bounded-vec ]]; then
        /usr/bin/time -f 'kernel replay elapsed %e s' just kernel-check 2
    fi
    ;;
solved:incorrect)
    /usr/bin/time -f 'check-counterexamples elapsed %e s' just check-counterexamples
    if just verify > "$log" 2>&1; then
        echo "an incorrect experiment passed just verify" >&2
        exit 1
    fi
    grep -F 'proven incorrect for the approved specification and linked executable' "$log"
    ;;
*)
    echo "unexpected variant $variant or verdict $verdict" >&2
    exit 1
    ;;
esac
rm -f "$log" target/digest.txt
test -z "$(git status --porcelain)"
echo "PASS $variant $verdict"
CHECK
)
    status=0
    if [[ "$image" == --native ]]; then
        python3 "$riscfree/scripts/seed_starter_artifacts.py" "$checkout"
        (cd "$checkout" && bash -eo pipefail -c "$check" bash "$variant" "$verdict" "$experiment" < /dev/null) ||
            status=$?
    else
        bash "$checkout/infrastructure/container/wslc.sh" test-volume "$checkout" "$image" \
            bash -eo pipefail -c "$check" bash "$variant" "$verdict" "$experiment" < /dev/null ||
            status=$?
    fi
    if (( status != 0 )); then
        printf 'FAIL %s (exit %s)\n' "$name" "$status" >&2
        failures+=("$name")
    fi
    rm -rf "$checkout"  # This clone and its seeded Lean artifacts.
    checks=$((checks + 1))
done
if (( checks == 0 )); then
    echo "check-experiment-packages: no bundles in $release" >&2
    exit 1
fi
if (( ${#failures[@]} != 0 )); then
    printf 'check-experiment-packages: %s of %s bundles failed\n' "${#failures[@]}" "$checks" >&2
    printf '  %s\n' "${failures[@]}" >&2
    exit 1
fi
echo "check-experiment-packages: all $checks bundles passed"
