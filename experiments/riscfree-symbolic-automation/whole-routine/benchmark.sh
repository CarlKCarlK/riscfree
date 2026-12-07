#!/usr/bin/env bash
# Run from the symbolic-automation worktree with its prepared Lake cache.
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
cd "$repo" || exit
work=$(realpath -m "${1:?pass an artifact directory under ~/.cache}")
logs=$(realpath -m "${2:?pass a log directory under ~/deldir}")
trials=${3:-3}
if [[ ! $trials =~ ^[1-9][0-9]*$ ]]; then
    echo "trial count must be a positive integer" >&2
    exit 2
fi
baseline=618791153ca2b3ca03feecaf994cd3909feef4ed
patch_file=experiments/riscfree-symbolic-automation/whole-routine/PopcountSwar.patch

mkdir -p "$work"/{manual,symbolic} "$logs"
git show "$baseline:proof/PopcountSwar.lean" > "$work/manual/PopcountSwar.lean"
cp "$work/manual/PopcountSwar.lean" "$work/symbolic/"
patch --batch --fuzz=0 -p1 -d "$work/symbolic" < "$patch_file"
for variant in manual symbolic; do
    cp lean-toolchain "$work/$variant/"
done
imports=$(sed -n 's/^import /+/p' "$work/symbolic/PopcountSwar.lean")
mapfile -t imports <<< "$imports"
lake build --rehash "${imports[@]}" > "$logs/imports.log" 2>&1
common_path=$(lake env printenv LEAN_PATH)
lean --version > "$logs/version.log"
sha256sum "$work"/{manual,symbolic}/PopcountSwar.lean > "$logs/source-sha256.txt"
printf 'variant,trial,phase,elapsed_s,peak_kib\n' > "$logs/timings.csv"

run_variant() (
    local variant=$1 trial=$2
    cd "$work/$variant" || exit
    export LEAN_PATH="$PWD:$common_path"
    /usr/bin/time -a -o "$logs/timings.csv" -f "$variant,$trial,build,%e,%M" \
        lean --tstack=400000 -DwarningAsError=true -o PopcountSwar.olean PopcountSwar.lean \
        > "$logs/$variant-$trial-build.log" 2>&1
    /usr/bin/time -a -o "$logs/timings.csv" -f "$variant,$trial,replay,%e,%M" \
        lean --tstack=400000 --run "$repo/scripts/KernelCheck.lean" PopcountSwar \
        > "$logs/$variant-$trial-replay.log" 2>&1
)

for ((trial = 1; trial <= trials; ++trial)); do
    order=(manual symbolic)
    if ((trial % 2 == 0)); then
        order=(symbolic manual)
    fi
    for variant in "${order[@]}"; do
        run_variant "$variant" "$trial"
        printf '%s trial %s built and replayed\n' "$variant" "$trial"
    done
done

for variant in manual symbolic; do
    (
        cd "$work/$variant" || exit
        export LEAN_PATH="$PWD:$common_path"
        printf '%s\n' 'import PopcountSwar' \
            '#print axioms Riscfree.PopcountSwar.popcount128SwarSailCorrect' |
            lean --tstack=400000 --stdin > "$logs/$variant-axioms.log" 2>&1
    )
done
diff -u "$logs/manual-axioms.log" "$logs/symbolic-axioms.log"

python3 - "$work" "$logs" <<'PY'
import csv
from pathlib import Path
import statistics
import sys

work, logs = map(Path, sys.argv[1:])
print("variant,module_lines,step_code_lines,step_code_characters")
for variant in ("manual", "symbolic"):
    source = (work / variant / "PopcountSwar.lean").read_text()
    section = source.split("section SailInstructions\n", 1)[1].split("\nend SailInstructions", 1)[0]
    lines = [line.strip() for line in section.splitlines()
             if line.strip() and not line.lstrip().startswith("--")]
    print(f"{variant},{len(source.splitlines())},{len(lines)},{sum(map(len, lines))}")

print("variant,phase,median_elapsed_s,median_peak_kib")
with (logs / "timings.csv").open() as stream:
    rows = list(csv.DictReader(stream))
for variant in ("manual", "symbolic"):
    for phase in ("build", "replay"):
        measured = [row for row in rows if row["variant"] == variant and row["phase"] == phase]
        elapsed = statistics.median(float(row["elapsed_s"]) for row in measured)
        peak = statistics.median(int(row["peak_kib"]) for row in measured)
        print(f"{variant},{phase},{elapsed:.2f},{peak:g}")
PY
