#!/usr/bin/env bash
set -euo pipefail

experiment="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
worktree="$(git -C "$experiment" rev-parse --show-toplevel)"
cache="${RISCFREE_DECODING_CACHE:-$HOME/.cache/riscfree-decoding-scalability}/rv32im"
logs="${RISCFREE_DECODING_LOGS:-$HOME/deldir/riscfree-decoding-scalability}/rv32im"
priority=(nice -n 19 ionice -c3 taskset -c "${RISCFREE_BENCHMARK_CPUS:-16-23}")
mkdir -p "$cache" "$logs"
cache=$(realpath -- "$cache")
logs=$(realpath -- "$logs")
exec {lock}>"$cache/mixed.lock"
flock -n "$lock"
cd "$worktree"
export ELAN_TOOLCHAIN LEAN_PATH
ELAN_TOOLCHAIN="$(cat lean-toolchain)"
project_imports=$(lake env printenv LEAN_PATH)
"${priority[@]}" lake build --rehash +Riscfree.RV32.Decode +Riscfree.RV32.DecodeFast \
    +Riscfree.RV32.DecodeClasses > "$logs/imports.log" 2>&1
LEAN_PATH="$project_imports:$cache"
cd "$cache"

measure() {
    local label="$1"
    shift
    "${priority[@]}" /usr/bin/time -o "$logs/$label.time" -f 'wall=%e user=%U sys=%S peak_KiB=%M exit=%x' \
        lean --tstack=400000 "$@" > "$logs/$label.log" 2>&1
}

build() {
    # Remove the old artifact first, so a failed build cannot leave a stale
    # one for a later replay or audit to check in place of the current source.
    rm -f -- "$2.olean"
    measure "$1" -o "$2.olean" "$2.lean"
}

replay() {
    measure "$1" --run "$worktree/scripts/KernelCheck.lean" "$2"
}

draft() {
    local module="$1" imports="$2" word_tactic=${3:-}
    {
        printf 'import %s\n\n' "$imports"
        printf '%s\n' 'open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32'
        printf 'namespace %s\n' "$module"
        # Take the current table and theorem statement. The proof body below
        # selects the tactic being measured, independent of the maintained proof.
        sed -n '/^def instructions /,/^      ext_decode .* := by$/p' \
            "$worktree/proof/RangeInsert/DeleteTable.lean" |
            sed 's/List (Word × instruction)/List (BitVec 32 × instruction)/'
        if [[ -z "$word_tactic" ]]; then
            printf '%s\n' '  decode_table_fast_without_traps instructions [privilege, landingPad]'
        else
            cat <<LEAN
  unfold instructions
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    intro notTrap
    first
    | exact False.elim (notTrap rfl)
    | (show encdec_backwards _ _ = _; $word_tactic [privilege, landingPad])
LEAN
        fi
        printf 'end %s\n' "$module"
    } > "$module.lean"
}

edit_table() {
    local module="$1"
    # Change one immediate and its independently written AST in the scratch
    # table. Only the table is rebuilt. These edited bytes are a timing input.
    sed -i 's/(0xfd010113, .ITYPE (0xfd0, reg 2, reg 2, .ADDI))/(0xfd110113, .ITYPE (0xfd1, reg 2, reg 2, .ADDI))/' "$module.lean"
    rg -q '(0xfd110113' --fixed-strings "$module.lean"
}

incremental() {
    local label="$1" module="$2"
    edit_table "$module"
    build "$label.incremental" "$module"
    replay "$label.incremental-replay" "$module"
}

case "${1:-}" in
    baseline)
        draft MixedBaseline Riscfree.RV32.Decode decode_word_normal_form
        build baseline.build MixedBaseline
        replay baseline.replay MixedBaseline
        incremental baseline MixedBaseline
        ;;
    baseline-edit)
        # Time the edited table directly.
        draft MixedBaseline Riscfree.RV32.Decode decode_word_normal_form
        incremental baseline MixedBaseline
        ;;
    fast)
        draft MixedFast Riscfree.RV32.DecodeFast
        build fast.build MixedFast
        replay fast.replay MixedFast
        incremental fast MixedFast
        ;;
    checks)
        # Isolate decoder tests from the step-level and trap execution imports.
        # The checked table and proof text come from the normal test module.
        {
            printf '%s\n' 'import Riscfree.RV32.DecodeFast'
            sed -n '/^namespace InstructionTests.Supported/,/^-- Directly constructed words/{ /^-- Directly constructed words/d; p; }' \
                "$worktree/proof/InstructionTests/Supported.lean"
            printf '%s\n' 'end InstructionTests.Supported'
        } > MixedAgreement.lean
        build agreement.build MixedAgreement
        draft MixedStrict Riscfree.RV32.DecodeFast decode_word_class
        build strict.build MixedStrict
        draft MixedBaseline Riscfree.RV32.Decode decode_word_normal_form
        edit_table MixedBaseline
        build checks.baseline.build MixedBaseline
        draft MixedFast Riscfree.RV32.DecodeFast
        edit_table MixedFast
        build checks.fast.build MixedFast
        for module in Riscfree.RV32.DecodeClasses Riscfree.RV32.DecodeFast MixedAgreement MixedStrict; do
            replay "$module.replay" "$module"
        done
        mkdir -p proof
        measure mixed.audit --run "$worktree/scripts/AxiomAudit.lean" Riscfree.RV32.DecodeClasses \
            Riscfree.RV32.DecodeFast MixedAgreement MixedStrict MixedBaseline MixedFast
        ;;
    *)
        echo "usage: bash $experiment/mixed.sh {baseline|baseline-edit|fast|checks}" >&2
        exit 2
        ;;
esac
