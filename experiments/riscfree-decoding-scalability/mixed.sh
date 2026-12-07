#!/usr/bin/env bash
set -euo pipefail

experiment="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
worktree="$(git -C "$experiment" rev-parse --show-toplevel)"
cache="$HOME/.cache/riscfree-decoding-scalability/rv32im"
logs="$HOME/deldir/riscfree-decoding-scalability/rv32im"
priority=(nice -n 19 ionice -c3 taskset -c 16-23)
mkdir -p "$cache" "$logs"
exec {lock}>"$cache/mixed.lock"
flock -n "$lock"
cd "$worktree"
export ELAN_TOOLCHAIN LEAN_PATH
ELAN_TOOLCHAIN="$(cat lean-toolchain)"
LEAN_PATH="$cache:$(lake env printenv LEAN_PATH)"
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
    local module="$1" imports="$2"
    {
        printf 'import %s\n\n' "$imports"
        printf '%s\n' 'open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32'
        printf 'namespace %s\n' "$module"
        sed -n '/^def instructions /,/^end Riscfree/p' "$worktree/proof/RangeInsert/DeleteTable.lean" |
            sed -e '/^end Riscfree/d' -e 's/List (Word × instruction)/List (BitVec 32 × instruction)/'
        printf 'end %s\n' "$module"
    } > "$module.lean"
}

incremental() {
    local label="$1" module="$2"
    # Change one immediate and its independently written AST in the scratch
    # table. Only the table is rebuilt. These edited bytes are a timing input.
    sed -i 's/(0xfd010113, .ITYPE (0xfd0, reg 2, reg 2, .ADDI))/(0xfd110113, .ITYPE (0xfd1, reg 2, reg 2, .ADDI))/' "$module.lean"
    rg -q '(0xfd110113' --fixed-strings "$module.lean"
    build "$label.incremental" "$module"
    replay "$label.incremental-replay" "$module"
}

case "${1:-}" in
    baseline)
        draft MixedBaseline Riscfree.RV32.Decode
        build baseline.build MixedBaseline
        replay baseline.replay MixedBaseline
        incremental baseline MixedBaseline
        ;;
    baseline-edit)
        # Reuse the already measured clean baseline artifact.
        draft MixedBaseline Riscfree.RV32.Decode
        incremental baseline MixedBaseline
        ;;
    fast)
        draft MixedFast Riscfree.RV32.DecodeFast
        # The trap premise and table statement match the baseline verbatim.
        python3 - <<'PY'
from pathlib import Path

table = Path("MixedFast.lean")
source = table.read_text(encoding="utf-8")
start = source.index("  unfold instructions\n", source.index("theorem linkedWordsDecode"))
end = source.index("\nend MixedFast", start)
proof = "  decode_table_fast_without_traps instructions [privilege, landingPad]\n"
table.write_text(source[:start] + proof + source[end:], encoding="utf-8")
PY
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
        # Drop the original decoder's regression theorem, which takes minutes;
        # `encodingsDecodeByClass` checks the same table with the class theorems.
        python3 - <<'PY'
from pathlib import Path

module = Path("MixedAgreement.lean")
source = module.read_text(encoding="utf-8")
start = source.index("set_option maxRecDepth 32768 in\nset_option maxHeartbeats 16000000 in\ntheorem encodingsDecode (")
finish = "  decode_table encodings [privilege, landingPad, misaRead, multiply]\n"
end = source.index(finish, start) + len(finish)
module.write_text(source[:start] + source[end:], encoding="utf-8")
PY
        build agreement.build MixedAgreement
        draft MixedStrict Riscfree.RV32.DecodeFast
        sed -i 's/decode_word_normal_form/decode_word_class/' MixedStrict.lean
        build strict.build MixedStrict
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
