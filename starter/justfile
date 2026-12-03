# Recipes shared with riscfree: proof dependencies, the proof build, the
# source scan and axiom audit, and kernel replay.
import 'infrastructure/verify.just'

scratch := "target/checks"
llvm_objdump := `ls "$(rustc --print sysroot)"/lib/rustlib/*/bin/llvm-objdump 2>/dev/null | head -n 1`
harness := "python3 infrastructure/scripts/build_harness.py infrastructure/emulator"

# Build and check the proof infrastructure and the QEMU executable. Needs no
# completed proof, verifies no routine, and lists the routines not yet verified.
[doc("Build and check the infrastructure; verifies no routine")]
setup:
    #!/usr/bin/env bash
    set -euo pipefail
    just audit-proofs
    mapfile -t paths < <({{harness}})
    { printf 'import Routines\n'
      cat infrastructure/scripts/StatementDigest.lean infrastructure/scripts/RoutineChecks.lean
      printf '#eval RoutineChecks.setup "%s" "%s" "%s"\n' "${paths[1]}" "${paths[0]}" "{{scratch}}"
    } | lake env lean -DwarningAsError=true --stdin

# Run the test cases natively with `cargo test`, using the same routines and
# cases as `just emulate`. Passing tests are not a proof.
test:
    cargo test --locked -- --show-output

# Run the test cases under QEMU. Passing tests are not a proof.
emulate:
    cd infrastructure/emulator && cargo run --locked --release

# Print a routine's linked words and disassembly.
disasm symbol:
    #!/usr/bin/env bash
    set -euo pipefail
    mapfile -t paths < <({{harness}})
    "{{llvm_objdump}}" -d --disassemble-symbols="{{symbol}}" "${paths[0]}"

# Draft the Lean instruction table for a routine. Lean checks every entry.
draft-table symbol:
    #!/usr/bin/env bash
    set -euo pipefail
    mapfile -t paths < <({{harness}})
    python3 infrastructure/scripts/lean_table.py "{{llvm_objdump}}" "${paths[0]}" "{{symbol}}"

# Print the behavior and the coverage obligation before review.
# Prints every riscfree definition and structure that the approval digest
# covers: the specification's module first, then the shared machine contract.
# The Sail model and Lean's library are digested but not printed.
[doc("Print a behavioral statement and the shared definitions it is approved with")]
statement name:
    #!/usr/bin/env bash
    set -euo pipefail
    statement="{{name}}"
    [[ "$statement" =~ ^Routines(\.[A-Za-z_][A-Za-z0-9_]*)+\.Spec$ ]]
    lake build "$statement"
    {
        printf 'import %s\n' "$statement"
        cat infrastructure/scripts/StatementDigest.lean
        printf 'set_option pp.fieldNotation false\nrun_cmd StatementDigest.printReview "%s".toName\n' "$statement"
    } | lake env lean -DwarningAsError=true --stdin

[doc("Compute the approval digest without writing an approval")]
statement-digest symbol name:
    #!/usr/bin/env bash
    set -euo pipefail
    symbol="{{symbol}}"
    statement="{{name}}"
    [[ "$symbol" =~ ^[A-Za-z_][A-Za-z0-9_]*$ && "$statement" =~ ^Routines(\.[A-Za-z_][A-Za-z0-9_]*)+\.Spec$ ]]
    lake build "$statement" >&2
    { printf 'import %s\n' "$statement"
      cat infrastructure/scripts/StatementDigest.lean
      printf '#eval StatementDigest.printDigest "%s" "%s".toName\n' "$symbol" "$statement"
    } | lake env lean -DwarningAsError=true --stdin

# For reviewers only: record the digest of behavior and coverage you have read.
[doc("Reviewers only: approve a behavioral statement and coverage")]
approve-statement symbol name:
    #!/usr/bin/env bash
    set -euo pipefail
    # Approval is a person's decision. Refuse without an interactive terminal
    # (coding agents usually run commands without one), and require the
    # reviewer to type the symbol. `RISCFREE_APPROVE_IN_TEST=1` is for the
    # checker's own automated tests; agents must never set it. This guards
    # against accidents; the trusted record is the reviewed Git history.
    if [[ "${RISCFREE_APPROVE_IN_TEST:-}" != 1 ]]; then
        if [[ ! -t 0 || ! -t 1 ]]; then
            echo "approve-statement: run this yourself, in a terminal; approvals are for people" >&2
            exit 1
        fi
    fi
    record=$(just statement-digest "{{symbol}}" "{{name}}")
    if [[ "${RISCFREE_APPROVE_IN_TEST:-}" != 1 ]]; then
        just statement "{{name}}"
        echo "Digest record: $record"
        read -r -p "To approve this statement for {{symbol}}, type {{symbol}}: " answer
        if [[ "$answer" != "{{symbol}}" ]]; then
            echo "approve-statement: not approved" >&2
            exit 1
        fi
    fi
    python3 - "{{symbol}}" "{{name}}" "$record" <<'PYTHON'
    import re
    import sys
    from pathlib import Path

    symbol, name, record = sys.argv[1:]
    fields = record.split()
    if len(fields) != 3 or fields[:2] != [symbol, name] or not re.fullmatch(r"[0-9a-f]{64}", fields[2]):
        sys.exit(f"could not compute the digest of {name}")
    path = Path("proof/Routines/approved-statements.txt")
    lines = [line for line in path.read_text().splitlines() if line.split()[:1] not in ([symbol], [name])]
    path.write_text("\n".join(lines + [record]) + "\n")
    print(f"approved {record}")
    PYTHON

# For people only: start the next experiment from the verified baseline. It
# archives the current changes as the local ref `refs/experiments/<time>`
# (`discard` skips the archive), then restores the baseline, keeping `.lake`,
# `target/`, and editor and agent settings. Coding agents must never run this
# or `mark-baseline`. The confirmation protects against accidents; it is not a
# security boundary.
[doc("People only: archive (or `discard`) this experiment and restore the baseline")]
reset-experiment mode="archive":
    @bash infrastructure/scripts/experiment.sh reset {{quote(mode)}}

# For people only: record the current clean, verified commit as the baseline
# that `reset-experiment` restores. It runs `just verify` first.
[doc("People only: verify this commit and make it the experiment baseline")]
mark-baseline:
    @bash infrastructure/scripts/experiment.sh mark-baseline

# Remove a routine's statement, proof, nonvacuity, table, registry entry, and
# approval, keeping its Rust code and test cases, to reconstruct the proof.
[doc("Remove a routine's proof to reconstruct it; `git restore proof` undoes it")]
reset-proof symbol:
    python3 infrastructure/scripts/reset_proof.py "{{symbol}}"

# Verify every routine: the proofs, their axioms, the approved statements, and
# the linked machine code. Fails unless every function in `src/lib.rs` has an
# approved statement and a proof.
[doc("Verify every routine; fails while any is unproved")]
prove mode="verbose":
    @bash infrastructure/scripts/verify_starter.sh prove {{quote(mode)}} {{quote(scratch)}}

# Everything CI checks: the proof checks, then the test cases under QEMU.
[doc("Verify proofs and run QEMU tests; add verbose for full diagnostics")]
verify mode="quiet":
    @bash infrastructure/scripts/verify_starter.sh verify {{quote(mode)}} {{quote(scratch)}}

[doc("Check all registered certificates and require a proven counterexample")]
check-counterexamples mode="quiet":
    @bash infrastructure/scripts/verify_starter.sh check-counterexamples {{quote(mode)}} {{quote(scratch)}}

# The longest replays, which `kernel-check` starts first.
slowest-replays := "Riscfree.RV32.DecoderNormalForm"
