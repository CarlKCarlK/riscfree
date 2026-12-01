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
    { cat infrastructure/scripts/RoutineChecks.lean
      printf '#eval RoutineChecks.setup "%s" "%s" "%s"\n' "${paths[1]}" "${paths[0]}" "{{scratch}}"
    } | lake env lean -DwarningAsError=true --stdin

# Run the test cases natively with `cargo test`, using the same routines and
# cases as `just emulate`. Passing tests are not a proof.
test:
    cd routines && cargo test --locked -- --show-output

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

# Print an elaborated statement for review, for example `just statement Routines.<Name>.Spec`.
[doc("Print a statement for review")]
statement name:
    printf 'import Routines\nset_option pp.fieldNotation false\n#print %s\n' "{{name}}" | lake env lean --stdin

# For reviewers only: record the digest of a statement you have read and approve.
[doc("Reviewers only: approve a statement you have read")]
approve-statement name:
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs
    digest=$({ cat infrastructure/scripts/RoutineChecks.lean
        printf '#eval RoutineChecks.printDigest "%s".toName\n' "{{name}}"; } \
        | lake env lean --stdin | awk -v name="{{name}}" '$1 == name { print $2 }')
    [[ -n "$digest" ]] || { echo "could not compute the digest of {{name}}" >&2; exit 1; }
    python3 - "{{name}}" "$digest" <<'PYTHON'
    import sys
    from pathlib import Path
    name, digest = sys.argv[1:]
    path = Path("proof/Routines/approved-statements.txt")
    lines = [line for line in path.read_text().splitlines() if line.split()[:1] != [name]]
    path.write_text("\n".join(lines + [f"{name} {digest}"]) + "\n")
    print(f"approved {name} {digest}")
    PYTHON

# Remove a routine's statement, proof, nonvacuity, table, registry entry, and
# approval, keeping its Rust code and test cases, to reconstruct the proof.
[doc("Remove a routine's proof to reconstruct it; `git restore proof` undoes it")]
reset-proof symbol:
    python3 infrastructure/scripts/reset_proof.py "{{symbol}}"

# Verify every routine: the proofs, their axioms, the approved statements, and
# the linked machine code. Fails unless every function in `routines/` has an
# approved statement and a proof.
[doc("Verify every routine; fails while any is unproved")]
prove:
    #!/usr/bin/env bash
    set -euo pipefail
    logs="{{scratch}}/logs"
    mkdir -p "$logs"
    just fetch-proof-deps
    python3 infrastructure/scripts/check_proof_sources.py
    # Independent checks run at the same time, each into its own log; every log
    # is printed afterwards, and any failure fails `prove`. The QEMU harness
    # (Cargo) builds while Lean builds.
    {{harness}} > "$logs/harness-paths" 2> "$logs/harness.log" &
    harness_job=$!
    just build-proofs
    harness_status=0
    wait "$harness_job" || harness_status=$?
    # The axiom audit runs alongside the routine checks and axiom-path search.
    just axiom-audit > "$logs/axiom-audit.log" 2>&1 &
    audit_job=$!
    routine_status=0
    # Bash ignores `set -e` inside a command whose status is tested, so every
    # step below is chained with `&&`; a stale argument file is removed first.
    rm -f "{{scratch}}/axiom-path-arguments"
    if (( harness_status == 0 )); then
        {
            mapfile -t paths < "$logs/harness-paths" &&
            { cat infrastructure/scripts/RoutineChecks.lean
              printf '#eval RoutineChecks.run "%s" "%s" "%s"\n' "${paths[1]}" "${paths[0]}" "{{scratch}}"
            } | lake env lean -DwarningAsError=true --stdin &&
            mapfile -t arguments < "{{scratch}}/axiom-path-arguments" &&
            lake env lean --run infrastructure/scripts/AxiomPaths.lean "${arguments[@]}"
        } > "$logs/routine-checks.log" 2>&1 || routine_status=$?
    else
        echo "(skipped: the QEMU harness did not build)" > "$logs/routine-checks.log"
        routine_status=$harness_status
    fi
    audit_status=0
    wait "$audit_job" || audit_status=$?
    failed=()
    for check in harness:$harness_status axiom-audit:$audit_status routine-checks:$routine_status; do
        name=${check%%:*}
        echo "== $name"
        cat "$logs/$name.log"
        [[ ${check##*:} == 0 ]] || failed+=("$name")
    done
    if (( ${#failed[@]} )); then
        echo "prove: failed: ${failed[*]} (logs in $logs)" >&2
        exit 1
    fi
    echo "prove: every routine is verified."

# Everything CI checks: `just prove`, then the test cases under QEMU.
verify: prove emulate

# The longest replays, which `kernel-check` starts first.
slowest-replays := "Riscfree.RV32.DecoderNormalForm"
