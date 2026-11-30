# Recipes shared with riscfree: proof dependencies, the proof build, the
# source scan and axiom audit, and kernel replay.
import 'verify.just'

scratch := "target/checks"
llvm_objdump := `ls "$(rustc --print sysroot)"/lib/rustlib/*/bin/llvm-objdump 2>/dev/null | head -n 1`

# Everything CI checks: the proofs and linked machine code, then the QEMU run.
verify: prove emulate

# Check the proofs, axioms, approved statements, and the linked machine code
# of both the QEMU harness and the ESP32-C3 firmware.
prove:
    #!/usr/bin/env bash
    set -euo pipefail
    just audit-proofs
    mapfile -t emulator < <(python3 scripts/build_harness.py emulator)
    mapfile -t firmware < <(python3 scripts/build_harness.py firmware)
    # Both build scripts compile the same crate the same way.
    cmp "${emulator[1]}" "${firmware[1]}"
    { cat scripts/RoutineChecks.lean
      printf '#eval RoutineChecks.run "%s" ["%s", "%s"] ["%s"] "%s"\n' \
        "${emulator[1]}" "${emulator[0]}" "${firmware[0]}" "${emulator[0]}" "{{scratch}}"
    } | lake env lean -DwarningAsError=true --stdin
    mapfile -t arguments < "{{scratch}}/axiom-path-arguments"
    lake env lean --run scripts/AxiomPaths.lean "${arguments[@]}"
    mapfile -t symbols < "{{scratch}}/symbols"
    for executable in "${emulator[0]}" "${firmware[0]}"; do
        python3 scripts/check_call_sites.py "{{llvm_objdump}}" "$executable" "${symbols[@]}"
    done

# Build the QEMU harness, which links the routines, and run its test cases.
emulate:
    cd emulator && cargo run --locked --release

# Optional: flash the ESP32-C3 firmware and print its test results. Run `just prove` first.
run-esp32:
    cd firmware && cargo run --locked --release

# Print a routine's linked words and disassembly from the QEMU harness.
disasm symbol:
    #!/usr/bin/env bash
    set -euo pipefail
    mapfile -t paths < <(python3 scripts/build_harness.py emulator)
    "{{llvm_objdump}}" -d --disassemble-symbols="{{symbol}}" "${paths[0]}"

# Draft the Lean instruction table for a routine. Lean checks every entry.
draft-table symbol:
    #!/usr/bin/env bash
    set -euo pipefail
    mapfile -t paths < <(python3 scripts/build_harness.py emulator)
    python3 scripts/lean_table.py "{{llvm_objdump}}" "${paths[0]}" "{{symbol}}"

# Print an elaborated statement for review, for example `just statement Routines.AddWrapping.Spec`.
statement name:
    printf 'import Routines\nset_option pp.fieldNotation false\n#print %s\n' "{{name}}" | lake env lean --stdin

# For reviewers only: record the digest of a statement you have read and approve.
approve-statement name:
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs
    digest=$({ cat scripts/RoutineChecks.lean; echo '#eval RoutineChecks.printDigests'; } \
        | lake env lean --stdin | awk -v name="{{name}}" '$1 == name { print $2 }')
    [[ -n "$digest" ]] || { echo "{{name}} is not a registered statement" >&2; exit 1; }
    python3 - "{{name}}" "$digest" <<'PYTHON'
    import sys
    from pathlib import Path
    name, digest = sys.argv[1:]
    path = Path("proof/Routines/approved-statements.txt")
    lines = [line for line in path.read_text().splitlines() if line.split()[:1] != [name]]
    path.write_text("\n".join(lines + [f"{name} {digest}"]) + "\n")
    print(f"approved {name} {digest}")
    PYTHON

# The longest replays, which `kernel-check` starts first.
slowest-replays := "Riscfree.RV32.DecoderNormalForm"
