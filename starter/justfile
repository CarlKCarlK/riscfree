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
    @python3 -B infrastructure/scripts/review_statement.py statement {{quote(name)}}

[doc("Review a routine's specification and shared contract changes since approval")]
review-statement symbol name="":
    @python3 -B infrastructure/scripts/review_statement.py review {{quote(symbol)}} {{quote(name)}}

[doc("Compute the approval digest without writing an approval")]
statement-digest symbol name="":
    @python3 -B infrastructure/scripts/review_statement.py digest {{quote(symbol)}} {{quote(name)}}

# For reviewers only: record the digest of behavior and coverage you have read.
[doc("Reviewers only: approve a behavioral statement and coverage")]
approve-statement symbol name="":
    @python3 -B infrastructure/scripts/review_statement.py approve {{quote(symbol)}} {{quote(name)}}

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

# List this starter version's experiments, or create a separate checkout of one:
# `just experiment <name>` (proof-free) or `just experiment <name> solved`.
[doc("List experiments, or create a proof-free or solved experiment checkout")]
[positional-arguments]
experiment *args:
    @python3 infrastructure/scripts/select_experiment.py "$@"

# Remove a routine's statement, proof, nonvacuity, table, registry entry, and
# approval, keeping its Rust code and test cases, to reconstruct the proof.
[doc("Remove a routine's proof to reconstruct it; `git restore proof` undoes it")]
reset-proof symbol:
    python3 -B infrastructure/scripts/reset_proof.py {{quote(symbol)}}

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
