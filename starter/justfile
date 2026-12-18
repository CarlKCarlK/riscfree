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
    built=$({{harness}})
    mapfile -t paths <<< "$built"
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
    #!/usr/bin/env bash
    set -euo pipefail
    built=$({{harness}})
    mapfile -t paths <<< "$built"
    python3 infrastructure/scripts/run_harness.py "${paths[0]}"
    if [[ -f infrastructure/scripts/run_panic_cases.py ]]; then
        python3 -B infrastructure/scripts/run_panic_cases.py
    fi

# Print a routine's linked words and disassembly.
disasm symbol:
    #!/usr/bin/env bash
    set -euo pipefail
    built=$({{harness}})
    mapfile -t paths <<< "$built"
    "{{llvm_objdump}}" -d --disassemble-symbols="{{symbol}}" "${paths[0]}"

# Draft the Lean instruction table for a routine. Lean checks every entry.
draft-table symbol mode="table":
    #!/usr/bin/env bash
    set -euo pipefail
    options=()
    case {{quote(mode)}} in
        table) ;;
        facts) options+=(--facts) ;;
        decode) options+=(--decode) ;;
        *) echo 'Usage: just draft-table <symbol> [table|facts|decode]' >&2; exit 2 ;;
    esac
    built=$({{harness}})
    mapfile -t paths <<< "$built"
    python3 infrastructure/scripts/lean_table.py "{{llvm_objdump}}" "${paths[0]}" {{quote(symbol)}} "${options[@]}"

# Draft the helper symbol names, offsets, and trampoline immediates for a
# routine that calls a certified compiler helper. Untrusted convenience:
# `just prove` independently verifies every linked byte in `RoutineChecks.lean`.
[doc("Resolve certified compiler helpers in the linked ELF for Code.lean and Routines.lean")]
helper-bindings caller="" elf="":
    #!/usr/bin/env bash
    set -euo pipefail
    target={{quote(elf)}}
    if [[ -z "$target" ]]; then
        built=$({{harness}})
        mapfile -t paths <<< "$built"
        target="${paths[0]}"
    fi
    if [[ -n {{quote(caller)}} ]]; then
        { cat infrastructure/scripts/HelperBindings.lean
          printf '\n#eval HelperBindings.run "%s" (some "%s")\n' "$target" {{quote(caller)}}
        } | lake env lean --stdin
    else
        { cat infrastructure/scripts/HelperBindings.lean
          printf '\n#eval HelperBindings.run "%s" none\n' "$target"
        } | lake env lean --stdin
    fi

# Check specifications, shared specification definitions (`proof/Riscfree/Spec/`),
# and composition theorems (`proof/Routines/Composition/`) without needing
# machine-code proofs, `proof/Routines.lean`, approvals, Cargo, or QEMU.
[doc("Check specifications, shared spec definitions, and composition theorems")]
[positional-arguments]
check-specs *args: fetch-proof-deps
    @python3 -B infrastructure/scripts/check_specs.py "$@"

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

[doc("Write a review for every registered statement without approving it")]
review-all directory jobs="auto":
    @python3 -B infrastructure/scripts/review_statement.py review-all {{quote(directory)}} {{quote(jobs)}}

[doc("Compute the approval digest without writing an approval")]
statement-digest symbol name="":
    @python3 -B infrastructure/scripts/review_statement.py digest {{quote(symbol)}} {{quote(name)}}

# For reviewers only: record the digest of behavior and coverage you have read.
[doc("Reviewers only: approve a behavioral statement and coverage")]
approve-statement symbol name="":
    @python3 -B infrastructure/scripts/review_statement.py approve {{quote(symbol)}} {{quote(name)}}

[doc("Reviewers only: retire an obsolete approval and keep its saved snapshot")]
retire-statement symbol:
    @python3 -B infrastructure/scripts/review_statement.py retire {{quote(symbol)}}

[doc("Make a local ZIP for an outside advisor")]
[positional-arguments]
export-advice *args:
    @python3 -B infrastructure/scripts/export_advice.py "$@"

[doc("Start a separate Git project from this starter commit")]
[positional-arguments]
standalone-project *args:
    @python3 -B infrastructure/scripts/standalone_project.py "$@"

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

# List this starter version's experiments, or create a separate proof-free
# checkout of one: `just experiment <name>`.
[doc("List experiments, or create a proof-free experiment checkout")]
[positional-arguments]
experiment *args:
    @python3 infrastructure/scripts/select_experiment.py "$@"

# Copy Rust and harness sources into the current checkout without touching Lean.
[doc("List source-only examples or apply one to this checkout")]
example name="":
    #!/usr/bin/env bash
    set -euo pipefail
    name={{quote(name)}}
    directory=infrastructure/examples
    if [[ -z "$name" ]]; then
        shopt -s nullglob
        for patch in "$directory"/*.patch; do
            basename "$patch" .patch
        done
        exit 0
    fi
    if [[ ! "$name" =~ ^[a-z0-9]+(-[a-z0-9]+)*$ || ! -f "$directory/$name.patch" ]]; then
        printf 'Unknown source-only example %s. Run just example to list available examples.\n' "$name" >&2
        exit 2
    fi
    patch="$directory/$name.patch"
    if git apply --reverse --check -- "$patch" 2>/dev/null; then
        printf 'Source-only example %s is already applied.\n' "$name"
        exit 0
    fi
    # A container volume clone can change ownership after Git writes its index.
    git status --short --untracked-files=no >/dev/null
    git apply --check --index -- "$patch"
    git apply -- "$patch"
    printf 'Applied %s Rust sources and tests.\n' "$name"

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
