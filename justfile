# Recipes shared with the starter project: proof dependencies, the proof
# build, the source scan and axiom audit, and kernel replay.
import 'verify.just'

emulator_release := "emulator/target/riscv32im-unknown-none-elf/release"
firmware_release := "target/riscv32imc-unknown-none-elf/release"
# The popcount variants share one output path, so each build is copied here.
linked := "target/linked"

# Flash and monitor one popcount routine: `just run` (bit loop) or `just run swar`.
run algorithm="loop":
    cargo run --locked --release {{ if algorithm == "loop" { "" } else if algorithm == "swar" { "--features swar" } else { error("algorithm must be loop or swar") } }}

# Fetch the pinned RangeSetBlaze revision that supplies the range insertion
# algorithm, so the build scripts can compile it offline.
fetch-range-insert:
    cargo fetch --locked --manifest-path research/vec-ffi/linked/Cargo.toml

check: fetch-range-insert
    cargo check --locked
    cd emulator && cargo check --locked --bins --examples

build:
    cargo build --locked --release

# Build the ESP32-C3 demo and check the linked collection and range insertion routines.
build-raw-vec: fetch-range-insert
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build --locked --release --example raw_vec --features raw-vec-demo
    python3 research/vec-ffi/linked/check_elf.py {{firmware_release}}/examples/raw_vec
    just build-proofs
    {
        cat scripts/LinkedBytes.lean
        printf '%s\n' '#eval linkedBytes ["range-insert", "{{firmware_release}}/examples/raw_vec", "range-insert-shim", "{{firmware_release}}/examples/raw_vec", "sorted-map", "{{firmware_release}}/examples/raw_vec"]'
    } | lake env lean -DwarningAsError=true --stdin

# Flash the checked demo and print its UART test results.
run-raw-vec: build-raw-vec
    espflash flash --monitor {{firmware_release}}/examples/raw_vec

# Run one popcount routine under QEMU instead of on the board: `just emulate` (bit loop) or `just emulate swar`.
emulate algorithm="loop": fetch-range-insert
    cd emulator && cargo run --locked --release {{ if algorithm == "loop" { "" } else if algorithm == "swar" { "--features swar" } else { error("algorithm must be loop or swar") } }}

# Build the QEMU RawVec harness and check the linked instructions of all four routines and that it has no compressed code.
build-emulator-raw-vec: fetch-range-insert
    cd emulator && cargo build --locked --release --example raw_vec
    python3 research/vec-ffi/linked/check_elf.py --uncompressed {{emulator_release}}/examples/raw_vec

# Run the checked RawVec harness under QEMU.
emulate-raw-vec: build-emulator-raw-vec
    cd emulator && cargo run --locked --release --example raw_vec

# Check the Lean proofs and their axioms, then compare each routine's linked bytes in the firmware and the QEMU harness that call it.
prove:
    #!/usr/bin/env bash
    set -euo pipefail
    just audit-proofs
    just model-imports
    just closure-exclusion
    just helper-resolver
    python3 scripts/check_helper_tables.py --self-test
    just --no-deps instruction-agreement
    just axiom-paths
    just instruction-axiom-paths
    just build-linked
    just corrupt-linked
    { cat scripts/LinkedBytes.lean; printf '%s\n' '#eval linkedBytes [' \
        '"popcount", "{{linked}}/firmware-popcount.elf",' \
        '"popcount-swar", "{{linked}}/firmware-popcount-swar.elf",' \
        '"raw-vec", "{{firmware_release}}/examples/raw_vec",' \
        '"raw-vec-shim", "{{firmware_release}}/examples/raw_vec",' \
        '"sorted-map", "{{firmware_release}}/examples/raw_vec",' \
        '"popcount", "{{linked}}/emulator-popcount.elf",' \
        '"uncompressed", "{{linked}}/emulator-popcount.elf",' \
        '"popcount-swar", "{{linked}}/emulator-popcount-swar.elf",' \
        '"uncompressed", "{{linked}}/emulator-popcount-swar.elf",' \
        '"raw-vec", "{{emulator_release}}/examples/raw_vec",' \
        '"sorted-map", "{{emulator_release}}/examples/raw_vec",' \
        '"range-insert", "{{emulator_release}}/examples/raw_vec",' \
        '"reject-range-insert", "{{linked}}/negative/range-insert.elf",' \
        '"reject-range-insert", "{{linked}}/negative/range-insert-call.elf",' \
        '"reject-range-insert-callee", "{{emulator_release}}/examples/raw_vec",' \
        '"reject-range-insert-callee", "{{firmware_release}}/examples/raw_vec",' \
        '"reject-range-insert-helper", "{{linked}}/negative/range-insert-helper.elf",' \
        '"reject-range-insert-shim", "{{linked}}/negative/range-insert-shim.elf",' \
        '"uncompressed", "{{emulator_release}}/examples/raw_vec",' \
        '"reject-popcount", "{{linked}}/negative/popcount.elf",' \
        '"reject-popcount-swar", "{{linked}}/negative/popcount-swar.elf",' \
        '"reject-raw-vec", "{{linked}}/negative/raw-vec-u32.elf",' \
        '"reject-raw-vec", "{{linked}}/negative/raw-vec-pair.elf",' \
        '"reject-raw-vec", "{{linked}}/negative/raw-vec-u32-remove.elf",' \
        '"reject-raw-vec", "{{linked}}/negative/raw-vec-pair-remove.elf",' \
        '"reject-raw-vec-shim", "{{linked}}/negative/raw-vec-shim.elf",' \
        '"reject-sorted-map", "{{linked}}/negative/sorted-map-lower-bound.elf",' \
        '"reject-sorted-map", "{{linked}}/negative/sorted-map-upper-bound.elf",' \
        '"reject-sorted-map", "{{linked}}/negative/sorted-map-remove.elf",' \
        '"reject-sorted-map", "{{linked}}/negative/sorted-map-insert.elf",' \
        '"reject-uncompressed", "{{linked}}/negative/emulator-rvc.elf"' \
        ']'; } | lake env lean -DwarningAsError=true --stdin

# Check that the byte-memory models, which approved statements may use, import nothing machine-specific. Run after `build-proofs`.
model-imports:
    lake env lean -DwarningAsError=true scripts/ModelImports.lean

# Check that the starter's approval digest rejects closures that reach a helper certificate or a proof-only lemma library. Run after `build-proofs`.
closure-exclusion:
    scripts/check-closure-exclusion.sh

# Check that the helper resolver finds and checks the pinned memmove in a linked caller, and rejects six corrupted copies. Run after `build-proofs`.
helper-resolver:
    scripts/check-helper-resolver.sh {{linked}}/helpers

# Full acceptance only: build the exhaustive decoding regression, audit its
# axioms, and replay it through Lean's kernel. Not part of `prove`.
full-acceptance-decode:
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs FullAcceptance +FullAcceptance.SupportedDecode
    lake env lean --run scripts/AxiomAudit.lean FullAcceptance.SupportedDecode
    lake env lean --run scripts/KernelCheck.lean FullAcceptance.SupportedDecode

# Compare the drafter and Lean allowlist against the RV32IM decoder in LLVM.
instruction-agreement: build-proofs
    #!/usr/bin/env bash
    set -euo pipefail
    sysroot=$(rustc --print sysroot)
    host=$(rustc -vV | awk '/^host:/ { print $2 }')
    python3 scripts/check_instruction_agreement.py "$sysroot/lib/rustlib/$host/bin/llvm-objdump"

# Explain each axiom the verified routines' theorems reach, and fail unless the executed instructions reach only the expected ones.
# One process imports every module once and runs each `--module` check with its own flags.
axiom-paths:
    just axiom-paths-for \
        --module RawVec.Shim Riscfree.RawVec.rawVecU32InsertSailCorrect Riscfree.RawVec.callRawVecU32InsertSailCorrect {{ axiom-path-flags }} \
        --module RawVec.PairInsert Riscfree.RawVec.PairInsert.rawVecPairInsertSailCorrect {{ axiom-path-flags }} \
        --module RawVec.U32Remove Riscfree.RawVec.U32Remove.rawVecU32RemoveSailCorrect {{ axiom-path-flags }} \
        --module RawVec.PairRemove Riscfree.RawVec.PairRemove.rawVecPairRemoveSailCorrect {{ axiom-path-flags }} \
        --module SortedMap.Search.Correct Riscfree.SortedMap.Search.sortedMapSearchSailCorrect {{ axiom-path-flags }} \
        --module SortedMap.Remove Riscfree.SortedMap.Remove.sortedMapRemoveSailCorrect --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module SortedMap.Insert Riscfree.SortedMap.Insert.sortedMapInsertSailCorrect --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Empty Riscfree.RangeInsert.Empty.Premises.run {{ empty-range-axiom-path-flags }} \
        --module RangeInsert.Nonempty.Contained Riscfree.RangeInsert.Nonempty.ContainedPremises.run {{ axiom-path-flags }} \
        --module RangeInsert.DeleteExtra.Helper Riscfree.RangeInsert.DeleteExtra.Premises.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Nonempty.Extension.Run Riscfree.RangeInsert.Nonempty.ExtensionPrefix.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Nonempty.Fresh.Run Riscfree.RangeInsert.Nonempty.FreshPrefix.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Correct Riscfree.RangeInsert.Nonempty.Premises.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Theorem Riscfree.RangeInsert.Nonempty.InsertionPremises.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Bounded.Unified Riscfree.RangeInsert.Bounded.Unified.Premises.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }} \
        --module RangeInsert.Bounded.Theorem Riscfree.RangeInsert.Bounded.Unified.InsertionPremises.run --root LeanRV32D.Functions.execute_JAL {{ axiom-path-flags }}

# Check the reachable axioms of the new step theorems and their Sail executors.
instruction-axiom-paths:
    just axiom-paths-for \
        --module Riscfree.RV32.Instructions {{ prepend("Riscfree.RV32.Step.", "or ori sll srl sra srai slt slti blt bge mulh mulhsu mulhu div divu rem remu lb lbu lh lhu sb sh nop jalLink") }} \
        --block LeanRV32D.Functions.execute \
        {{ prepend("--root LeanRV32D.Functions.execute_", "RTYPE ITYPE SHIFTIOP BTYPE MUL DIV REM LOAD STORE JAL") }} \
        {{ prepend("--allow ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions") }} \
        --module Riscfree.RV32.Trap Riscfree.RV32.trapStops \
        --block LeanRV32D.Functions.execute \
        {{ prepend("--allow ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions") }}

axiom-path-flags := "--block LeanRV32D.Functions.execute " + \
    prepend("--root LeanRV32D.Functions.execute_", "LOAD STORE BTYPE ITYPE RTYPE SHIFTIOP JALR UTYPE") + " " + \
    prepend("--expect ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions")
empty-range-axiom-path-flags := "--block LeanRV32D.Functions.execute " + \
    prepend("--root LeanRV32D.Functions.execute_", "LOAD STORE BTYPE ITYPE JALR") + " " + \
    prepend("--expect ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions")

# The longest replay (about 145 s alone), which `kernel-check` starts first so that it does not
# start late and finish last. The rest follow alphabetically, so every module still
# replays exactly once; a module listed here that no longer exists fails its replay.
# The RangeInsert tables left this list when they moved to `decode_table_fast` (about 4 s each).
slowest-replays := "Riscfree.RV32.DecoderNormalForm"

# Build every firmware and QEMU ELF file that `prove` checks.
[private]
build-linked:
    mkdir -p {{linked}}
    cargo build --locked --release
    cp {{firmware_release}}/riscfree {{linked}}/firmware-popcount.elf
    cargo build --locked --release --features swar
    cp {{firmware_release}}/riscfree {{linked}}/firmware-popcount-swar.elf
    just build-raw-vec
    cd emulator && cargo build --locked --release
    cp {{emulator_release}}/riscfree-emulator {{linked}}/emulator-popcount.elf
    cd emulator && cargo build --locked --release --features swar
    cp {{emulator_release}}/riscfree-emulator {{linked}}/emulator-popcount-swar.elf
    just build-emulator-raw-vec

# Write corrupted copies of the linked ELF files, which `prove` requires the checker to reject.
[private]
corrupt-linked:
    mkdir -p {{linked}}/negative
    python3 scripts/corrupt_elf.py flip {{linked}}/firmware-popcount.elf popcount128 {{linked}}/negative/popcount.elf
    python3 scripts/corrupt_elf.py flip {{linked}}/emulator-popcount-swar.elf popcount128_swar {{linked}}/negative/popcount-swar.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec raw_vec_u32_insert {{linked}}/negative/raw-vec-u32.elf
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec raw_vec_pair_insert {{linked}}/negative/raw-vec-pair.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec raw_vec_u32_remove {{linked}}/negative/raw-vec-u32-remove.elf
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec raw_vec_pair_remove {{linked}}/negative/raw-vec-pair-remove.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec call_raw_vec_u32_insert {{linked}}/negative/raw-vec-shim.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec sorted_map_lower_bound {{linked}}/negative/sorted-map-lower-bound.elf
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec sorted_map_upper_bound {{linked}}/negative/sorted-map-upper-bound.elf
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec sorted_map_remove {{linked}}/negative/sorted-map-remove.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec sorted_map_insert {{linked}}/negative/sorted-map-insert.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec range_insert_u32 {{linked}}/negative/range-insert.elf
    python3 scripts/corrupt_elf.py flip-at {{emulator_release}}/examples/raw_vec range_insert_u32 0x53 {{linked}}/negative/range-insert-call.elf
    python3 scripts/corrupt_elf.py flip {{firmware_release}}/examples/raw_vec call_range_insert_u32 {{linked}}/negative/range-insert-shim.elf
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec _RINvNtCs4XsMGQeBKf4_12range_insert22range_insert_algorithm12delete_extramNtB4_5ErrorNtB4_10BoundedMapNtB4_11BoundedKeysNCNvB4_16range_insert_u320EB4_ {{linked}}/negative/range-insert-helper.elf
    python3 scripts/corrupt_elf.py rvc {{emulator_release}}/examples/raw_vec {{linked}}/negative/emulator-rvc.elf

# The shared cases assert OOM returns and exercise exact-fit and zero capacities.
test-range-insert-exhaustion: emulate-raw-vec

# Write the standalone starter project to `dir` from committed files (see scripts/export_starter.py).
export-starter dir:
    python3 scripts/export_starter.py "{{dir}}"

# Export the starter with a routine's proof removed, for the fresh-agent
# experiment: the copy has no Git history, so the proof cannot be recovered from it.
export-starter-unproved dir symbol="popcount128":
    #!/usr/bin/env bash
    set -euo pipefail
    python3 scripts/export_starter.py "{{dir}}"
    cd "{{dir}}" || exit 1
    python3 infrastructure/scripts/reset_proof.py --force "{{symbol}}"
    if grep -rqI "SailCorrect" proof; then
        echo "export-starter-unproved: a proof remains in {{dir}}" >&2
        exit 1
    fi

# Write one variant (proof-free or solved) of a starter experiment to `dir`
# (see starter-experiments/README.md).
export-experiment name variant dir:
    python3 scripts/export_starter.py --experiment "{{name}}" --variant "{{variant}}" "{{dir}}"

# Package an experiment variant in `dir` as a one-commit Git repository and the
# bundle that a starter release publishes.
package-experiment name variant dir:
    python3 scripts/package_experiment.py "{{name}}" "{{variant}}" "{{dir}}"

# Package every cataloged proof-free experiment for a starter release: bundles
# whose commits match the catalog, and SHA256SUMS, in the empty directory `dir`.
package-release-experiments dir:
    python3 scripts/package_experiment.py --release "{{dir}}"

# Package both proof-free and solved variants for every current-version
# experiment for internal/CI regression checks (never publish this output).
package-ci-experiments dir:
    python3 scripts/package_experiment.py --ci "{{dir}}"

# Check every bundle in a release directory in disposable volumes on a local
# image: proof-free variants verify only as unproved, solved ones reach their verdict.
check-release-experiments dir image verdicts="":
    bash scripts/check-experiment-packages.sh "{{dir}}" "{{image}}" {{verdicts}}

# Print the committed experiments' verdicts as JSON, for checking bundles on a
# host without riscfree's history. Never publish this output.
experiment-verdicts:
    @git ls-tree -r --name-only HEAD starter-experiments | grep '/experiment.json$' | \
        python3 -c 'import json, subprocess, sys; print(json.dumps({path.split("/")[1]: json.loads(subprocess.check_output(["git", "show", "HEAD:" + path.strip()]))["verdict"] for path in sys.stdin}, indent=2, sort_keys=True))'

# Test experiment generation, leak checks, and reproducible packaging.
test-experiment-packages:
    python3 scripts/test_experiment_packages.py

# Local container development with WSL Containers (`wslc.exe`, run through
# Windows interop). Local images are named `riscfree-starter-local:<tag>`, never
# the published `ghcr.io/carlkcarlk/riscfree-starter`. See AGENTS.md.
wslc := "/mnt/c/Program Files/WSL/wslc.exe"
local-images := env("HOME") / ".cache/riscfree-starter/local"

# Layer the current startup script and experiment catalog onto a downloaded
# image, in seconds.
[doc("Layer the current startup script and experiment catalog onto an image (local, seconds)")]
starter-image-patch tag="patch" base="ghcr.io/carlkcarlk/riscfree-starter:dev-amd64" bundles="":
    #!/usr/bin/env bash
    set -euo pipefail
    context="{{local-images}}/patch-context"
    rm -rf "$context" && mkdir -p "$context"
    just export-starter-repository "{{local-images}}/export"
    cp "{{local-images}}"/export/infrastructure/container/{riscfree-prepare,prompt.sh} \
        "{{local-images}}"/export/infrastructure/experiments.json \
        "{{local-images}}"/export/infrastructure/scripts/select_experiment.py "$context/"
    printf '%s\n' "FROM {{base}}" "USER root" \
        "COPY --chmod=755 riscfree-prepare /usr/local/bin/riscfree-prepare" \
        "COPY experiments.json /opt/riscfree-starter/experiments.json" \
        "COPY --chmod=755 select_experiment.py /usr/local/bin/riscfree-experiment" \
        "COPY prompt.sh /etc/riscfree-prompt.sh" \
        "RUN grep -q riscfree-prompt /etc/bash.bashrc || echo '. /etc/riscfree-prompt.sh' >> /etc/bash.bashrc" \
        "RUN mkdir -p /workspace && chown ubuntu:ubuntu /workspace" "USER ubuntu" \
        > "$context/Dockerfile"
    # Optionally add proof-free experiment bundles (never solved ones) for offline use.
    if [[ -n "{{bundles}}" ]]; then
        mkdir "$context/experiments"
        cp "{{bundles}}"/*-proof-free-*.bundle "$context/experiments/"
        printf '%s\n' "USER root" "COPY experiments /opt/riscfree-starter/experiments" \
            "RUN chmod 755 /opt/riscfree-starter/experiments && chmod 644 /opt/riscfree-starter/experiments/*" "USER ubuntu" >> "$context/Dockerfile"
    fi
    start=$(date +%s)
    "{{wslc}}" build -t "riscfree-starter-local:{{tag}}" "$(wslpath -w "$context")"
    echo "starter-image-patch: riscfree-starter-local:{{tag}} in $(( $(date +%s) - start )) s"

# Build a local image from the current starter export; WSL Containers' build
# cache makes rebuilds of a changed final stage take seconds.
[doc("Build a local starter image with WSL Containers")]
starter-image-build tag="full":
    #!/usr/bin/env bash
    set -euo pipefail
    export="{{local-images}}/export"
    just export-starter-repository "$export"
    start=$(date +%s)
    "{{wslc}}" build -t "riscfree-starter-local:{{tag}}" \
        -f "$(wslpath -w "$export/infrastructure/container/Dockerfile")" "$(wslpath -w "$export")"
    echo "starter-image-build: riscfree-starter-local:{{tag}} in $(( $(date +%s) - start )) s"

# Run the starter's acceptance tests against a local image with WSL Containers.
[doc("Test a local image as WSL Containers readers use it: clone into a volume, verify")]
starter-image-test tag="full":
    #!/usr/bin/env bash
    set -euo pipefail
    export="{{local-images}}/export"
    just export-starter-repository "$export"
    image="riscfree-starter-local:{{tag}}"
    export RISCFREE_WSLC="{{wslc}}"
    starter/infrastructure/container/wslc.sh test-volume "$export" "$image" bash -ec '
        start=$(date +%s)
        just verify
        echo "starter-image-test: first just verify after cache seeding in $(( $(date +%s) - start )) s"
        start=$(date +%s)
        just verify > /dev/null
        echo "starter-image-test: second just verify in $(( $(date +%s) - start )) s"
    '

# Export the starter into `dir` and commit it there as a one-commit Git
# repository (replacing an earlier one), as the acceptance tests need.
[private]
export-starter-repository dir:
    #!/usr/bin/env bash
    set -euo pipefail
    rm -rf "{{dir}}"
    python3 scripts/export_starter.py "{{dir}}" > /dev/null
    git -C "{{dir}}" init -q -b main
    git -C "{{dir}}" add -A
    git -C "{{dir}}" -c user.name=export -c user.email=export@localhost commit -q -m "Starter export"

# Export the starter twice into fresh directories and require identical trees.
check-starter-export:
    #!/usr/bin/env bash
    set -euo pipefail
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    python3 scripts/export_starter.py "$scratch/first"
    python3 scripts/export_starter.py "$scratch/second"
    diff -r "$scratch/first" "$scratch/second"
    echo "check-starter-export: two exports are identical"

# Run hosted checks locally with reusable caches, or build and test a local image.
[doc("Run local verification, fresh-clone checks, image acceptance, or a detached reader container")]
[positional-arguments]
local-ci *args:
    @python3 scripts/ci/local.py "$@"

# Send a committed Git revision to the laptop and stream its local CI results.
[positional-arguments]
laptop-ci *args:
    @python3 -B scripts/ci/remote.py "$@"

[doc("Run the independent checker regressions in an exported starter")]
starter-checker-regressions dir:
    #!/usr/bin/env bash
    set -euo pipefail
    scripts="$PWD/scripts"
    cd -- {{quote(dir)}}
    bash "$scripts/test_routine_jobs.sh"
    python3 -B "$scripts/test_source_elaborators.py"
    python3 -B "$scripts/test_review_changes.py"
    just build-proofs
    bash "$scripts/test_kernel_check.sh"
    bash "$scripts/test_composition_approval.sh"
