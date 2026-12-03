emulator_release := "emulator/target/riscv32im-unknown-none-elf/release"
firmware_release := "target/riscv32imc-unknown-none-elf/release"
# The popcount variants share one output path, so each build is copied here.
linked := "target/linked"

# Flash and monitor one popcount routine: `just run` (bit loop) or `just run swar`.
run algorithm="loop":
    cargo run --locked --release {{ if algorithm == "loop" { "" } else if algorithm == "swar" { "--features swar" } else { error("algorithm must be loop or swar") } }}

# Build, flash, and monitor the Seeed Studio XIAO ESP32-C3 blinky template.
run-blinky:
    just --justfile templates/xiao-esp32c3-blinky/justfile run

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

# Flash the checked demo and print its USB serial test results.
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
    just fetch-proof-deps
    python3 scripts/check_proof_sources.py
    just build-proofs
    dependency_modules=$(python3 scripts/check_proof_sources.py --dependency-modules)
    # Lean module names are whitespace-free. Pass them as separate arguments.
    mapfile -t dependency_modules < <(printf '%s' "$dependency_modules")
    lake env lean --run scripts/AxiomAudit.lean "${dependency_modules[@]}"
    just axiom-paths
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

# Explain each axiom the verified routines' theorems reach, and fail unless the executed instructions reach only the expected ones.
# One process imports every module once and runs each `--module` check with its own flags.
axiom-paths:
    lake env lean --run scripts/AxiomPaths.lean \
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

axiom-path-flags := "--block LeanRV32D.Functions.execute " + \
    prepend("--root LeanRV32D.Functions.execute_", "LOAD STORE BTYPE ITYPE RTYPE SHIFTIOP JALR UTYPE") + " " + \
    prepend("--expect ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions")
empty-range-axiom-path-flags := "--block LeanRV32D.Functions.execute " + \
    prepend("--root LeanRV32D.Functions.execute_", "LOAD STORE BTYPE ITYPE JALR") + " " + \
    prepend("--expect ", "propext Quot.sound Classical.choice load_reservation match_reservation plat_term_write sys_enable_experimental_extensions")

# Optional: replay every proof module through Lean's kernel with leanchecker's replay. Not part of `prove`.
# Each replay reports 6–7 GB resident, but that is mostly the memory-mapped Sail `.olean` files, which
# all jobs share. With 16 jobs, physical memory in use peaked 17 GiB above idle, with no swapping.
# 16 jobs was the fastest of 12, 16, 24, and 32 (docs/build-performance.md).
kernel-check jobs="16":
    #!/usr/bin/env bash
    set -euo pipefail
    just build-proofs
    dependency_modules=$(python3 scripts/check_proof_sources.py --dependency-modules)
    { printf '%s\n' {{ slowest-replays }}; \
        { find proof -name '*.lean' | sed -e 's|^proof/||' -e 's|\.lean$||' -e 's|/|.|g'; \
        printf '%s\n' "$dependency_modules"; } | sort | \
        grep -vxF -e '' {{ prepend("-e ", slowest-replays) }}; } | \
        xargs -P {{ jobs }} -I {} sh -c '/usr/bin/time -f "replayed $1 in %e s, peak %M KB" lake env lean --run scripts/KernelCheck.lean "$1" > /dev/null' sh {}

# The longest replays (about 210, 180, and 150 s with 16 jobs), which `kernel-check` starts first so that none of
# them starts late and finishes last. The rest follow alphabetically, so every module still
# replays exactly once; a module listed here that no longer exists fails its replay.
slowest-replays := "Riscfree.RV32.DecoderNormalForm RangeInsert.DeleteTable RangeInsert.InsertTable RangeInsert.Bounded.DeleteTable RangeInsert.Bounded.InsertTable"

# Fetch the locked sources before restoring artifacts or scanning proof sources.
[private]
fetch-proof-deps:
    #!/usr/bin/env bash
    set -euo pipefail
    if diagnostics=$(lake --no-ansi env true 2>&1); then
        if [[ -n "$diagnostics" ]]; then
            printf '%s\n' "$diagnostics" >&2
        fi
        # The pinned Lake can warn and exit successfully using the old lockfile.
        [[ "$diagnostics" != *"warning: manifest out of date:"* ]]
    else
        printf '%s\n' "$diagnostics" >&2
        exit 1
    fi

# Fetch Mathlib's official artifacts when needed, then build the project proofs.
[private]
build-proofs:
    #!/usr/bin/env bash
    set -euo pipefail
    mathlib_ready() { lake -q build --rehash --no-build +Mathlib > /dev/null 2>&1; }
    if ! mathlib_ready; then
        # Individual downloads can fail transiently, and the cache client can report
        # success with files missing. Each retry fetches only the missing files.
        for attempt in 1 2 3; do
            # The pinned cache client predates the current official endpoint.
            if MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}" lake exe cache get Mathlib && mathlib_ready; then
                break
            fi
            echo "Mathlib cache download or completeness check failed (attempt $attempt)" >&2
            if [[ "$attempt" == 3 ]]; then
                lake -q build --rehash --no-build +Mathlib
                exit 1
            fi
        done
    fi
    lake build --rehash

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
    python3 scripts/corrupt_elf.py flip {{emulator_release}}/examples/raw_vec _RINvNtCshXAqeJ8rBSP_12range_insert22range_insert_algorithm12delete_extramNtB4_5ErrorNtB4_10BoundedMapNtB4_11BoundedKeysNCNvB4_16range_insert_u320EB4_ {{linked}}/negative/range-insert-helper.elf
    python3 scripts/corrupt_elf.py rvc {{emulator_release}}/examples/raw_vec {{linked}}/negative/emulator-rvc.elf

# The shared cases assert OOM returns and exercise exact-fit and zero capacities.
test-range-insert-exhaustion: emulate-raw-vec
