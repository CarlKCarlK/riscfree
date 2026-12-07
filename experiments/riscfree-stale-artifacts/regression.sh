#!/usr/bin/env bash
# Run from riscfree with its warm Lake cache and a disposable, seeded starter export.
set -euo pipefail

root=$PWD
starter=$(realpath -- "${1:?pass a disposable exported starter directory}")
logs=$(realpath -m -- "${2:?pass a new log directory}")
fixed_patch=${3:-scripts/fixtures/starter-popcount128-fixed-constants.patch}
test -f "$starter/infrastructure/RISCFREE_EXPORT.toml"
mkdir -- "$logs"
export LEAN_NUM_THREADS=4 CARGO_BUILD_JOBS=4

expect_build_failure() {
    local name=$1 diagnostic=$2
    shift 2
    if "$@" > "$logs/$name.log" 2>&1; then
        printf 'Unexpected success: %s\n' "$name" >&2
        exit 1
    fi
    if ! grep -Fq -- "$diagnostic" "$logs/$name.log"; then
        cat "$logs/$name.log" >&2
        exit 1
    fi
    if grep -Eq '^(replaying |axiom audit:|PASS +Declaration axiom audit|PASS +Linked-byte verification)' "$logs/$name.log"; then
        printf 'Checker ran after the failed build: %s\n' "$name" >&2
        exit 1
    fi
    printf 'Rejected at build: %s\n' "$name"
}

assert_starter_skipped_checks() {
    local report=$1 stages
    grep -Eq '^FAIL +Lean proof build' "$report"
    stages=$(sed -n 's/^verify: FAIL .* Logs: //p' "$report")
    test -d "$stages"
    test ! -e "$stages/axiom-audit.log"
    test ! -e "$stages/routine-checks.log"
    test ! -e "$stages/axiom-paths.log"
}

check_proof() (
    local project=$1 label=$2 scripts=$3
    cd -- "$project" || exit 1
    local module=Riscfree.RV32.StaleArtifactRegression
    local proof=proof/Riscfree/RV32/StaleArtifactRegression.lean
    local artifact=.lake/build/lib/lean/Riscfree/RV32/StaleArtifactRegression.olean
    local diagnostic=staleArtifactRegressionMissingProof
    (set -o noclobber; printf 'theorem staleArtifactRegression : True := True.intro\n' > "$proof")
    trap 'rm -- "$proof"' EXIT
    lake build --rehash "+$module" > "$logs/$label-cache.log" 2>&1
    cp -p -- "$proof" "$logs/$label-good.lean"
    # Restore the successful artifact and its trace from a saved Lake build.
    sha256sum "$artifact" > "$logs/$label-artifact.sha256"
    tar --create --file "$logs/$label-lake.tar" "$artifact" "${artifact%.olean}.trace"
    printf 'theorem staleArtifactRegression : True := %s\n' "$diagnostic" > "$proof"
    # Model a restored cache with a source timestamp that has not advanced.
    touch -r "$logs/$label-good.lean" "$proof"
    tar --extract --file "$logs/$label-lake.tar"
    expect_build_failure "$label-kernel" "$diagnostic" just kernel-check 4
    # The failed build left an older artifact that the raw checker still accepts.
    sha256sum --check "$logs/$label-artifact.sha256"
    lake env lean --run "$scripts/KernelCheck.lean" "$module" > "$logs/$label-raw-kernel.log" 2>&1
    expect_build_failure "$label-audit" "$diagnostic" just axiom-audit
    if [[ "$label" == starter ]]; then
        expect_build_failure "$label-verify" "$diagnostic" just verify
        assert_starter_skipped_checks "$logs/$label-verify.log"
    else
        # The source repository's complete suite is `just prove`.
        expect_build_failure "$label-prove" "$diagnostic" just prove
    fi
)

check_proof "$root" root scripts
check_proof "$starter" starter infrastructure/scripts

(
    module=FullAcceptance.StaleArtifactRegression
    proof=acceptance/FullAcceptance/StaleArtifactRegression.lean
    diagnostic=staleArtifactOutsideTargetMissingProof
    (set -o noclobber; printf 'theorem staleArtifactOutsideTarget : True := True.intro\n' > "$proof")
    trap 'rm -- "$proof"' EXIT
    lake build --rehash "+$module" > "$logs/outside-cache.log" 2>&1
    printf 'theorem staleArtifactOutsideTarget : True := %s\n' "$diagnostic" > "$proof"
    lake build --rehash > "$logs/outside-default-build.log" 2>&1
    lake env lean --run scripts/AxiomPaths.lean --module "$module" staleArtifactOutsideTarget \
        > "$logs/outside-raw-paths.log" 2>&1
    expect_build_failure outside-axiom-paths "$diagnostic" \
        just axiom-paths-for --module "$module" staleArtifactOutsideTarget
)

# Exercise the positive stage of the existing fixed-constants regression with
# an intentionally broken copy of its patch. The original fixture is unchanged.
mkdir -p -- "$logs/fixed/fixtures"
cp -- scripts/starter-fixed-regressions.sh "$logs/fixed/"
diagnostic=staleArtifactFixedConstantsMissingProof
sed "s/^+  exact Step\.lui fetched decoded (by decide) (by advance \[viewPc, atPC\])$/+  exact $diagnostic/" \
    "$fixed_patch" > "$logs/fixed/fixtures/starter-popcount128-fixed-constants.patch"
expect_build_failure starter-fixed-constants "$diagnostic" \
    bash "$logs/fixed/starter-fixed-regressions.sh" "$starter" "$logs/fixed-run"
(
    cd -- "$starter" || exit 1
    assert_starter_skipped_checks "$logs/starter-fixed-constants.log"
)
