#!/usr/bin/env bash
# Build a locally tagged desktop alpha as a thin layer on a compatible image.
#
# Usage: scripts/build-alpha-layer.sh <base image> <output directory>
#
# Run from a clean checkout of the committed source revision. The script
# exports the starter as a one-commit repository, packages every experiment
# variant (checking the catalog's commit IDs), and builds
# riscfree-starter-local:alpha-cargo-<short revision> FROM <base image>,
# adding only the regenerated experiment catalog and proof-free bundles. The
# base image's prebuilt Lean libraries seed each new checkout, and Lake
# rebuilds only the modules the export changed. Use a base image whose Lean
# and Rust pins, Lake manifest, and container tooling match the export.
#
# It writes <output directory>/identity in the five-line form that
# scripts/start-reader-alpha.sh reads. Smoke-test the alpha in a disposable
# volume before handing it over.
set -euo pipefail

if [[ $# != 2 ]]; then
    printf 'Usage: %s <base image> <output directory>\n' "$0" >&2
    exit 2
fi
base_image=$1
output=$(realpath -m -- "$2")
repository=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repository" || exit 1
if [[ -n $(git status --porcelain) ]]; then
    echo "build-alpha-layer: commit the source first" >&2
    exit 1
fi
if [[ -e $output ]]; then
    echo "build-alpha-layer: $output already exists" >&2
    exit 1
fi
revision=$(git rev-parse HEAD)
tag="riscfree-starter-local:alpha-cargo-${revision:0:7}"
wslc=${RISCFREE_WSLC:-'/mnt/c/Program Files/WSL/wslc.exe'}

mkdir -p "$output/context/experiments"
just export-starter-repository "$output/export"
python3 -B scripts/package_experiment.py --release "$output/packages" > "$output/packages.log"
cp "$output/export/infrastructure/experiments.json" "$output/context/"
cp "$output/packages/"*-proof-free-*.bundle "$output/context/experiments/"
export_revision=$(git -C "$output/export" rev-parse HEAD)
cat > "$output/context/Dockerfile" <<EOF
FROM $base_image
USER root
COPY --chmod=644 experiments.json /opt/riscfree-starter/experiments.json
COPY experiments /opt/riscfree-starter/experiments
RUN chmod 755 /opt/riscfree-starter/experiments && chmod 644 /opt/riscfree-starter/experiments/*
LABEL org.opencontainers.image.revision="$revision" org.riscfree.starter.export="$export_revision"
USER ubuntu
EOF
"$wslc" build -t "$tag" -f "$(wslpath -w "$output/context/Dockerfile")" "$(wslpath -w "$output/context")" |
    tr -d '\r' > "$output/build.log"
image_id=$("$wslc" image inspect --format json "$tag" | tr -d '\r' |
    python3 -c 'import json, sys; print(json.load(sys.stdin)[0]["Id"])')
printf '%s\n' "$revision" "$export_revision" "$tag" "$image_id" "$output/export" > "$output/identity"
printf 'Built %s (%s) from source %s and export %s.\n' "$tag" "$image_id" "$revision" "$export_revision"
printf 'Start a reader with: bash scripts/start-reader-alpha.sh %s <prefix> <trial>\n' "$output/identity"
