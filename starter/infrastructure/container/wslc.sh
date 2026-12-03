#!/usr/bin/env bash
# Run WSL Containers from Linux, and label containers started by a remote CI run.
set -euo pipefail

wslc=${RISCFREE_WSLC:-wslc.exe}
if [[ ${1:-} == clone-volume ]]; then
    shift
    source=$1 volume=$2 image=$3 owner=$4
    # Stream Git objects into the volume. Windows SSH sessions cannot reliably
    # open a WSL UNC path. The clone gets a fresh working tree and permissions.
    git -C "$source" bundle create - --all |
        "$0" run --rm --pull never -i --user root --entrypoint sh -v "$volume:/workspace" "$image" -ec '
            if [ -d /workspace/riscfree-starter/.git ]; then
                cat >/dev/null
                exit 0
            fi
            staging=$(mktemp -d /workspace/.clone.XXXXXXXX)
            trap "rm -rf -- \"$staging\"" EXIT
            cat > "$staging/export.bundle"
            git clone -q "$staging/export.bundle" "$staging/checkout"
            chown -R "$1" "$staging/checkout"
            mv -T "$staging/checkout" /workspace/riscfree-starter
        ' sh "$owner"
elif [[ ${1:-} == run ]]; then
    shift
    options=()
    if [[ -n ${RISCFREE_CI_RUN_ID:-} ]]; then
        options+=(--label "org.riscfree.ci.run=$RISCFREE_CI_RUN_ID")
    fi
    if [[ -n ${RISCFREE_CI_CONTAINER_CPUS:-} ]]; then
        options+=(--cpus "$RISCFREE_CI_CONTAINER_CPUS")
    fi
    exec "$wslc" run "${options[@]}" "$@"
else
    exec "$wslc" "$@"
fi
