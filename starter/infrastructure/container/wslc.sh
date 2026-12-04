#!/usr/bin/env bash
# Run WSL Containers from Linux, and label containers started by a remote CI run.
set -euo pipefail

wslc=${RISCFREE_WSLC:-wslc.exe}
if [[ ${1:-} == test-volume ]]; then
    shift
    if (( $# < 3 )); then
        echo "usage: wslc.sh test-volume <export> <image> <command> [arguments...]" >&2
        exit 2
    fi
    source=$1 image=$2
    shift 2
    volume="riscfree-test-$(cat /proc/sys/kernel/random/uuid)"
    echo "Disposable test volume: $volume"
    # Following a failed validation, the named volume can be inspected.
    trap 'echo "Test did not finish successfully; check volume $volume" >&2' EXIT
    "$0" clone-volume "$source" "$volume" "$image" "1000:1000"
    "$0" run --rm --pull never -v "$volume:/workspace" -w /workspace/riscfree-starter "$image" "$@"
    "$0" volume rm "$volume"
    trap - EXIT
elif [[ ${1:-} == clone-volume ]]; then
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
