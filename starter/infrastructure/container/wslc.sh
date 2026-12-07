#!/usr/bin/env bash
# Run WSL Containers from Linux, and label containers started by a remote CI run.
#
# Network policy: preparation and test containers run with `--network none`.
# Only `start-reader` gives a container a network. It starts the long-lived
# interactive reader container detached on the bridge network, because an AI
# coding agent inside needs to authenticate. A container's network cannot be
# changed after it is created, so the reader container must start bridged.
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
    "$0" run --rm --pull never --network none -v "$volume:/workspace" -w /workspace/riscfree-starter "$image" "$@"
    "$0" volume rm "$volume"
    trap - EXIT
elif [[ ${1:-} == clone-volume ]]; then
    shift
    source=$1 volume=$2 image=$3 owner=$4
    # Stream Git objects into the volume. Windows SSH sessions cannot reliably
    # open a WSL UNC path. The clone gets a fresh working tree and permissions.
    git -C "$source" bundle create - --all |
        "$0" run --rm --pull never --network none -i --user root --entrypoint sh -v "$volume:/workspace" "$image" -ec '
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
elif [[ ${1:-} == start-reader ]]; then
    shift
    if (( $# != 2 )); then
        echo "usage: wslc.sh start-reader <name> <image>" >&2
        exit 2
    fi
    name=$1 image=$2
    # The reader keeps its checkout in volume <name> and its home, including
    # agent sign-ins, in volume <name>-home. Reusing a name resumes both.
    image_id=$("$wslc" image inspect --format json "$image" | tr -d '\r' |
        python3 -c 'import json, sys; print(json.load(sys.stdin)[0]["Id"])')
    if existing=$("$wslc" container inspect "$name" 2>/dev/null | tr -d '\r'); then
        running=$(python3 -c '
import json, sys
container = json.loads(sys.argv[1])[0]
name, image_id = sys.argv[2:]
if container["HostConfig"]["NetworkMode"] != "bridge":
    sys.exit(f"Reader container {name} is not on the bridge network; "
             "remove it or choose a new name")
actual = container["Image"]
if actual != image_id:
    sys.exit(f"Reader container {name} uses image {actual}, not {image_id}; "
             "remove it or choose a new name")
print("true" if container["State"]["Running"] else "false")
' "$existing" "$name" "$image_id")
        if [[ $running != true ]]; then
            "$wslc" start "$name" >/dev/null
        fi
    else
        "$wslc" run -d --pull never --network bridge --name "$name" \
            -v "$name:/workspace" -v "$name-home:/home/ubuntu" \
            -w /workspace/riscfree-starter "$image" sleep infinity >/dev/null
    fi
    echo "Reader container $name is running. Attach with: wslc exec -it $name bash"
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
