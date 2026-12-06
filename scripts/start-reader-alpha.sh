#!/usr/bin/env bash
# Start a fresh, isolated reader trial from a locally tagged reader alpha.
#
# Usage: scripts/start-reader-alpha.sh <identity file> <container prefix> <fresh trial name>
#
# The identity file has five lines: the source revision, the one-commit
# reader checkout revision, the local image tag, the image ID, and the
# checkout path. The trial gets new workspace and home volumes named
# <prefix>-<trial> and <prefix>-<trial>-home. Preparation runs without a
# network; the interactive container starts detached on the bridge network
# through `wslc.sh start-reader`, as the network policy in that file requires.
set -euo pipefail

if [[ $# != 3 || ! $2 =~ ^[a-z0-9][a-z0-9-]{0,39}$ || ! $3 =~ ^[a-z0-9][a-z0-9-]{0,29}$ ]]; then
    printf 'Usage: %s <identity file> <container prefix> <fresh trial name>\n' "$0" >&2
    exit 2
fi
identity_file=$1 prefix=$2 trial=$3
mapfile -t identity < "$identity_file"
if [[ ${#identity[@]} != 5 ]]; then
    printf '%s must have five lines\n' "$identity_file" >&2
    exit 1
fi
revision=${identity[1]}
image=${identity[2]}
image_id=${identity[3]}
checkout=${identity[4]}
export RISCFREE_WSLC=${RISCFREE_WSLC:-'/mnt/c/Program Files/WSL/wslc.exe'}
wslc="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)/starter/infrastructure/container/wslc.sh"

actual=$("$wslc" image inspect --format json "$image" | tr -d '\r' |
    python3 -c 'import json, sys; print(json.load(sys.stdin)[0]["Id"])')
if [[ $actual != "$image_id" ]]; then
    printf 'Image %s is %s, not %s\n' "$image" "$actual" "$image_id" >&2
    exit 1
fi
if [[ $(git -C "$checkout" rev-parse HEAD) != "$revision" ||
      $(git -C "$checkout" rev-list --all --count) != 1 ||
      -n $(git -C "$checkout" remote) ]]; then
    printf '%s must be the one-commit checkout %s with no remotes\n' "$checkout" "$revision" >&2
    exit 1
fi

name="$prefix-$trial"
if "$wslc" container inspect "$name" >/dev/null 2>&1; then
    printf 'Container %s already exists. Choose a fresh trial name.\n' "$name" >&2
    exit 1
fi
for volume in "$name" "$name-home"; do
    if "$wslc" volume inspect "$volume" >/dev/null 2>&1; then
        printf 'Trial volume %s already exists. Choose a fresh trial name.\n' "$volume" >&2
        exit 1
    fi
done

"$wslc" clone-volume "$checkout" "$name" "$image" 1000:1000
# The clone's origin points at the maintainer's checkout; the reader gets none.
"$wslc" run --rm --pull never --network none --entrypoint sh \
    -v "$name:/workspace" -w /workspace/riscfree-starter "$image" -ec '
      test "$(git rev-parse HEAD)" = "$1"
      git remote remove origin
      test -z "$(git remote)"
    ' sh "$revision"
"$wslc" start-reader "$name" "$image"
printf 'Open /workspace/riscfree-starter/README.md in %s.\n' "$name"
