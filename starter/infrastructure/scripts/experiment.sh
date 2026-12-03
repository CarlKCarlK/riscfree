#!/usr/bin/env bash
# Usage: experiment.sh mark-baseline | reset [discard]
#
# `mark-baseline` records the current, verified commit as the Git tag
# `experiment-baseline`. `reset` archives everything that differs from that
# baseline as the local ref `refs/experiments/<time>`, then restores the
# baseline: the Rust code, proofs, instruction tables, statements, approvals,
# and verification infrastructure. It removes files the experiment added.
# `reset discard` restores the baseline without archiving anything.
#
# The archive is a ref outside `refs/heads` and `refs/tags`, so `git push`,
# `git push --all`, and `git push --tags` never send it. It holds no Git-ignored
# files and no untracked hidden file or directory at the top of the checkout
# (editor and agent settings, `.env` files), which can hold credentials.
#
# Both commands are for people, not coding agents. They refuse without an
# interactive terminal and ask the person to type a confirmation word. Like
# `approve-statement`, this protects against accidents; it is not a security
# boundary.
#
# What stays: Git-ignored build output (`.lake`, `target/`), so Lake and Cargo
# rebuild only what differs from the baseline; hidden files and directories at
# the top of the checkout that Git does not track, such as `.vscode/` and coding
# agents' project settings; and the working copy of `.devcontainer/`. Nothing outside the checkout is touched, so the home
# directory (VS Code extensions, agent sign-ins, and conversation history) and
# the container itself are unchanged. No network access is needed.
set -euo pipefail

tag=experiment-baseline
# A tracked directory whose working copy `reset` keeps.
keep_tracked=(.devcontainer)

usage="Usage: experiment.sh mark-baseline | reset [discard]"
command=${1:?$usage}
mode=${2:-archive}
case "$command:$mode" in
    reset:archive | reset:discard) name=reset-experiment ;;
    mark-baseline:archive) name=$command ;;
    *) echo "$usage" >&2; exit 2 ;;
esac
cd "$(git rev-parse --show-toplevel)" || exit 1

# Refuse at once without an interactive terminal: coding agents usually run
# commands without one.
if [[ ! -t 0 || ! -t 1 ]]; then
    echo "$name: run this yourself, in a terminal; coding agents must not run it" >&2
    exit 1
fi

# Untracked hidden files and directories at the top of the checkout (editor and
# agent settings, which can hold credentials): `reset` neither archives nor
# removes them.
mapfile -t keep_untracked < <(git ls-files --others --directory --exclude-standard | grep -x '\.[^/]*/\?' || true)
kept=("${keep_untracked[@]%/}" "${keep_tracked[@]}")

# Every path except the directories that `reset` keeps.
outside_kept=(.)
for directory in "${kept[@]}"; do outside_kept+=(":(exclude)$directory"); done

# Changes outside the directories that `reset` keeps.
changes() {
    git status --porcelain -- "${outside_kept[@]}"
}

confirm() {
    local word=$1 prompt=$2 answer
    read -r -p "$prompt Type $word to continue: " answer
    if [[ "$answer" != "$word" ]]; then
        echo "$name: cancelled; nothing changed" >&2
        exit 1
    fi
}

# Use the experiment tag or the release tag named by VERSION.
baseline() {
    local version
    if git rev-parse -q --verify "refs/tags/$tag^{commit}"; then
        return
    fi
    if [[ -f VERSION ]] && version=$(<VERSION) &&
        [[ "$version" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] &&
        git rev-parse -q --verify "refs/tags/v$version^{commit}"; then
        return
    fi
    echo "$name: no baseline. In a clean checkout of the installed starter, run just mark-baseline" >&2
    exit 1
}

# Commit the working tree (tracked and untracked files, but not ignored files
# or the kept untracked hidden ones) on top of HEAD without touching the
# index, and print the commit.
snapshot() {
    local index tree
    index=$(mktemp)
    trap 'rm -f "$index"' RETURN
    GIT_INDEX_FILE=$index git read-tree HEAD
    local -a pathspec=(.)
    local directory
    for directory in "${keep_untracked[@]%/}"; do pathspec+=(":(exclude)$directory"); done
    GIT_INDEX_FILE=$index git add -A -- "${pathspec[@]}"
    tree=$(GIT_INDEX_FILE=$index git write-tree)
    # A fresh container may have no Git identity. Supply one only for this commit.
    git -c user.name="$(git config user.name || echo riscfree experiment)" \
        -c user.email="$(git config user.email || echo experiment@localhost)" \
        commit-tree "$tree" -p HEAD -m "Experiment archived by just reset-experiment"
}

case "$command" in
mark-baseline)
    if [[ -n "$(changes)" ]]; then
        echo "mark-baseline: the checkout has changes; commit or remove them first" >&2
        changes >&2
        exit 1
    fi
    head=$(git rev-parse HEAD)
    confirm baseline "Mark $(git log -1 --format='%h %s' HEAD) as the experiment baseline after just verify passes."
    echo "mark-baseline: running just verify" >&2
    just verify
    if [[ "$(git rev-parse HEAD)" != "$head" || -n "$(changes)" ]]; then
        echo "mark-baseline: the checkout changed during just verify; not marked" >&2
        exit 1
    fi
    git tag -f "$tag" "$head" > /dev/null
    echo "mark-baseline: $tag is $(git log -1 --format='%h %s' "$tag")"
    ;;
reset)
    base=$(baseline)
    if [[ "$(git rev-parse HEAD)" == "$base" && -z "$(changes)" ]]; then
        echo "reset-experiment: already at the baseline $(git log -1 --format='%h %s' "$base")"
        exit 0
    fi
    echo "Changes since the baseline $(git log -1 --format='%h %s' "$base"):"
    changes
    git --no-pager diff --stat "$base" -- "${outside_kept[@]}"
    if [[ "$mode" == discard ]]; then
        confirm discard "Discard these changes, with no archive, and restore the baseline."
    else
        confirm reset "Archive these changes locally, then restore the baseline."
    fi
    # Also needed when discarding: it holds the working copy of the kept
    # tracked directories. With no ref, Git's garbage collection removes it.
    saved=$(snapshot)
    if [[ "$mode" == archive ]]; then
        archive=refs/experiments/$(date +%Y%m%d-%H%M%S)
        # The empty old value makes this fail rather than overwrite an archive.
        git update-ref "$archive" "$saved" ""
    fi
    git reset -q --hard "$base"
    clean_excludes=()
    # No trailing slash: a kept entry may be a file.
    for directory in "${kept[@]}"; do clean_excludes+=(-e "/$directory"); done
    git clean -q -d -f "${clean_excludes[@]}"
    for directory in "${keep_tracked[@]}"; do
        # Restore the working copy only (the index keeps the baseline), so
        # `git status` shows any difference.
        if git cat-file -e "$saved:$directory" 2> /dev/null; then
            git restore --source="$saved" --worktree -- "$directory"
        fi
    done
    echo "reset-experiment: restored $(git log -1 --format='%h %s' "$base")"
    if [[ "$mode" == archive ]]; then
        echo "reset-experiment: archived the experiment locally as $archive"
        echo "  (git log $archive; never pushed by git push)"
    fi
    echo "Start a new AI conversation for the next experiment."
    ;;
esac
