#!/usr/bin/env python3
"""Send a committed revision to the laptop and run local CI over SSH."""

import argparse
import os
from pathlib import Path
import re
import select
import shlex
import signal
import subprocess
import sys
import time
import uuid

from temperature import POWERSHELL, record_temperature


ROOT = Path(__file__).resolve().parents[2]
SSH_HOME = Path.home() / ".ssh/rsb-amd"
REMOTE_HOME = '''\
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
ci="$HOME/.cache/riscfree-starter-local-ci"
store="$ci/remote.git"
'''
WSLC = "/mnt/c/Program Files/WSL/wslc.exe"
LABEL = "org.riscfree.ci.run"
HEARTBEAT_SECONDS = 2
LEASE_SECONDS = 15


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="local Git revision to send")
    parser.add_argument("--runner", default="HEAD", help="local CI tooling revision")
    parser.add_argument("--cache", help="separate laptop cache name, for example for a cold run")
    parser.add_argument("mode", nargs="?", default="all", choices=("all", "verify", "fresh", "image"))
    parser.add_argument("options", nargs=argparse.REMAINDER, help="arguments for the local CI mode")
    args = parser.parse_args()
    if args.cache and not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]{0,63}", args.cache):
        parser.error("--cache must be a simple directory name")
    revision = resolve(args.revision)
    runner = resolve(args.runner)
    subprocess.run(["git", "cat-file", "-e", f"{runner}:scripts/ci/local.py"], cwd=ROOT, check=True)
    ssh = [
        "ssh", "-T", "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes", "-o", "ConnectTimeout=8",
        "-o", "ServerAliveInterval=5", "-o", "ServerAliveCountMax=3", "-o", "StrictHostKeyChecking=yes",
        "-o", f"UserKnownHostsFile={SSH_HOME / 'host-key.scan'}", "-i", str(SSH_HOME / "id_ed25519"),
        "--", os.environ.get("RISCFREE_CI_SSH_HOST", "10.0.0.38"),
    ]
    bootstrap = f'''\
set -euo pipefail
{REMOTE_HOME}
mkdir -p "$ci"
git init -q --bare "$store" </dev/null
if git --git-dir="$store" cat-file -e {revision}^{{commit}} 2>/dev/null &&
    git --git-dir="$store" cat-file -e {runner}^{{commit}} 2>/dev/null; then
    printf 'have %s\\n' "$store"
else
    printf 'need %s\\n' "$store"
fi
'''
    hello = subprocess.check_output([*ssh, "wsl -e bash -s"], input=bootstrap, text=True).strip()
    state, store = hello.split()
    if not re.fullmatch(r"/[a-zA-Z0-9_./-]+", store) or state not in ("have", "need"):
        raise ValueError(f"Unexpected laptop response: {hello}")
    if state == "need":
        send_objects(ssh, store, (revision, runner))
    run_id = uuid.uuid4().hex
    options = shlex.join([args.mode, *args.options])
    cache = f'--cache "$ci/benchmarks/{args.cache}"' if args.cache else ""
    # The shell parses the full block before execution, leaving SSH stdin to
    # the watchdog. Git runs with closed stdin so it cannot consume heartbeats.
    script = f'''\
{{
    set -euo pipefail
    {REMOTE_HOME}
    flock -n 9 || {{ echo "Another laptop CI invocation is active." >&2; exit 1; }}
    checkout() {{
        local directory=$1 commit=$2
        if [[ ! -e "$directory/.git" ]]; then
            git --git-dir="$store" worktree add -q --detach "$directory" "$commit" </dev/null
        else
            [[ -z "$(git -C "$directory" status --porcelain </dev/null)" ]] ||
                {{ echo "Laptop CI checkout contains changes: $directory" >&2; exit 1; }}
            git -C "$directory" checkout -q --detach "$commit" </dev/null
        fi
        [[ "$(git -C "$directory" rev-parse HEAD </dev/null)" == "$commit" ]]
    }}
    checkout "$ci/dispatch" {runner}
    checkout "$ci/selected" {revision}
    cd "$ci/dispatch"
    exec python3 -B scripts/ci/remote.py --supervise {run_id} python3 scripts/ci/local.py --source "$ci/selected" {cache} {options}
}} 9>"$HOME/.cache/riscfree-starter-local-ci/dispatch.lock"
'''
    print(f"Laptop CI source {revision}, tooling {runner}, run {run_id}", flush=True)
    return attached(ssh, script)


def resolve(revision):
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}"],
        cwd=ROOT, text=True,
    ).strip()


def send_objects(ssh, store, revisions):
    with subprocess.Popen(["git", "pack-objects", "--quiet", "--revs", "--stdout"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as pack:
        pack.stdin.write(("\n".join(revisions) + "\n").encode())
        pack.stdin.close()
        try:
            subprocess.run([*ssh, f"wsl -e git --git-dir={store} index-pack --stdin"],
                           stdin=pack.stdout, check=True)
        finally:
            pack.stdout.close()
        if pack.wait():
            raise RuntimeError("Git could not pack the selected revision")


def attached(ssh, script):
    # Keep SSH alive during Ctrl-C so closing stdin reaches the remote watchdog
    # and its cleanup can finish before the desktop command returns.
    with subprocess.Popen([*ssh, "wsl -e bash -s"], stdin=subprocess.PIPE,
                          start_new_session=True) as session:
        try:
            session.stdin.write(script.encode())
            session.stdin.flush()
            while session.poll() is None:
                try:
                    session.wait(timeout=HEARTBEAT_SECONDS)
                except subprocess.TimeoutExpired:
                    session.stdin.write(b"\n")
                    session.stdin.flush()
        except KeyboardInterrupt:
            print("Canceling laptop CI and waiting for remote cleanup.", flush=True)
            close_input(session)
            try:
                session.wait(timeout=45)
            except subprocess.TimeoutExpired:
                session.terminate()
            return 130
        except BrokenPipeError:
            pass
        finally:
            close_input(session)
        return session.wait()


def close_input(session):
    try:
        session.stdin.close()
    except BrokenPipeError:
        pass


def supervise(run_id, command):
    with record_temperature(run_id) as limit:
        if limit.reason.is_set():
            print(f"Laptop CI stopped: {limit.message}", flush=True)
            return 124
        return supervise_process(run_id, command, limit)


def supervise_process(run_id, command, limit):
    canceled = False

    def cancel(signum, frame):
        nonlocal canceled
        canceled = True

    for signum in (signal.SIGHUP, signal.SIGINT, signal.SIGTERM):
        signal.signal(signum, cancel)
    env = dict(os.environ, RISCFREE_CI_RUN_ID=run_id)
    process = subprocess.Popen(command, stdin=subprocess.DEVNULL, start_new_session=True, env=env)
    deadline = time.monotonic() + LEASE_SECONDS
    try:
        while not canceled and not limit.reason.is_set() and process.poll() is None:
            readable, _, _ = select.select([sys.stdin], [], [], 1)
            if readable:
                if not os.read(sys.stdin.fileno(), 4096):
                    canceled = True
                    break
                deadline = time.monotonic() + LEASE_SECONDS
            now = time.monotonic()
            limit.check_freshness(now)
            canceled |= now >= deadline
        if not canceled and not limit.reason.is_set():
            return process.wait()
    except BaseException:
        stop_run(process, run_id, env)
        raise
    if limit.reason.is_set():
        report(f"Thermal stop: {limit.message}")
    stop_run(process, run_id, env)
    return 124 if limit.reason.is_set() else 130


def report(message):
    try:
        print(message, flush=True)
    except BrokenPipeError:
        # SSH may have closed both streams. Cleanup must still run.
        pass


def stop_run(process, run_id, env):
    report(f"Stopping laptop CI run {run_id}")
    try:
        cancel_group(process)
    finally:
        cancel_containers(run_id, env)
    report(f"Laptop CI run {run_id} canceled.")


def cancel_group(process):
    # The group covers Cargo, Lake, QEMU, and shell pipelines even if their
    # direct parent exits before the rest. Give them time to handle SIGTERM.
    for signum in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(process.pid, signum)
        except ProcessLookupError:
            break
        if signum == signal.SIGTERM:
            deadline = time.monotonic() + 3
            while time.monotonic() < deadline:
                process.poll()
                try:
                    os.killpg(process.pid, 0)
                except ProcessLookupError:
                    break
                time.sleep(0.1)
    process.wait()


def cancel_containers(run_id, env):
    cli = env.get("RISCFREE_WSLC", WSLC)
    if not Path(cli).is_file():
        return
    # A Windows child can outlive the Linux interop proxy. The build context
    # and every container run include this invocation's unique identifier.
    windows_cancel = (
        "Get-CimInstance Win32_Process -Filter \"Name='wslc.exe'\" | "
        f"Where-Object {{ $_.CommandLine -like '*{run_id}*' }} | "
        "ForEach-Object { Stop-Process -Id $_.ProcessId -Force -ErrorAction SilentlyContinue }"
    )
    try:
        subprocess.run([POWERSHELL, "-NoProfile", "-NonInteractive", "-Command", windows_cancel],
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, timeout=15, check=True)
    finally:
        running = subprocess.check_output(
            [cli, "list", "--all", "--quiet", "--filter", f"label={LABEL}={run_id}"],
            stdin=subprocess.DEVNULL, text=True, timeout=15,
        ).split()
        if running:
            subprocess.run([cli, "remove", "--force", *running], stdin=subprocess.DEVNULL,
                           stdout=subprocess.DEVNULL, timeout=15, check=True)


if __name__ == "__main__":
    try:
        if len(sys.argv) >= 4 and sys.argv[1] == "--supervise" and re.fullmatch(r"[0-9a-f]{32}", sys.argv[2]):
            raise SystemExit(supervise(sys.argv[2], sys.argv[3:]))
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        print(error, file=sys.stderr)
        raise SystemExit(1) from None
