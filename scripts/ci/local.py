#!/usr/bin/env python3
"""Run the existing hosted shell checks with local workspaces and caches."""

import argparse
from contextlib import ExitStack, contextmanager
import fcntl
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


TOOLS = Path(__file__).resolve().parents[2]
WORKFLOW = ".github/workflows/verification.yml"
FRESH_WORKFLOW = ".github/workflows/starter-fresh.yml"
IMAGE_WORKFLOW = ".github/workflows/image.yml"
STARTER_WORKFLOW = ".github/workflows/verify.yml"
DOCKERFILE = "infrastructure/container/Dockerfile"
BASH = ("bash", "--noprofile", "--norc", "-eo", "pipefail", "-c")
CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "riscfree-starter-local-ci"
LOGS = Path.home() / "deldir" / "riscfree-starter-local-ci"
TESTS = (
    "Run host tests",
    "Execute both popcounts and the collection and range-insertion tests",
    "Check that the starter export is repeatable, then run its QEMU cases",
)
STARTER_VERIFY = "Verify the exported starter with riscfree's build artifacts"
STARTER_EXPORT_INTENT = "Check which Rust exports require verification"
STARTER_BUILDS = (".lake", "target", "infrastructure/emulator/target")
REGRESSIONS = (
    "Verify fixed-address constant data and reject an incorrect implementation",
    "Check that the starter rejects unapproved and unproved routines",
)


def git(directory, *arguments):
    return subprocess.check_output(["git", "-C", directory, *arguments], text=True)


def workflow_steps(directory, workflow, job):
    # Read just the named Bash run blocks. GitHub actions, expressions,
    # installation, registry access, and publishing stay outside this runner.
    try:
        import yaml
    except ImportError:
        raise RuntimeError("local-ci requires PyYAML (Ubuntu: apt install python3-yaml)") from None
    with (directory / workflow).open() as source:
        jobs = yaml.safe_load(source)["jobs"]
    selected = (jobs[job],) if job is not None else jobs.values()
    return {
        step["name"]: step["run"]
        for definition in selected
        for step in definition.get("steps", ())
        if "name" in step and "run" in step
    }


class Run:
    def __init__(self, cache, command, source):
        self.cache = cache
        self.source = source
        LOGS.mkdir(parents=True, exist_ok=True)
        self.logs = Path(tempfile.mkdtemp(prefix=f"{command}-", dir=LOGS))
        self.start = time.monotonic()
        (self.logs / "timings.tsv").write_text("step\tseconds\tstatus\n")
        print(f"Logs: {self.logs}", flush=True)

    def step(self, name, directory, command, env=None):
        start = time.monotonic()
        destination = self.logs / f"{name}.log"
        print(f"Running {name}  {destination}", flush=True)
        with destination.open("w") as log:
            result = subprocess.run(command, cwd=directory, env=env, stdout=log, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        status = "PASS" if result.returncode == 0 else f"FAIL ({result.returncode})"
        self.record(name, elapsed, status)
        print(f"{status:10} {elapsed:8.2f} s  {name}  {destination}", flush=True)
        if result.returncode:
            raise subprocess.CalledProcessError(result.returncode, command)

    def record(self, name, elapsed, status):
        with (self.logs / "timings.tsv").open("a") as timings:
            timings.write(f"{name}\t{elapsed:.2f}\t{status}\n")

    @contextmanager
    def scratch(self, prefix):
        directory = Path(tempfile.mkdtemp(prefix=f"{prefix}-", dir=self.cache))
        try:
            yield directory
        except BaseException:
            print(f"Kept failing workspace: {directory}", flush=True)
            raise
        else:
            shutil.rmtree(directory)

    def checks(self, directory, workflow, job, names, scratch, threads, label=None):
        steps = workflow_steps(directory, workflow, job)
        env = host_environment(scratch, threads)
        # Hosted steps use GitHub's explicit bash shell with errexit and pipefail.
        for position, name in enumerate(names, 1):
            step = f"{label or job}-{position:02d}"
            print(f"{step}: {name}", flush=True)
            self.step(step, directory, [*BASH, steps[name]], env)

    def checkout(self, job, commit, key):
        parent = self.cache / job / key
        parent.mkdir(parents=True, exist_ok=True)
        checkout = parent / "source"
        if not checkout.exists():
            self.step(f"{job}-clone", self.source, ["git", "clone", "--quiet", self.source, checkout])
        elif git(checkout, "status", "--porcelain").strip():
            raise ValueError(f"Local CI checkout contains edits: {checkout}")
        self.step(f"{job}-fetch", checkout, ["git", "fetch", "--quiet", "--no-tags", self.source, commit])
        self.step(f"{job}-checkout", checkout, ["git", "checkout", "--quiet", "--detach", commit])
        return checkout


def host_environment(scratch, threads):
    env = dict(os.environ, RUNNER_TEMP=str(scratch), LEAN_NUM_THREADS=str(threads),
               CARGO_BUILD_JOBS=str(threads))
    # Recipes inspecting linked ELFs rely on the default per-crate target paths.
    env.pop("CARGO_TARGET_DIR", None)
    env.pop("CARGO_BUILD_TARGET_DIR", None)
    return env


def cache_key(source, commit):
    # Match hosted CI's protection against removed proof modules and changed
    # build configuration. Lake rehashes inputs within a compatible cache.
    config = git(source, "ls-tree", "-r", commit, "--", "lean-toolchain", "lake-manifest.json",
                 "lakefile.toml", "lakefile.lean", "verify.just", "justfile", WORKFLOW,
                 "starter/lakefile.toml", "starter/export-allowlist.txt")
    paths = git(source, "ls-tree", "-r", "--name-only", commit, "--", "proof", "starter/proof")
    return hashlib.sha256((config + paths).encode()).hexdigest()[:20]


def host_tests(run, directory, threads):
    scratch = directory.parent / "tests"
    scratch.mkdir(exist_ok=True)
    run.checks(directory, WORKFLOW, "tests", TESTS, scratch, threads)
    starter = scratch / "starter"
    steps = workflow_steps(starter, STARTER_WORKFLOW, "emulate")
    # The public workflow compares approvals against the previous commit.
    # This export has no history, so compare the source overlay instead.
    approvals = "approvals=proof/Routines/approved-statements.txt"
    notice = steps["Flag approval changes"]
    if approvals not in notice:
        raise ValueError("Update the local approval path to match the starter workflow")
    notice = notice.replace(approvals, approvals.replace("=proof/", "=starter/proof/"))
    run.step("starter-approval-changes", directory, [*BASH, notice])
    # The source workflow already ran the public starter workflow's QEMU cases.
    run.checks(starter, STARTER_WORKFLOW, "emulate", ("Run the test cases natively",), scratch, threads)


def seed_lake(run, directory, seed):
    target = directory / ".lake"
    if (target / "packages").exists() or seed is None:
        return
    seed = seed.resolve()
    for pin in ("lean-toolchain", "lake-manifest.json"):
        if (seed / pin).read_bytes() != (directory / pin).read_bytes():
            raise ValueError(f"Cannot seed Lean dependencies: {seed / pin} differs")
    artifacts = [seed / ".lake/packages"]
    if (seed / ".lake/build").is_dir() and compatible_proof_build(seed, directory):
        artifacts.append(seed / ".lake/build")
    # Cancellation can interrupt the copy. Stage under the ignored Lake
    # directory so an incomplete copy cannot make the checkout look dirty.
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="seed-", dir=target) as staging:
        run.step("lean-seed", directory, ["cp", "-a", "--reflink=auto", *artifacts, staging])
        for artifact in artifacts:
            Path(staging, artifact.name).rename(target / artifact.name)


def compatible_proof_build(seed, directory):
    # Reuse project artifacts only when the original Lake configuration remains
    # and no source module disappeared. Lake rehashes all inputs after copying.
    for config in ("lakefile.lean", "verify.just"):
        if (seed / config).exists() != (directory / config).exists():
            return False
        if (seed / config).exists() and (seed / config).read_bytes() != (directory / config).read_bytes():
            return False
    old_config = (seed / "lakefile.toml").read_bytes()
    new_config = (directory / "lakefile.toml").read_bytes()
    if new_config != old_config and not new_config.startswith(old_config.rstrip(b"\n") + b"\n\n"):
        return False
    paths = ("ls-files", "-z", "--", "proof", "starter/proof")
    return set(git(seed, *paths).split("\0")).issubset(git(directory, *paths).split("\0"))


def host_proof(run, directory, args):
    if args.seed_lake:
        seed_lake(run, directory, args.seed_lake)
    else:
        previous = run.cache / "last-proof-cache"
        if previous.is_file():
            key = previous.read_text().strip()
            if re.fullmatch(r"[0-9a-f]{20}", key):
                seed = run.cache / "proof" / key / "source"
                if (seed / ".lake/packages").is_dir() and all(
                    (seed / pin).read_bytes() == (directory / pin).read_bytes()
                    for pin in ("lean-toolchain", "lake-manifest.json")
                ):
                    seed_lake(run, directory, seed)

    with run.scratch("proof") as scratch:
        run.checks(directory, WORKFLOW, "proof", (
            "Fetch locked Lake sources", "Elaborate proofs, audit axioms, and check the linked ELFs",
        ), scratch, args.jobs)
        env = host_environment(scratch, args.jobs)
        proof_steps = workflow_steps(directory, WORKFLOW, None)
        linked_call = "Check linked helper calls and cumulative stack depth"
        if linked_call in proof_steps:
            run.step("proof-linked-call", directory, [*BASH, proof_steps[linked_call]], env)
        for concrete_fixtures in ("Check registered concrete counterexamples and rejection cases",
                                  "Check the three concrete counterexample ELFs"):
            if concrete_fixtures in proof_steps:
                run.step("proof-concrete-fixtures", directory, [*BASH, proof_steps[concrete_fixtures]], env)
                break
        experiments = "Check this version's experiment packages against their verdicts"
        if experiments in proof_steps:
            run.step("proof-experiments", directory, [*BASH, proof_steps[experiments]], env)
        if args.full:
            run.step("proof-kernel", directory, ["just", "kernel-check"], env)
            # Revisions before the full-acceptance library lack this step.
            decode = "Check the exhaustive decoding regression"
            if decode in proof_steps:
                run.step("proof-full-acceptance-decode", directory, ["just", "full-acceptance-decode"], env)

        starter = scratch / "starter"
        builds = directory.parent / "starter-builds"
        journal = directory.parent / "starter-scratch"
        recover_starter_builds(run.cache, builds, journal)
        if builds.is_dir():
            # Source comes from the exporter each time. Keep generated files
            # only, since the rejection checks edit and commit the scratch tree.
            run.step("starter-export", directory, ["just", "export-starter", starter], env)
            previous = scratch / "previous-builds"
            write_starter_journal(journal, scratch)
            builds.rename(previous)
            move_builds(previous, starter)
            run.step("starter-verify", starter, ["just", "verify"], env)
        else:
            run.checks(directory, WORKFLOW, None, (STARTER_VERIFY,), scratch, args.jobs,
                       label="starter-verify")
            write_starter_journal(journal, scratch)

        if STARTER_EXPORT_INTENT in proof_steps:
            run.checks(directory, WORKFLOW, None, (STARTER_EXPORT_INTENT,),
                       scratch, args.jobs, label="starter-export-intent")

        run.checks(starter, STARTER_WORKFLOW, "prove", (
            "Build and check the infrastructure",
            "Verify the routines (proofs, axioms, statements, linked machine code)",
        ), scratch, args.jobs, label="public-starter-proof")
        if args.full:
            run.step("starter-kernel", starter, ["just", "kernel-check"], env)
        run.checks(directory, WORKFLOW, None, REGRESSIONS, scratch, args.jobs,
                   label="starter-regressions")
        saved = scratch / "saved-builds"
        move_builds(starter, saved)
        saved.rename(builds)
        journal.unlink()
        (run.cache / "last-proof-cache").write_text(directory.parent.name + "\n")


def write_starter_journal(journal, scratch):
    temporary = journal.with_suffix(".new")
    temporary.write_text(scratch.name + "\n")
    temporary.replace(journal)


def recover_starter_builds(cache, builds, journal):
    if not journal.is_file():
        return
    name = journal.read_text().strip()
    if re.fullmatch(r"proof-[a-z0-9_]+", name) is None:
        raise ValueError(f"Invalid starter cache journal: {journal}")
    scratch = cache / name
    # A canceled run may have been partway through either group of renames.
    # Restore artifacts only. A fresh export supplies the source on each run.
    for source in ("previous-builds", "starter", "saved-builds"):
        move_builds(scratch / source, builds)


def move_builds(source, destination):
    for build in STARTER_BUILDS:
        target = destination / build
        if (source / build).is_dir() and not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            (source / build).rename(target)


def verify(run, args, commit):
    key = cache_key(run.source, commit)
    proof = run.checkout("proof", commit, key)
    tests = run.checkout("tests", commit, "rust")
    status = 0
    for check, directory, option in ((host_tests, tests, args.jobs), (host_proof, proof, args)):
        try:
            check(run, directory, option)
        except (OSError, RuntimeError, ValueError, KeyError, subprocess.CalledProcessError) as error:
            print(error, flush=True)
            status = 1
    return status


def fresh(run, args, commit):
    directory = run.checkout("fresh", commit, "source")
    with run.scratch("fresh") as scratch:
        run.checks(directory, FRESH_WORKFLOW, "fresh", (
            "Export the starter and commit it to a local repository",
            "Verify the clone",
            "Replay the clone through Lean's kernel",
            "Reset the proof, then set up the clone",
        ), scratch, args.jobs)


def windows(path):
    return subprocess.check_output(["wslpath", "-w", path], text=True).strip()


@contextmanager
def build_context(exported, engine):
    if engine == "docker":
        yield exported
        return
    if platform.machine() != "x86_64":
        raise ValueError("The WSL Containers build requires an AMD64 host")
    # The BuildKit session needs a Windows-local context when invoked over SSH.
    # The staged export is small; Linux build caches and Git objects stay on WSL.
    temporary = subprocess.check_output(["cmd.exe", "/d", "/c", "echo", "%TEMP%"],
                                        cwd="/mnt/c", text=True).strip()
    directory = subprocess.check_output(["wslpath", "-u", temporary], text=True).strip()
    run_id = os.environ.get("RISCFREE_CI_RUN_ID", "local")
    with tempfile.TemporaryDirectory(prefix=f"riscfree-ci-{run_id}-", dir=directory) as stage:
        shutil.copytree(exported, stage, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns(".git", ".lake", "target"))
        yield Path(stage)


def build(run, context, args, tag, target=None, *, repeat=False):
    flags = ["--progress", "plain", "-t", tag]
    if args.cold and target is None and not repeat:
        flags.append("--no-cache")
    if target:
        flags.extend(["--target", target])
    if args.engine == "docker":
        command = ["docker", "build", "--platform", "linux/amd64", *flags, "-f", DOCKERFILE, "."]
    else:
        command = [wslc(), "build", *flags, "-f", windows(context / DOCKERFILE), windows(context)]
    label = "build-image-warm" if repeat else f"build-{target or 'image'}"
    run.step(label, context, command)


def wslc():
    return TOOLS / "starter/infrastructure/container/wslc.sh"


def setup_reader(run, args, source, exported, volume, image):
    if args.engine == "wslc":
        run.step("reader-clone", source, [wslc(), "clone-volume", exported, volume, image, "1000:1000"])
        return
    mount = str(exported)
    run.step("reader-clone", source, [
        "docker", "run", "--pull", "never", "--rm", "--network", "none", "--user", "root",
        "--entrypoint", "sh",
        "-v", f"{volume}:/workspace", "-v", f"{mount}:/src:ro", image, "-ec",
        'if [ ! -d /workspace/riscfree-starter/.git ]; then '
        'staging=$(mktemp -d /workspace/.clone.XXXXXXXX); '
        'trap \'rm -rf "$staging"\' EXIT; '
        'git -c safe.directory=/src clone -q --no-local /src "$staging/checkout"; '
        'chown -R 1000:1000 "$staging/checkout"; '
        'mv -T "$staging/checkout" /workspace/riscfree-starter; fi',
    ])


def image(run, args, exported):
    tag = f"riscfree-starter-local:{args.tag}"
    smoke_tag = f"riscfree-starter-local-tools:{args.tag}"
    steps = workflow_steps(exported, IMAGE_WORKFLOW, "smoke")
    smoke = steps["Run the toolchains as uid 4321 and as the default user"]
    if "tools:smoke" not in smoke or "docker run" not in smoke:
        raise ValueError("Update the local smoke command to match the image workflow")
    smoke = smoke.replace("tools:smoke", smoke_tag)
    env = dict(os.environ)
    if args.engine == "wslc":
        env["RISCFREE_CONTAINER_CLI"] = str(wslc())
        smoke = smoke.replace("docker run", '"$RISCFREE_CONTAINER_CLI" run --pull never')
    with build_context(exported, args.engine) as context:
        if args.cold:
            # The full cold build already creates the tools layer.
            build(run, context, args, tag)
        build(run, context, args, smoke_tag, "tools")
        run.step("image-toolchains", exported, [*BASH, smoke], env)
        if not args.cold:
            build(run, context, args, tag)
        if args.repeat_build:
            build(run, context, args, tag, repeat=True)
    run.step("image-acceptance", exported, [
        "bash", TOOLS / "starter/infrastructure/container/acceptance.sh", tag,
        exported.parent / "acceptance", args.engine,
    ], env)
    summary = exported.parent / "acceptance" / "summary.md"
    shutil.copy2(summary, run.logs / "image-acceptance.md")
    print(summary.read_text(), flush=True)


def containers(run, args, commit):
    source = run.checkout("container", commit, "source")
    with run.scratch("image") as scratch:
        exported = scratch / "export"
        run.step("image-export", source, ["just", "export-starter-repository", exported])
        if args.command in ("image", "all"):
            image(run, args, exported)
        else:
            tag = f"riscfree-starter-local:{args.tag}"
            volume = f"riscfree-starter-local-ci-reader-{args.name}"
            print(f"Reader volume: {volume}", flush=True)
            setup_reader(run, args, source, exported, volume, tag)
            # Interactive readers run detached on the bridge network so AI coding
            # agents can authenticate; see the network policy in wslc.sh.
            if args.engine == "wslc":
                return [wslc(), "start-reader", volume, tag]
            return ["docker", "run", "-d", "--pull", "never", "--network", "bridge",
                    "--name", volume, "-v", f"{volume}:/workspace",
                    "-v", f"{volume}-home:/home/ubuntu", "-w", "/workspace/riscfree-starter",
                    tag, "sleep", "infinity"]


def local_name(value):
    if not re.fullmatch(r"[a-z0-9][a-z0-9_.-]{0,63}", value):
        raise argparse.ArgumentTypeError("use up to 64 lowercase letters, digits, dots, underscores or dashes")
    return value


def positive(value):
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("use a positive thread count")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=CACHE, help="use a separate cache root for cold runs")
    parser.add_argument("--source", type=Path, default=TOOLS, help="checkout containing the exact source commit")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("verify", "fresh", "image", "reader", "all"):
        mode = commands.add_parser(name)
        if name != "reader":
            mode.add_argument("--jobs", type=positive, default=8, help="limit host build jobs and container test CPUs")
        if name in ("verify", "all"):
            mode.add_argument("--full", action="store_true", help="also replay all proofs through Lean's kernel")
            mode.add_argument("--seed-lake", type=Path, help="copy locked dependency artifacts from an idle checkout")
        if name in ("image", "reader", "all"):
            mode.add_argument("--engine", choices=("docker", "wslc"), default="wslc")
            mode.add_argument("--tag", type=local_name, default="starter-local-ci")
        if name in ("image", "all"):
            mode.add_argument("--cold", action="store_true", help="disable layer reuse for the image build")
            mode.add_argument("--repeat-build", action="store_true",
                              help="time a second image build with layer reuse before acceptance")
        if name == "reader":
            mode.add_argument("name", type=local_name, help="persistent reader container and volume name")
    args = parser.parse_args(sys.argv[1:] or ["verify"])
    if getattr(args, "engine", None) == "wslc":
        windows_cli = Path("/mnt/c/Program Files/WSL/wslc.exe")
        if windows_cli.is_file():
            os.environ.setdefault("RISCFREE_WSLC", str(windows_cli))

    if args.command != "reader":
        available = sorted(os.sched_getaffinity(0))
        args.jobs = min(args.jobs, len(available))
        os.sched_setaffinity(0, available[:args.jobs])
        os.environ["RISCFREE_CI_CONTAINER_CPUS"] = str(args.jobs)
        print(f"CI CPU budget: {args.jobs} logical processors", flush=True)
    source = args.source.resolve()
    commit = git(source, "rev-parse", "HEAD").strip()
    worktree = hashlib.sha256(os.fsencode(source)).hexdigest()[:12]
    cache = args.cache.expanduser().resolve() / worktree
    cache.mkdir(parents=True, exist_ok=True)
    print(f"Testing committed source {commit}; cache: {cache}", flush=True)
    run = Run(cache, args.command, source)
    status = 0
    reader = None
    lanes = {
        "all": ("verify", "container"), "image": ("container",), "reader": ("container",),
    }.get(args.command, (args.command,))
    with ExitStack() as locks:
        try:
            if args.command == "reader":
                # Concurrent first starts could write to the same volume's .lake.
                CACHE.mkdir(parents=True, exist_ok=True)
                lock = locks.enter_context((CACHE / f"{args.engine}-reader-{args.name}.lock").open("w"))
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    raise ValueError(f"Reader {args.name} already has a local session") from None
            with ExitStack() as lane_locks:
                if args.command != "reader":
                    # Shared across worktrees, cache names, and entry points.
                    CACHE.mkdir(parents=True, exist_ok=True)
                    lock = lane_locks.enter_context((CACHE / "build.lock").open("w"))
                    fcntl.flock(lock, fcntl.LOCK_EX)
                for lane in lanes:
                    lock = lane_locks.enter_context((cache / f"{lane}.lock").open("w"))
                    fcntl.flock(lock, fcntl.LOCK_EX)
                if args.command in ("verify", "all"):
                    status = verify(run, args, commit)
                if args.command == "fresh":
                    fresh(run, args, commit)
                if args.command == "image" or (args.command == "all" and not status):
                    containers(run, args, commit)
                if args.command == "reader":
                    reader = containers(run, args, commit)
            if reader:
                return subprocess.call(reader)
        except (OSError, RuntimeError, ValueError, KeyError, subprocess.CalledProcessError) as error:
            print(error, flush=True)
            status = 1
    elapsed = time.monotonic() - run.start
    result = "FAIL" if status else "PASS"
    run.record("total", elapsed, result)
    print(f"{args.command}: {result} in {elapsed:.2f} s", flush=True)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
