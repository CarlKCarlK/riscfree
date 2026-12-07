"""Run the fixed pilot and replay each successful exported theorem."""

import argparse
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import time

from cases import CASES, EXTRA, IMPORTS

HERE = Path(__file__).resolve().parent
ERROR = re.compile(r"^.*?\.lean:(\d+):\d+: error(?:\([^)]+\))?:", re.MULTILINE)
TIMED = re.compile(r"^PILOT (\w+) (\d+)$", re.MULTILINE)
REPLAY = re.compile(r"^REPLAY (\w+) (\d+) (.*)$", re.MULTILINE)
OPTIONS = "set_option Elab.async false\nset_option autoImplicit false\nset_option warningAsError true\n"


def run(command, work, env, log, *, allow_failure=False):
    started = time.monotonic()
    try:
        result = subprocess.run(
            command, cwd=work, env=env, text=True, check=False, timeout=240,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    except subprocess.TimeoutExpired as error:
        log.write_bytes(error.output or b"")
        raise RuntimeError(f"{command} timed out, see {log}") from error
    log.write_text(result.stdout)
    if result.returncode and not allow_failure:
        raise RuntimeError(f"{command} failed, see {log}")
    return result, time.monotonic() - started


def write_module(work, module, group, rows, *, timed=True):
    text = f"import Timing\n{IMPORTS[group]}\n{OPTIONS}\n"
    locations = {}
    for name, goal, body in rows:
        statement = CASES[goal][1]
        locations[name] = text.count("\n") + 1
        if timed:
            text += f'#pilot "{name}"\n'
        text += f"theorem {name} {statement} := by\n"
        text += "".join(f"  {line}\n" for line in body.splitlines())
        text += "\n"
    (work / f"{module}.lean").write_text(text)
    return locations


def error_lines(result, locations, log):
    errors = list(map(int, ERROR.findall(result.stdout)))
    if bool(result.returncode) != bool(errors):
        raise RuntimeError(f"unexpected exit status, see {log}")
    failed = set()
    for line in errors:
        candidates = [name for name, start in locations.items() if start <= line]
        if not candidates:
            raise RuntimeError(f"error outside a theorem, see {log}")
        failed.add(candidates[-1])
    return failed


def variants(goal):
    _, _, baseline, prep = CASES[goal]
    result = {"baseline": baseline, "simp": prep}
    for tactic in ("omega", "lia", "grind", "grind only"):
        label = tactic.replace(" ", "_")
        result[label] = tactic
        result[f"simp_{label}"] = f"{prep}\nall_goals {tactic}"
    return result | EXTRA.get(goal, {})


def environment(work, source):
    build = source / ".lake" / "build" / "lib" / "lean"
    packages = sorted((source / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    if not build.is_dir() or not packages:
        raise ValueError(f"missing Lake artifacts in {source}")
    paths = [work, build, *packages]
    return os.environ | {"LEAN_PATH": os.pathsep.join(map(str, paths))}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--correctness-cache", required=True, type=Path)
    parser.add_argument("--counterexample-cache", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--logs", required=True, type=Path)
    parser.add_argument("--trials", type=int, default=7)
    args = parser.parse_args()
    work = args.work.resolve()
    logs = args.logs.resolve()
    work.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    (work / "lean-toolchain").write_text((HERE.parents[1] / "lean-toolchain").read_text())
    (work / "Timing.lean").write_text((HERE / "Timing.lean").read_text())
    caches = {"correctness": args.correctness_cache.resolve(),
              "counterexamples": args.counterexample_cache.resolve()}
    lean = ["lean", "--tstack=400000"]
    boot_env = os.environ.copy()
    boot_env.pop("LEAN_PATH", None)
    run(lean + ["-o", "Timing.olean", "Timing.lean"], work, boot_env, logs / "timing.log")
    version, _ = run(["lean", "--version"], work, boot_env, logs / "version.log")
    print(version.stdout.strip(), flush=True)

    output = []
    raw = []
    for group, imports in IMPORTS.items():
        targets = ["+" + line.removeprefix("import ") for line in imports.splitlines()
                   if line.startswith("import ")]
        run(["lake", "build", "--rehash", *targets], caches[group], os.environ,
            logs / f"Imports_{group}.log")
        env = environment(work, caches[group])
        attempts = {}
        for goal, (family, _, _, _) in CASES.items():
            if family == group:
                for method, body in variants(goal).items():
                    attempts[f"pilot_{goal}_{method}"] = (goal, method, body)

        discovery = f"Discovery_{group}"
        locations = write_module(work, discovery, group, [
            (name, goal, body) for name, (goal, _, body) in attempts.items()
        ])
        log = logs / f"{discovery}.log"
        result, _ = run(lean + [f"{discovery}.lean"], work, env, log, allow_failure=True)
        failed = error_lines(result, locations, log)
        if {name for name, _ in TIMED.findall(result.stdout)} != locations.keys():
            raise RuntimeError(f"discovery did not reach every theorem, see {log}")
        for name, (goal, method, _) in attempts.items():
            if method == "baseline" and name in failed:
                raise RuntimeError(f"baseline failed for {goal}, see {log}")

        suggestions = []
        for name, (goal, method, body) in attempts.items():
            if name in failed or method not in {"grind", "simp_grind", "hint", "wrapped_grind"}:
                continue
            suggestions.append((name, goal, re.sub(r"\bgrind\b", "grind?", body)))
        module = f"Suggestions_{group}"
        write_module(work, module, group, suggestions, timed=False)
        run(lean + [f"{module}.lean"], work, env, logs / f"{module}.log")

        # Each round uses fresh theorem names, randomized in the same fixed order
        # on reruns. Axiom audits happen after each replay timer stops.
        module = f"Measured_{group}"
        rows = []
        for trial in range(args.trials):
            names = list(attempts.keys() - failed)
            names.sort()
            random.Random(trial).shuffle(names)
            for name in names:
                goal, _, body = attempts[name]
                rows.append((f"{name}_{trial}", goal, body))
        write_module(work, module, group, rows)
        measured, _ = run(lean + ["-o", f"{module}.olean", f"{module}.lean"],
                          work, env, logs / f"{module}.log")
        replayed, wall = run(lean + ["--run", str(HERE / "Replay.lean"), module],
                             work, env, logs / f"Replay_{group}.log")
        run(lean + ["--run", str(HERE.parents[1] / "scripts/KernelCheck.lean"), module],
            work, env, logs / f"KernelCheck_{group}.log")
        elaboration = dict(TIMED.findall(measured.stdout))
        replay = {name: (ns, axioms) for name, ns, axioms in REPLAY.findall(replayed.stdout)}
        expected = {name for name, _, _ in rows}
        if set(elaboration) != expected or set(replay) != expected:
            raise RuntimeError(f"incomplete measurements for {group}")
        grouped_elaboration = defaultdict(list)
        grouped_replay = defaultdict(list)
        for name, _, _ in rows:
            prefix, trial = name.rsplit("_", 1)
            ns, axioms = replay[name]
            grouped_elaboration[prefix].append(int(elaboration[name]))
            grouped_replay[prefix].append(int(ns))
            goal, method, _ = attempts[prefix]
            raw.append((group, goal, method, trial, elaboration[name], ns, axioms))
        for name, (goal, method, body) in attempts.items():
            success = name not in failed
            output.append((group, goal, method, int(success), len(body.splitlines()), len(body),
                           statistics.median(grouped_elaboration[name]) if success else "",
                           statistics.median(grouped_replay[name]) if success else ""))
        print(f"{group}: {len(attempts) - len(failed)}/{len(attempts)} variants closed, "
              f"{len(replay)} declarations replayed in {wall:.2f} s including imports", flush=True)

    for filename, header, records in [
        ("summary.csv", ("group", "goal", "method", "success", "lines", "characters",
                         "median_elaboration_ns", "median_replay_ns"), output),
        ("trials.csv", ("group", "goal", "method", "trial",
                        "elaboration_ns", "replay_ns", "axioms"), raw),
    ]:
        with (logs / filename).open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(header)
            writer.writerows(records)


if __name__ == "__main__":
    main()
