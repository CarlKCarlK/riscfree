"""Measure matched declarations with warm imports and replay their proof terms."""

import argparse
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
import statistics
import sys

from followup_cases import ARITHMETIC, BLOCKS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PILOT = HERE.parent / "lean-automation"
sys.path.insert(0, str(PILOT))
from pilot import OPTIONS, REPLAY, TIMED, environment, error_lines, run

LEAN = ["lean", "--tstack=400000"]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
CURATED = """section
attribute [local grind =] Address.addOffsetToNat Address.frameOffsetToNat
  writeValueSame writeValueOther
attribute [local grind] StackRange.fits
attribute [local grind unfold] StackRange.contains
"""


def attempts(stability):
    for goal, (statement, baseline, rules) in ARITHMETIC.items():
        bodies = {
            "explicit": baseline,
            "default": "grind",
            "curated": "grind",
            "only": f"grind only [{rules}]",
        }
        if baseline.endswith("\nomega"):
            bodies["prepared_grind"] = baseline.removesuffix("omega") + "grind only"
        if goal.startswith("register"):
            bodies["symbolic_regs"] = "symbolic_regs"
        for method, body in bodies.items():
            yield goal, method, statement, body
    if not stability:
        for goal, (statement, baseline, symbolic) in BLOCKS.items():
            yield goal, "manual", statement, baseline
            yield goal, "symbolic", statement, symbolic


def module_source(work, module, rows, stability):
    source = """import Timing
import Blocks
open Riscfree.RV32 Riscfree.RV32.Symbolic
open LeanRV32D LeanRV32D.Functions RV32IM
open Concrete (Snapshot)
"""
    source += OPTIONS + "set_option maxHeartbeats 200000\n"
    if stability:
        source += "attribute [-grind] BitVec.toNat_add\n"
    locations = {}
    for name, (_goal, method, statement, body) in rows:
        if method == "curated":
            source += CURATED
        locations[name] = source.count("\n") + 1
        source += f'#pilot "{name}"\ntheorem {name} {statement} := by\n'
        source += "".join(f"  {line}\n" for line in body.splitlines())
        source += "end\n\n" if method == "curated" else "\n"
    (work / f"{module}.lean").write_text(source)
    return locations


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--logs", required=True, type=Path)
    parser.add_argument("--trials", type=int, default=7)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    work, logs = args.work.resolve(), args.logs.resolve()
    (work / "proof").mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    for origin in [ROOT / "lean-toolchain", PILOT / "Timing.lean", HERE / "Blocks.lean",
                   HERE / "Witnesses.lean"]:
        (work / origin.name).write_text(origin.read_text())
    run(["lake", "build", "--rehash", "+Riscfree.RV32.SymbolicContinuation",
         "+Riscfree.RV32.Address", "+Riscfree.RV32.Decode"], ROOT, os.environ,
        logs / "imports.log")
    env = environment(work, ROOT)
    run(["lean", "--version"], work, env, logs / "version.log")
    for name in ["Timing", "Blocks"]:
        run(LEAN + ["-o", f"{name}.olean", f"{name}.lean"], work, env, logs / f"{name}.log")

    with (logs / "summary.csv").open("w", newline="") as summary, (
        logs / "trials.csv"
    ).open("w", newline="") as raw:
        summaries = csv.writer(summary)
        trials = csv.writer(raw)
        summaries.writerow(("rules", "goal", "method", "success", "lines", "characters",
                            "median_elaboration_ns", "median_replay_ns"))
        trials.writerow(("rules", "goal", "method", "trial", "elaboration_ns", "replay_ns"))
        for group in ("normal", "removed"):
            stability = group == "removed"
            variants = {f"pilot_{goal}_{method}": (goal, method, statement, body)
                        for goal, method, statement, body in attempts(stability)}
            discovery = f"Discovery_{group}"
            locations = module_source(work, discovery, variants.items(), stability)
            log = logs / f"{discovery}.log"
            result, _ = run(LEAN + [f"{discovery}.lean"], work, env, log, allow_failure=True)
            failed = error_lines(result, locations, log)
            if {name for name, _ in TIMED.findall(result.stdout)} != locations.keys():
                raise RuntimeError(f"Discovery did not reach every declaration: {log}")
            if any(variants[name][1] in {"explicit", "manual", "symbolic", "symbolic_regs"}
                   for name in failed):
                raise RuntimeError(f"A required proof failed: {log}")

            rows = []
            for trial in range(args.trials):
                names = sorted(variants.keys() - failed)
                random.Random(trial).shuffle(names)
                rows.extend((f"{name}_{trial}", variants[name]) for name in names)
            module = f"Measured_{group}"
            module_source(work, module, rows, stability)
            result, _ = run(LEAN + ["-o", f"{module}.olean", f"{module}.lean"],
                            work, env, logs / f"{module}.log")
            replay, _ = run(LEAN + ["--run", str(PILOT / "Replay.lean"), module,
                                     "--report-axioms"], work, env, logs / f"Replay_{group}.log")
            run(LEAN + ["--run", str(ROOT / "scripts/AxiomAudit.lean"), module],
                work, env, logs / f"AxiomAudit_{group}.log")
            run(LEAN + ["--run", str(ROOT / "scripts/KernelCheck.lean"), module],
                work, env, logs / f"KernelCheck_{group}.log")
            elaborated = dict(TIMED.findall(result.stdout))
            replayed = {name: (elapsed, set(axioms.removeprefix("#[").removesuffix("]").split(", ")) - {""})
                        for name, elapsed, axioms in REPLAY.findall(replay.stdout)}
            expected = {name for name, _ in rows}
            if set(elaborated) != expected or set(replayed) != expected:
                raise RuntimeError(f"Incomplete timing data for {group}")
            elaboration_times = defaultdict(list)
            replay_times = defaultdict(list)
            for name, (goal, method, _, _) in rows:
                variant, trial = name.rsplit("_", 1)
                elaboration = int(elaborated[name])
                elapsed, axioms = replayed[name]
                if method == "symbolic":
                    manual_axioms = replayed[f"pilot_{goal}_manual_{trial}"][1]
                    if axioms != manual_axioms:
                        raise RuntimeError(f"Axiom set differs from the manual proof: {name}")
                if goal in ARITHMETIC and not axioms <= STANDARD_AXIOMS:
                    raise RuntimeError(f"Unexpected arithmetic axiom: {name}")
                kernel = int(elapsed)
                elaboration_times[variant].append(elaboration)
                replay_times[variant].append(kernel)
                trials.writerow((group, goal, method, trial, elaboration, kernel))
            for name, (goal, method, _, body) in variants.items():
                success = name not in failed
                summaries.writerow((group, goal, method, int(success), len(body.splitlines()),
                                    len(body), statistics.median(elaboration_times[name]) if success else "",
                                    statistics.median(replay_times[name]) if success else ""))
            print(f"{group}: {len(variants) - len(failed)}/{len(variants)} variants closed, "
                  f"{len(rows)} declarations replayed", flush=True)

    run(LEAN + ["-DwarningAsError=true", "-o", "Witnesses.olean", "Witnesses.lean"],
        work, env, logs / "Witnesses.log")
    run(LEAN + ["--run", str(ROOT / "scripts/KernelCheck.lean"), "Witnesses"],
        work, env, logs / "KernelCheck_Witnesses.log")


if __name__ == "__main__":
    main()
