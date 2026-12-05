"""Regression tests for starter experiment generation and packaging.

Run with `just test-experiment-packages`. The composition tests use small
synthetic file sets. The export tests build the committed `popcount`
experiment from `HEAD`, so commit experiment changes before running them.
"""

import hashlib
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

# Importing the scripts must not leave bytecode beside them.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

import export_starter  # noqa: E402
import package_experiment  # noqa: E402
from export_starter import ExportError, compose_experiment  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
VERSION = (ROOT / "starter/VERSION").read_text().strip()
POPCOUNT_SOLUTION = {
    "proof/Routines/Popcount128.lean",
    "proof/Routines/Popcount128/Code.lean",
    "proof/Routines/Popcount128/Nonvacuity.lean",
}


def entry(text: str) -> tuple[bytes, bool]:
    return (text.encode(), False)


def base_files() -> dict[str, tuple[bytes, bool]]:
    return {
        "VERSION": entry("1.2.3\n"),
        "README.md": entry("Verified sample.\n"),
        "docs/guide.md": entry("Use theorem names such as `routineSailCorrect` in the registry.\n"),
        "src/lib.rs": entry("pub fn sample() {}\n"),
        "proof/Routines.lean": entry("import Routines.Sample\ndef registry := [Sample.sampleSailCorrect]\n"),
        "proof/Routines/Sample.lean": entry("theorem sampleSailCorrect : True := helperLemma\n"
                                            "private theorem helperLemma : True := trivial\n"),
        "proof/Routines/Sample/Spec.lean": entry("def Spec : Prop := True\n"),
        "proof/Routines/approved-statements.txt": entry("sample Routines.Sample.Spec 00\n"),
    }


def manifest(**changes) -> dict:
    data = {
        "title": "Sample", "description": "A sample experiment.", "starter_version": "1.2.3",
        "verdict": "correct", "publish": True, "remove": [], "solution": ["proof/Routines/Sample.lean"],
    }
    data.update(changes)
    return data


PROOF_FREE = {"proof/Routines.lean": entry("def registry := []\n"), "README.md": entry("No proof yet.\n")}


class ComposeTests(unittest.TestCase):
    def test_proof_free_removes_solution_and_applies_overrides(self) -> None:
        files, exempt = compose_experiment(base_files(), manifest(), {}, PROOF_FREE, "proof-free")
        self.assertNotIn("proof/Routines/Sample.lean", files)
        self.assertEqual(files["proof/Routines.lean"], PROOF_FREE["proof/Routines.lean"])
        self.assertEqual(files["proof/Routines/Sample/Spec.lean"], base_files()["proof/Routines/Sample/Spec.lean"])
        self.assertEqual(exempt, frozenset(PROOF_FREE))

    def test_approvals_are_identical_in_both_variants(self) -> None:
        overlay = {"proof/Routines/approved-statements.txt": entry("other Routines.Other.Spec 11\n")}
        solved, _ = compose_experiment(base_files(), manifest(), overlay, PROOF_FREE, "solved")
        proof_free, _ = compose_experiment(base_files(), manifest(), overlay, PROOF_FREE, "proof-free")
        approvals = "proof/Routines/approved-statements.txt"
        self.assertEqual(solved[approvals], proof_free[approvals])

    def test_solved_applies_remove_then_overlay(self) -> None:
        overlay = {"src/lib.rs": entry("pub fn other() {}\n"), "proof/Routines/Other.lean": entry("x\n")}
        files, exempt = compose_experiment(base_files(), manifest(remove=["proof/Routines/Sample/"],
                                                                  solution=["proof/Routines/Other.lean"]),
                                           overlay, {}, "solved")
        self.assertNotIn("proof/Routines/Sample/Spec.lean", files)
        self.assertEqual(files["src/lib.rs"], overlay["src/lib.rs"])
        self.assertIn("proof/Routines/Sample.lean", files)
        self.assertEqual(exempt, frozenset(overlay))

    def test_other_starter_version_is_refused(self) -> None:
        with self.assertRaisesRegex(ExportError, "validated against starter 1.2.2"):
            compose_experiment(base_files(), manifest(starter_version="1.2.2"), {}, PROOF_FREE, "solved")

    def test_manifest_errors(self) -> None:
        cases = [
            (dict(manifest(), extra=1), "exactly the keys"),
            (manifest(verdict="maybe"), "verdict"),
            (manifest(publish="yes"), "publish"),
            (manifest(remove=["missing/"]), "remove missing/ matches no exported file"),
            (manifest(solution=["proof/Routines/Missing.lean"]), "matches no file of the solved variant"),
            (manifest(solution=["proof/Routines/"]), "may not include"),
        ]
        for data, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(ExportError, message):
                compose_experiment(base_files(), data, {}, PROOF_FREE, "proof-free")

    def test_overlays_may_not_replace_protected_files(self) -> None:
        cases = [
            ({"VERSION": entry("9.9.9\n")}, {}, "solved/VERSION"),
            ({}, {"proof/Routines/approved-statements.txt": entry("x\n")}, "approvals"),
            ({}, {"proof/Routines/Sample.lean": entry("x\n")}, "solution path back"),
        ]
        for solved, proof_free, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(ExportError, message):
                compose_experiment(base_files(), manifest(), solved, proof_free, "proof-free")


class LeakTests(unittest.TestCase):
    def assert_leak(self, proof_free: dict, message: str) -> None:
        with self.assertRaisesRegex(ExportError, message):
            compose_experiment(base_files(), manifest(), {}, proof_free, "proof-free")

    def test_copy_under_another_name_is_refused(self) -> None:
        copy = {**PROOF_FREE, "docs/answer.lean": base_files()["proof/Routines/Sample.lean"]}
        self.assert_leak(copy, "a copy of the solution file proof/Routines/Sample.lean")

    def test_declared_solution_name_is_refused(self) -> None:
        self.assert_leak({**PROOF_FREE, "README.md": entry("Start from helperLemma.\n")},
                         "names the solution's helperLemma")

    def test_name_known_only_from_the_replaced_registry_is_refused(self) -> None:
        self.assert_leak({**PROOF_FREE, "README.md": entry("Prove sampleSailCorrect.\n")},
                         "names the solution's sampleSailCorrect")

    def test_name_used_by_kept_files_is_allowed(self) -> None:
        files = base_files()
        files["docs/guide.md"] = entry("The registry names `sampleSailCorrect`.\n")
        proof_free = {**PROOF_FREE, "README.md": entry("Prove sampleSailCorrect.\n")}
        compose_experiment(files, manifest(), {}, proof_free, "proof-free")


def export(directory: Path, *arguments: str) -> dict[str, bytes]:
    subprocess.run([sys.executable, str(ROOT / "scripts/export_starter.py"), *arguments, str(directory)],
                   check=True, capture_output=True)
    return {path.relative_to(directory).as_posix(): path.read_bytes()
            for path in directory.rglob("*") if path.is_file()}


class ExportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.scratch = tempfile.TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        self.directory = Path(self.scratch.name)

    def test_default_export_excludes_experiments(self) -> None:
        files = export(self.directory / "default")
        self.assertFalse(any(path.startswith("starter-experiments") for path in files))
        self.assertTrue(POPCOUNT_SOLUTION <= set(files))
        marker = files[export_starter.MARKER].decode()
        self.assertNotIn("experiment =", marker)
        self.assertNotIn("variant =", marker)

    def test_popcount_proof_free_and_solved(self) -> None:
        default = export(self.directory / "default")
        proof_free = export(self.directory / "proof-free", "--experiment", "popcount", "--variant", "proof-free")
        solved = export(self.directory / "solved", "--experiment", "popcount", "--variant", "solved")
        marker = export_starter.MARKER
        self.assertEqual({path: data for path, data in solved.items() if path != marker},
                         {path: data for path, data in default.items() if path != marker})
        self.assertEqual(set(default) - set(proof_free), POPCOUNT_SOLUTION)
        self.assertEqual(set(proof_free) - set(default), set())
        for path in ("proof/Routines/Popcount128/Spec.lean", "proof/Routines/approved-statements.txt",
                     "proof/Routines/Popcount128/ConcreteWitness.lean",
                     "src/lib.rs", "tests/integration.rs"):
            self.assertEqual(proof_free[path], default[path], path)
        self.assertNotIn(b"popcount128SailCorrect", b"".join(proof_free.values()))
        self.assertIn(b"def registry : List Riscfree.FixedRoutine := []", proof_free["proof/Routines.lean"])
        self.assertIn(b'experiment = "popcount"\nvariant = "proof-free"\n', proof_free[marker])
        self.assertIn(f'version = "{VERSION}"'.encode(), proof_free[marker])

    def test_unknown_experiment_is_refused(self) -> None:
        result = subprocess.run([sys.executable, str(ROOT / "scripts/export_starter.py"), "--experiment",
                                 "no-such-experiment", "--variant", "solved", str(self.directory / "out")],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("experiment.json does not exist", result.stderr)


class PackageTests(unittest.TestCase):
    def test_packages_are_reproducible_single_commit_repositories(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            results = []
            for attempt in ("first", "second"):
                commit, bundle = package_experiment.package("popcount", "proof-free", Path(scratch) / attempt)
                results.append((commit, hashlib.sha256(bundle.read_bytes()).hexdigest()))
            self.assertEqual(results[0], results[1])
            self.assertEqual(bundle.name, f"popcount-proof-free-{VERSION}.bundle")

            clone = Path(scratch) / "clone"
            subprocess.run(["git", "clone", "-q", str(bundle), str(clone)], check=True)

            def git(*arguments: str) -> str:
                return subprocess.run(["git", "-C", str(clone), *arguments], check=True,
                                      capture_output=True, text=True).stdout.strip()

            self.assertEqual(git("rev-list", "--all", "--count"), "1")
            self.assertEqual(git("rev-parse", "HEAD"), results[0][0])
            self.assertEqual(git("rev-parse", "experiment-baseline^{commit}"), results[0][0])
            self.assertEqual(git("ls-files", "proof/Routines.lean", "proof/Routines"),
                             "proof/Routines.lean\nproof/Routines/Popcount128/ConcreteWitness.lean\n"
                             "proof/Routines/Popcount128/Spec.lean\n"
                             "proof/Routines/approved-statements.txt")
            self.assertEqual(git("status", "--porcelain"), "")

    def test_existing_package_is_not_replaced(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            package_experiment.package("popcount", "proof-free", Path(scratch))
            with self.assertRaisesRegex(package_experiment.PackageError, "exists; remove it first"):
                package_experiment.package("popcount", "proof-free", Path(scratch))


if __name__ == "__main__":
    unittest.main()
