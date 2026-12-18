"""Regression tests for starter experiment generation and packaging.

Run with `just test-experiment-packages`. The composition tests use small
synthetic file sets. The export tests build the committed `popcount`
experiment from `HEAD`, so commit experiment changes before running them.
"""

import hashlib
import json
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

    def test_variants_keep_only_named_snapshots_and_proof_free_keeps_none(self) -> None:
        snapshots = export_starter.SNAPSHOTS
        base = base_files() | {
            "proof/Routines/approved-statements.txt": entry(
                "sample Routines.Sample.Spec 00\n# review-snapshot-v1 sample 00 aa\n"),
            f"{snapshots}sample/aa.json": entry('{"sources": {"proof/Routines/Sample.lean": "helperLemma"}}'),
        }
        overlay = {
            "proof/Routines/approved-statements.txt": entry(
                "other Routines.Other.Spec 11\n# review-snapshot-v1 other 11 bb\n"),
            f"{snapshots}other/bb.json": entry('{"sources": {}}'),
        }
        solved, _ = compose_experiment(base, manifest(), overlay, PROOF_FREE, "solved")
        self.assertEqual({path for path in solved if path.startswith(snapshots)}, {f"{snapshots}other/bb.json"})
        proof_free, _ = compose_experiment(base, manifest(), overlay, PROOF_FREE, "proof-free")
        self.assertFalse(any(path.startswith(snapshots) for path in proof_free))
        self.assertEqual(proof_free["proof/Routines/approved-statements.txt"],
                         solved["proof/Routines/approved-statements.txt"])

    def test_proof_free_overlay_may_not_add_a_snapshot(self) -> None:
        overlay = PROOF_FREE | {f"{export_starter.SNAPSHOTS}sample/aa.json": entry("{}")}
        with self.assertRaisesRegex(ExportError, "an approval snapshot"):
            compose_experiment(base_files(), manifest(), {}, overlay, "proof-free")

    def test_solution_names_quoted_in_a_snapshot_stay_secret(self) -> None:
        snapshot = f"{export_starter.SNAPSHOTS}sample/aa.json"
        base = base_files() | {snapshot: entry('{"sources": {"x": "helperLemma"}}')}
        overlay = PROOF_FREE | {"docs/hint.md": entry("Try helperLemma.\n")}
        with self.assertRaisesRegex(ExportError, "helperLemma"):
            compose_experiment(base, manifest(), {}, overlay, "proof-free")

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
        self.assertNotIn("docs/worked-counterexample.md", files)
        self.assertIn("docs/specification-metaprompter.md", files)
        self.assertIn("proof/Riscfree/RV32/FirstReturn.lean", files)
        self.assertEqual({path for path in files if path.startswith("proof/Riscfree/Spec/")},
                         {"proof/Riscfree/Spec/RustRV32ABI.lean"})
        self.assertFalse(any(path.startswith("proof/Routines/Composition/") for path in files))
        self.assertFalse(any("CellInit" in path or "CellInc" in path for path in files))
        self.assertFalse(any(path.startswith("proof/Routines/") and "BoundedVec" in path for path in files))
        self.assertTrue(POPCOUNT_SOLUTION <= set(files))
        marker = files[export_starter.MARKER].decode()
        self.assertNotIn("experiment =", marker)
        self.assertNotIn("variant =", marker)

    def test_check_contents_rejects_worked_counterexample_and_boundedvec_lean(self) -> None:
        base = base_files()
        with self.assertRaisesRegex(ExportError, "worked-counterexample.md"):
            export_starter.check_contents(base | {"docs/worked-counterexample.md": entry("solution\n")})
        for path in ("proof/Routines/BoundedVecU32Insert/Spec.lean", "proof/Riscfree/Spec/BoundedVec.lean"):
            with self.subTest(path=path), self.assertRaisesRegex(ExportError, "BoundedVec"):
                export_starter.check_contents(base | {path: entry("def s := 0\n")})

    def test_large_snapshot_limit_requires_a_checksummed_approval_reference(self) -> None:
        approval = f"sample Routines.Sample.Spec {'0' * 64}"

        def snapshot(size: int, quoted_source: str = "") -> tuple[str, tuple[bytes, bool], str]:
            contents = entry(json.dumps({"approval": approval, "sources": {"Spec.lean": "!" * size + quoted_source}}))
            checksum = hashlib.sha256(contents[0]).hexdigest()
            path = f"{export_starter.SNAPSHOTS}sample/{checksum}.json"
            pointer = f"{export_starter.SNAPSHOT_COMMENT}sample {'0' * 64} {checksum}"
            return path, contents, pointer

        path, contents, pointer = snapshot(export_starter.MAX_FILE_BYTES)
        approved = {export_starter.APPROVALS: entry(f"{approval}\n{pointer}\n")}
        export_starter.check_contents(approved | {path: contents})
        rejects = [
            {path: contents},
            {export_starter.APPROVALS: entry(pointer), path: contents},
            {export_starter.APPROVALS: entry(approval), path: contents},
            approved | {path: (contents[0] + b"\n", False)},
            approved | {"docs/oversized.json": contents},
        ]
        for index, files in enumerate(rejects):
            with self.subTest(case=index), self.assertRaisesRegex(ExportError, "1048576-byte limit"):
                export_starter.check_contents(files)

        path, contents, pointer = snapshot(export_starter.MAX_APPROVAL_SNAPSHOT_BYTES)
        with self.assertRaisesRegex(ExportError, "2097152-byte limit"):
            export_starter.check_contents({export_starter.APPROVALS: entry(f"{approval}\n{pointer}"), path: contents})

        path, contents, pointer = snapshot(export_starter.MAX_FILE_BYTES, "/Users/example")
        with self.assertRaisesRegex(ExportError, "absolute local path"):
            export_starter.check_contents({export_starter.APPROVALS: entry(f"{approval}\n{pointer}"), path: contents})

    def test_check_catalog_rejects_solved_and_bounded_vec(self) -> None:
        with self.assertRaisesRegex(ExportError, "forbidden variant 'solved'"):
            export_starter.check_catalog({"experiments": [{"name": "popcount", "variants": {"solved": {}}}]})
        with self.assertRaisesRegex(ExportError, "forbidden experiment 'bounded-vec'"):
            export_starter.check_catalog({"experiments": [{"name": "bounded-vec", "variants": {"proof-free": {}}}]})

    def test_popcount_proof_free_and_solved(self) -> None:
        default = export(self.directory / "default")
        proof_free = export(self.directory / "proof-free", "--experiment", "popcount", "--variant", "proof-free")
        solved = export(self.directory / "solved", "--experiment", "popcount", "--variant", "solved")
        marker, catalog = export_starter.MARKER, export_starter.CATALOG
        # Only the default export carries the catalog and source-only patches.
        default_only = {catalog} | {path for path in default
                                   if path.startswith(f"{export_starter.SOURCE_EXAMPLES}/")}
        self.assertEqual({path: data for path, data in solved.items() if path != marker},
                         {path: data for path, data in default.items() if path not in default_only | {marker}})
        snapshots = {path for path in default if path.startswith(export_starter.SNAPSHOTS)}
        self.assertTrue(snapshots)
        self.assertEqual(set(default) - set(proof_free), POPCOUNT_SOLUTION | default_only | snapshots)
        self.assertEqual(set(proof_free) - set(default), set())
        for path in ("proof/Routines/Popcount128/Spec.lean", "proof/Routines/approved-statements.txt",
                     "proof/Routines/Popcount128/ConcreteWitness.lean",
                     "src/lib.rs", "tests/integration.rs"):
            self.assertEqual(proof_free[path], default[path], path)
        self.assertNotIn(b"popcount128SailCorrect", b"".join(proof_free.values()))
        self.assertIn(b"def registry : List Riscfree.FixedRoutine := []", proof_free["proof/Routines.lean"])
        self.assertIn(b'experiment = "popcount"\nvariant = "proof-free"\n', proof_free[marker])
        self.assertIn(f'version = "{VERSION}"'.encode(), proof_free[marker])

    def test_source_example_leaves_lean_unchanged_and_refuses_rust_edits(self) -> None:
        checkout = self.directory / "source-example"
        baseline = export(checkout)
        patch = f"{export_starter.SOURCE_EXAMPLES}/boundedvec.patch"
        self.assertIn(patch, baseline)
        expected_dir = ROOT / "starter-source-examples/boundedvec"
        expected = {path.relative_to(expected_dir).as_posix(): path.read_bytes()
                    for path in expected_dir.rglob("*") if path.is_file()}
        export_starter.package_git(checkout, "init", "-q", "-b", "main")
        export_starter.package_git(checkout, "add", "-A")
        index = export_starter.package_git(checkout, "write-tree")
        rust = checkout / "src/lib.rs"
        rust.write_bytes(baseline["src/lib.rs"] + b"\n// Local reader change.\n")
        rejected = subprocess.run(["just", "example", "boundedvec"], cwd=checkout, capture_output=True)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertTrue(rust.read_bytes().endswith(b"// Local reader change.\n"))
        rust.write_bytes(baseline["src/lib.rs"])
        subprocess.run(["just", "example", "boundedvec"], cwd=checkout, check=True, capture_output=True)
        repeated = subprocess.check_output(["just", "example", "boundedvec"], cwd=checkout, text=True)
        self.assertIn("already applied", repeated)
        changes = export_starter.package_git(checkout, "diff", "--name-only").splitlines()
        changes += export_starter.package_git(checkout, "ls-files", "--others", "--exclude-standard").splitlines()
        self.assertEqual(sorted(changes), ["src/lib.rs", "tests/integration.rs"])
        self.assertEqual(export_starter.package_git(checkout, "write-tree"), index)
        for obsolete in ("src/bounded_vec.rs", "src/pair.rs", "tests/ownership.rs",
                         "infrastructure/scripts/run_panic_cases.py"):
            self.assertFalse((checkout / obsolete).exists(), obsolete)
        for path in changes:
            self.assertEqual((checkout / path).read_bytes(), expected[path], path)
        for path, content in baseline.items():
            if path.startswith(("proof/", "infrastructure/emulator/")):
                self.assertEqual((checkout / path).read_bytes(), content, path)

    def test_unknown_experiment_is_refused(self) -> None:
        result = subprocess.run([sys.executable, str(ROOT / "scripts/export_starter.py"), "--experiment",
                                 "no-such-experiment", "--variant", "solved", str(self.directory / "out")],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("experiment.json does not exist", result.stderr)


class CatalogTests(unittest.TestCase):
    def test_catalog_commits_match_packages_and_omit_verdicts_and_solved(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            files = export(Path(scratch) / "default")
            catalog = json.loads(files[export_starter.CATALOG])
            self.assertEqual(catalog["starter_version"], VERSION)
            self.assertEqual(catalog["release_assets"],
                             f"https://github.com/CarlKCarlK/riscfree-starter/releases/download/v{VERSION}/")
            entries = {entry["name"]: entry for entry in catalog["experiments"]}
            self.assertIn("popcount", entries)
            self.assertNotIn("bounded-vec", entries)
            self.assertNotIn("verdict", json.dumps(catalog))
            for name, entry_data in entries.items():
                self.assertEqual(list(entry_data["variants"]), ["proof-free"], name)
            commit, bundle = package_experiment.package("popcount", "proof-free", Path(scratch) / "packages")
            self.assertEqual(entries["popcount"]["variants"]["proof-free"],
                             {"bundle": bundle.name, "commit": commit})

    def test_release_packages_only_cataloged_proof_free_variants(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            output = Path(scratch) / "release"
            package_experiment.release(output)
            sums = (output / "SHA256SUMS").read_text().splitlines()
            names = sorted(line.split("  ")[1] for line in sums)
            self.assertIn(f"popcount-proof-free-{VERSION}.bundle", names)
            self.assertFalse(any("-solved-" in name for name in names), names)
            self.assertFalse(any(name.startswith("bounded-vec-") for name in names), names)
            for line in sums:
                digest, name = line.split("  ")
                self.assertEqual(hashlib.sha256((output / name).read_bytes()).hexdigest(), digest)
            self.assertFalse((output / ".default").exists())


class SelectTests(unittest.TestCase):
    """The starter's `just experiment`, run from an exported checkout."""

    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.workspace = Path(scratch.name) / "workspace"
        self.starter = self.workspace / "riscfree-starter"
        export(self.starter)
        _, self.bundle = package_experiment.package("popcount", "proof-free", Path(scratch.name) / "packages")
        self.script = self.starter / "infrastructure/scripts/select_experiment.py"

    def select(self, *arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(self.script), *arguments],
                              capture_output=True, text=True, check=False)

    def test_list_names_experiments_without_verdicts(self) -> None:
        result = self.select()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("popcount:", result.stdout)
        self.assertNotIn("incorrect", result.stdout)

    def test_create_from_bundle_checks_commit_and_warns_about_neighbors(self) -> None:
        result = self.select("popcount", "--bundle", str(self.bundle))
        self.assertEqual(result.returncode, 0, result.stderr)
        checkout = self.workspace / "popcount"
        self.assertTrue((checkout / "proof/Routines/Popcount128/Spec.lean").is_file())
        self.assertFalse((checkout / "proof/Routines/Popcount128.lean").exists())
        remotes = subprocess.run(["git", "-C", str(checkout), "remote"], capture_output=True, text=True, check=True)
        self.assertEqual(remotes.stdout, "")
        self.assertIn(str(self.starter), result.stderr)
        self.assertEqual(sorted(path.name for path in self.workspace.iterdir()), ["popcount", "riscfree-starter"])

    def test_wrong_commit_or_variant_bundle_is_refused_without_leftovers(self) -> None:
        catalog_path = self.starter / "infrastructure/experiments.json"
        catalog = json.loads(catalog_path.read_text())
        popcount = next(entry for entry in catalog["experiments"] if entry["name"] == "popcount")
        popcount["variants"]["proof-free"]["commit"] = "0" * 40
        catalog_path.write_text(json.dumps(catalog))
        result = self.select("popcount", "--bundle", str(self.bundle))
        self.assertEqual(result.returncode, 1)
        self.assertIn("not the catalog's", result.stderr)
        self.assertEqual([path.name for path in self.workspace.iterdir()], ["riscfree-starter"])

    def test_solved_is_refused(self) -> None:
        result = self.select("popcount", "solved", "--bundle", str(self.bundle))
        self.assertEqual(result.returncode, 2)
        self.assertIn("solved variants are not available", result.stderr)
        self.assertEqual([path.name for path in self.workspace.iterdir()], ["riscfree-starter"])

    def test_existing_destination_and_unknown_names_are_refused(self) -> None:
        (self.workspace / "popcount").mkdir()
        self.assertIn("already exists", self.select("popcount", "--bundle", str(self.bundle)).stderr)
        self.assertIn("no experiment 'missing'", self.select("missing").stderr)
        self.assertEqual(self.select("popcount", "finished").returncode, 2)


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
