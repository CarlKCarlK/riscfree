"""Exercise the standalone project and advisory export on a disposable Git tree."""

from hashlib import sha256
import json
import os
from pathlib import Path
import pty
import select
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile


SCRIPTS = Path(__file__).resolve().parent.parent / "starter/infrastructure/scripts"


class ReaderWorkflow(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.project = self.directory / "starter"
        self.project.mkdir()
        self.git(self.project, "init", "-q", "-b", "main")
        for name, contents in {
            ".gitattributes": "private.txt export-ignore\nsource.txt export-subst\n",
            "source.txt": "$Format:%H$\n",
            "private.txt": "committed contents\n",
            "src/lib.rs": "pub fn sample() {}\n",
            "tests/integration.rs": "// Test cases\n",
            "src/credentials.rs": "// private fixture\n",
            "docs/question.md": "# Draft question\n",
            "proof/Routines/Example/Spec.lean": "-- Example statement\n",
            "proof/Routines/approval-snapshots/example/review.txt": "private snapshot\n",
            "infrastructure/RISCFREE_EXPORT.toml": 'version = "0.1.10"\n',
        }.items():
            path = self.project / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(contents)
        self.git(self.project, "add", ".")
        self.commit("Fixture")
        (self.project / "src/lib.rs").write_text("pub fn sample() { /* follow-up */ }\n")
        self.git(self.project, "add", "src/lib.rs")
        self.commit("Preserve this committed work")
        self.git(self.project, "tag", "experiment-baseline")
        self.git(self.project, "remote", "add", "origin", "https://example.invalid/starter")

    @staticmethod
    def git(directory, *arguments):
        return subprocess.check_output(["git", "-C", str(directory), *arguments], text=True).strip()

    def commit(self, message):
        self.git(self.project, "-c", "user.name=Workflow fixture", "-c",
                 "user.email=fixture@localhost", "commit", "-qm", message)

    def invoke(self, script, *arguments):
        return subprocess.run([sys.executable, "-B", str(SCRIPTS / script), *map(str, arguments)],
                              cwd=self.project, capture_output=True, text=True)

    def test_standalone_copies_tree_without_commit_graph(self):
        standalone = self.directory / "new project"
        result = self.invoke("standalone_project.py", standalone)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.git(standalone, "rev-parse", "HEAD^{tree}"),
                         self.git(self.project, "rev-parse", "HEAD^{tree}"))
        self.assertEqual(self.git(standalone, "for-each-ref", "--format=%(refname)"), "refs/heads/main")
        self.assertEqual(self.git(standalone, "rev-list", "--all", "--count"), "1")
        self.assertEqual(self.git(standalone, "remote"), "")
        self.assertFalse((standalone / ".git/objects/info/alternates").exists())
        original = self.git(self.project, "rev-parse", "HEAD")
        lookup = subprocess.run(["git", "-C", str(standalone), "cat-file", "-e", original],
                                capture_output=True)
        self.assertNotEqual(lookup.returncode, 0)
        self.assertEqual(self.git(self.project, "rev-parse", "HEAD"), original)
        self.assertEqual(self.git(self.project, "remote"), "origin")
        second = self.invoke("standalone_project.py", standalone)
        self.assertNotEqual(second.returncode, 0)

    def test_retirement_requires_confirmation_and_archives_the_record(self):
        approvals = self.project / "proof/Routines/approved-statements.txt"
        record = f"sample Routines.Sample.Spec {'1' * 64}"
        checksum = "2" * 64
        snapshot = approvals.parent / "approval-snapshots/sample" / f"{checksum}.json"
        snapshot.parent.mkdir(parents=True)
        snapshot.write_text("{}")
        original = f"{record}\n# review-snapshot-v1 sample {'1' * 64} {checksum}\n".encode()
        approvals.write_bytes(original)
        refused = subprocess.run([sys.executable, "-B", str(SCRIPTS / "review_statement.py"),
                                  "retire", "sample"], cwd=self.project, input=b"",
                                 capture_output=True)
        self.assertNotEqual(refused.returncode, 0)
        self.assertEqual(approvals.read_bytes(), original)
        terminal, child = pty.openpty()
        try:
            with subprocess.Popen([sys.executable, "-B", str(SCRIPTS / "review_statement.py"),
                                   "retire", "sample"], cwd=self.project,
                                  stdin=child, stdout=child, stderr=child) as process:
                try:
                    output = b""
                    while b"type sample:" not in output:
                        ready, _, _ = select.select([terminal], [], [], 5)
                        self.assertTrue(ready, output)
                        output += os.read(terminal, 4096)
                    os.write(terminal, b"sample\n")
                    self.assertEqual(process.wait(timeout=5), 0)
                finally:
                    if process.poll() is None:
                        process.kill()
        finally:
            os.close(child)
            os.close(terminal)
        self.assertEqual(approvals.read_text(), f"# retired-approval-v1 {record} {checksum}\n")
        self.assertTrue(snapshot.is_file())

    def test_advice_uses_small_default_and_explicit_files(self):
        destination = self.directory / "advice.zip"
        logs = self.project / "target/checks/logs/verification"
        logs.mkdir(parents=True)
        (logs / "routine-checks.log").write_text("Verification diagnostic\n")
        (logs / "unrelated.log").write_text("Unrelated output\n")
        (logs / "checked-executable").write_bytes(b"\0ELF")
        result = self.invoke("export_advice.py", destination, "--question", "Review the behavior?",
                             "--include", "docs/question.md", "--logs", "target/checks/logs/verification")
        self.assertEqual(result.returncode, 0, result.stderr)
        with ZipFile(destination) as archive:
            manifest = json.loads(archive.read("review.json"))
            expected = {"project/src/lib.rs", "project/tests/integration.rs", "project/docs/question.md",
                        "project/target/checks/logs/verification/routine-checks.log"}
            self.assertEqual(set(archive.namelist()), expected | {"review.json"})
            for name in expected:
                self.assertEqual(sha256(archive.read(name)).hexdigest(), manifest["sha256"][name])
        previous = destination.read_bytes()
        duplicate = self.invoke("export_advice.py", destination, "--question", "Do not replace")
        self.assertNotEqual(duplicate.returncode, 0)
        self.assertEqual(destination.read_bytes(), previous)

    def test_advice_rejects_sensitive_or_linked_explicit_paths(self):
        hidden_key = self.project / "docs/sensitive.txt"
        hidden_key.write_text("-----BEGIN PRIVATE KEY-----\nfixture\n")
        (self.project / "docs/linked.txt").symlink_to(hidden_key)
        for path in ("docs/linked.txt", "src/credentials.rs", "docs/sensitive.txt",
                     "proof/Routines/approval-snapshots/example/review.txt"):
            with self.subTest(path=path):
                destination = self.directory / "refused.zip"
                result = self.invoke("export_advice.py", destination, "--question", "Review?",
                                     "--include", path)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(destination.exists())


if __name__ == "__main__":
    unittest.main()
