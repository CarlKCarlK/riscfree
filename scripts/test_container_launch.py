"""Check the container network policy of the starter's WSL Containers helper.

Preparation, test, and acceptance containers run without a network. The
interactive reader container runs detached on the bridge network so an AI
coding agent inside can authenticate. A fake `wslc` records each invocation,
so no container engine is needed.
"""

import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest


CONTAINER = Path(__file__).resolve().parent.parent / "starter/infrastructure/container"
IMAGE_ID = "sha256:" + "a" * 64

FAKE_WSLC = r"""#!/usr/bin/env python3
import json, os, sys
arguments = sys.argv[1:]
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write(json.dumps(arguments) + "\n")
if arguments[:2] == ["image", "inspect"]:
    print(json.dumps([{"Id": os.environ["FAKE_IMAGE_ID"]}]))
elif arguments[:2] == ["container", "inspect"]:
    existing = os.environ.get("FAKE_EXISTING")
    if not existing:
        print(f"Container '{arguments[2]}' not found.")
        sys.exit(1)
    print(existing)
elif arguments[:1] == ["run"] and "-i" in arguments:
    sys.stdin.buffer.read()
"""


class ContainerLaunch(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        fake = self.directory / "wslc"
        fake.write_text(FAKE_WSLC)
        fake.chmod(0o755)
        self.log = self.directory / "log"
        self.env = dict(os.environ, RISCFREE_WSLC=str(fake), FAKE_LOG=str(self.log),
                        FAKE_IMAGE_ID=IMAGE_ID)
        for name in ("RISCFREE_CI_RUN_ID", "RISCFREE_CI_CONTAINER_CPUS"):
            self.env.pop(name, None)

    def helper(self, *arguments, existing=None):
        env = dict(self.env)
        if existing is not None:
            env["FAKE_EXISTING"] = json.dumps([existing])
        return subprocess.run(["bash", str(CONTAINER / "wslc.sh"), *arguments],
                              capture_output=True, text=True, env=env)

    def calls(self):
        if not self.log.exists():
            return []
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def runs(self):
        return [call for call in self.calls() if call[:1] == ["run"]]

    @staticmethod
    def network(run):
        index = run.index("--network")
        return run[index + 1]

    @staticmethod
    def container(network="bridge", image=IMAGE_ID, running=False):
        return {"HostConfig": {"NetworkMode": network}, "Image": image,
                "State": {"Running": running}}

    def test_new_reader_is_detached_and_bridged(self):
        result = self.helper("start-reader", "trial", "riscfree-starter-local:alpha")
        self.assertEqual(result.returncode, 0, result.stderr)
        [run] = self.runs()
        self.assertIn("-d", run)
        self.assertNotIn("--rm", run)
        self.assertEqual(self.network(run), "bridge")
        self.assertEqual(run[run.index("--name") + 1], "trial")
        self.assertIn("trial:/workspace", run)
        self.assertIn("trial-home:/home/ubuntu", run)
        self.assertEqual(run[-3:], ["riscfree-starter-local:alpha", "sleep", "infinity"])
        self.assertIn("wslc exec -it trial bash", result.stdout)

    def test_stopped_reader_resumes_without_a_new_container(self):
        result = self.helper("start-reader", "trial", "image", existing=self.container())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.runs(), [])
        self.assertIn(["start", "trial"], self.calls())

    def test_running_reader_is_left_running(self):
        result = self.helper("start-reader", "trial", "image",
                             existing=self.container(running=True))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.runs(), [])
        self.assertNotIn(["start", "trial"], self.calls())

    def test_existing_reader_without_bridge_is_rejected(self):
        result = self.helper("start-reader", "trial", "image",
                             existing=self.container(network="none"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not on the bridge network", result.stderr)
        self.assertEqual(self.runs(), [])
        self.assertNotIn(["start", "trial"], self.calls())

    def test_existing_reader_from_another_image_is_rejected(self):
        result = self.helper("start-reader", "trial", "image",
                             existing=self.container(image="sha256:" + "b" * 64))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("uses image", result.stderr)
        self.assertNotIn(["start", "trial"], self.calls())

    def test_start_reader_requires_two_arguments(self):
        result = self.helper("start-reader", "trial")
        self.assertEqual(result.returncode, 2)
        self.assertEqual(self.calls(), [])

    def test_preparation_and_test_containers_have_no_network(self):
        source = self.directory / "source"
        source.mkdir()
        subprocess.run(["git", "-C", str(source), "init", "-q", "-b", "main"], check=True)
        (source / "README.md").write_text("fixture\n")
        subprocess.run(["git", "-C", str(source), "add", "."], check=True)
        subprocess.run(["git", "-C", str(source), "-c", "user.name=fixture", "-c",
                        "user.email=fixture@localhost", "commit", "-qm", "Fixture"], check=True)
        result = self.helper("test-volume", str(source), "image", "true")
        self.assertEqual(result.returncode, 0, result.stderr)
        runs = self.runs()
        self.assertEqual(len(runs), 2)
        for run in runs:
            self.assertEqual(self.network(run), "none")
            self.assertIn("--rm", run)

    def test_acceptance_containers_have_no_network(self):
        script = (CONTAINER / "acceptance.sh").read_text()
        engine_runs = re.findall(r'"\$cli" run\b[^\n]*', script)
        self.assertEqual(len(engine_runs), 2)
        for line in engine_runs:
            self.assertIn("--network none", line)
        self.assertNotIn("docker run", script)


if __name__ == "__main__":
    unittest.main()
