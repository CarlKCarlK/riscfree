# Local starter CI

From the desktop, send a committed revision to the laptop and run the
host checks followed by AMD64 image acceptance. The laptop prints
the exact commit, results, and log directory.

```sh
just laptop-ci
just laptop-ci --revision starter-local-ci all --full
just laptop-ci --revision HEAD verify
just laptop-ci --revision HEAD image
just laptop-ci --revision HEAD fresh
```

The launcher uses the laptop's pinned SSH host key and existing identity in
~/.ssh/rsb-amd. It transfers Git objects directly to a private repository
on the laptop. By default, the desktop's HEAD supplies the committed CI tooling.
Use `--runner` to select a different tooling revision. The revision under test
has a separate checkout and can predate the CI scripts. Each run
keeps the SSH connection attached. Ctrl-C closes the connection's input and
waits for cleanup. The laptop also cancels on disconnect or if its heartbeat
expires. A single launcher invocation owns the laptop's dispatch checkout.

## Laptop prerequisites and caches

The laptop needs WSL Containers, installed Lean and Rust toolchains,
just, Git, GNU time, binutils, QEMU, and Python 3 with PyYAML
(python3-yaml on Ubuntu). Its Linux filesystem holds private checkouts and
builds under ~/.cache/riscfree-starter-local-ci/. WSL Containers
keeps its own image layers. The image context is a small temporary copy
on the laptop's Windows disk, which BuildKit can read via SSH.

The host test job and proof job use separate checkouts and run serially.
One laptop invocation owns the heavy-build lock at a time. Cargo targets and Lake
dependencies and artifacts survive compatible source changes. A change to
Lake configuration or the proof module path set selects a new proof cache.
The runner reuses the Bash check steps from the hosted workflow and the
same recipes and scripts. Review the local step selection when hosted steps
are added or renamed.

```sh
just laptop-ci --cache december-baseline all --cold --repeat-build
just laptop-ci --cache december-baseline all
```

Use an unused cache name for a cold host measurement, then reuse it for the
warm measurement. Both runs use installed toolchains and existing Mathlib
and Cargo downloads. The image option --cold disables layer reuse for the
full build. Add `--repeat-build` to time a second image build with the same
export before running acceptance. Every image acceptance run starts with a new reader volume.
Per-step logs and timings.tsv are under ~/deldir/riscfree-starter-local-ci/
on the laptop. A failed job prints the location of its retained scratch
workspace. The image acceptance report includes first and warm reader
verification times.

The laptop launcher also samples the Windows ACPI CPUZ thermal zone every
ten seconds and reports its peak and average when the run ends. The raw
samples are in temperature-<run-id>.tsv alongside the laptop logs.
The runner cancels the job if CPUZ remains above 95°C for 30 seconds.
A run requires a working sensor at startup and stops if readings remain
unavailable for 30 seconds while it is running.

The verify mode runs the hosted Rust and QEMU cases, reproducible export
check, Lean and linked-ELF checks (including the three concrete
counterexample fixtures), starter setup, proof and native tests, and
negative regressions. Add --full for independent kernel replay of
the source and starter proofs. The fresh mode runs the hosted
fresh-clone tests, including replay and proof reset, with a new clone
each time. Use `--jobs N` to override the default of eight logical processors for
Linux host jobs and container acceptance. WSL Containers applies a separate
session CPU limit to image builds through `session.cpuCount` in its Windows
settings. The launcher does not edit that file or the Windows power plan.
`verify --seed-lake PATH` copies
locked Lake packages from an idle checkout on the laptop.

## Container acceptance and reader experiments

The same starter Dockerfile builds the local AMD64 image, with the hosted
two-UID toolchain smoke check. Both container engines use the same
acceptance script. With WSL Containers, a Git bundle feeds a named Linux
volume, where the script checks real Linux ownership, the private home,
offline tools, verification, and the expected rejections.

On the laptop, run the reader recipe from the dispatch checkout for the
tooling revision and point it at the selected source. The default image tag is starter-local-ci.

```sh
cd ~/.cache/riscfree-starter-local-ci/dispatch
just local-ci --source ../selected reader try-a
just local-ci --source ../selected reader try-b
```

Each experiment has its own container, workspace volume, and home volume.
Reusing a name resumes its checkout, build caches, and agent sign-ins.
Images use riscfree-starter-local:<tag>, and reader containers and volumes
use riscfree-starter-local-ci-reader-<name>. Set --tag when opening a
reader for a differently tagged image. Attach with the printed
`wslc exec -it <name> bash` command or from VS Code.

### Container network policy

Interactive reader containers run detached (`-d`, `sleep infinity`) on the
bridge network so AI coding agents inside can authenticate. WSL Containers
cannot connect an existing `--network none` container to the bridge, so the
reader container must be created bridged. Offline acceptance tests and
temporary preparation containers, such as volume cloning, Git cleanup, and
disposable test volumes, use `--network none`.

Start reader containers only through `wslc.sh start-reader <name> <image>`.
It resumes an existing reader only if that container is bridged and uses
the requested image. The reader recipe uses it, and so does
`scripts/start-reader-alpha.sh <identity file> <prefix> <trial>`, which
starts a fresh trial from a locally tagged reader alpha after checking the
image ID and the one-commit checkout. `scripts/test_container_launch.py`
checks the policy with a fake container engine. The Docker engine's reader
uses the same flags but does not resume; restart an existing Docker reader
with `docker start <name>`.

### Updating a running reader's shared infrastructure

Deliver shared infrastructure changes to a running reader without
discarding its work or exposing solutions:

```sh
python3 scripts/reader_update.py <alpha base checkout> <old source revision> \
    <new source revision> ~/deldir/<folder>/reader-update-<revision>
```

The script exports both revisions and keeps changed files under
`proof/Riscfree/` and `docs/` only. It skips routine proofs,
specifications, approvals, experiment packages, solutions, and the export
manifest, and lists each skipped path. It refuses a file that the alpha base
customized. The output is a one-commit `reader-update.patch` for `git am`,
plus a manifest with hashes. A patch also applies to a standalone project
whose history was rewritten. Dry-run it on a throwaway reader started from
the same identity with `scripts/start-reader-alpha.sh`, then give the owner
the hash-checked apply command. Run full acceptance in parallel; it is not
on the reader's critical path.

To run the same checks directly from a checkout on the laptop, use
just local-ci all. The Docker backend remains available for direct
local runs with just local-ci image --engine docker.
