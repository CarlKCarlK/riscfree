# Local starter CI

For release priorities, alpha acceptance, and reader experiments, see
[starter workflow](starter-workflow.md). This runbook describes the
existing runner and the owner's two-machine development environment.
Use the runner from a starter source revision that contains `scripts/ci/`,
such as the 0.1.5 source revision `e6c94b6`. The main repository checkout
does not include the runner. The source revision under test must support
the selected mode, including the workflow steps and export recipes it uses.

From the desktop, send a committed revision to the laptop and run the
host checks followed by AMD64 image acceptance. The laptop prints
the exact commit, results, and log directory.

```sh
just laptop-ci
just laptop-ci --revision HEAD all --full
just laptop-ci --revision HEAD verify
just laptop-ci --revision HEAD image
just laptop-ci --revision HEAD fresh
```

The default `all` mode runs `verify`, then `image` if verification passes.
Use `fresh` separately for fresh-clone verification, kernel replay, and
proof reset outside the image acceptance suite.

The launcher uses the laptop's pinned SSH host key and existing identity in
`~/.ssh/rsb-amd`. It transfers Git objects directly to a private repository
on the laptop. By default, the desktop's HEAD supplies the committed CI tooling.
Use `--runner` to select a different tooling revision. The revision under test
has a separate checkout and can predate the CI scripts. Each run
keeps the SSH connection attached. Ctrl-C closes the connection's input and
waits for cleanup. The laptop also cancels on disconnect or if its heartbeat
expires. A single launcher invocation owns the laptop's dispatch checkout.

## Machine setup and access

The desktop runs WSL2 Ubuntu and WSL Containers (`wslc`); the HP ZBook
Ultra laptop has 128 GB physical RAM, 32 logical processors, and about
86 GiB available to WSL. The two machines have a 2.5 Gbit/s network link.
Use the laptop for heavy production builds when the desktop is needed for
reader experiments. Docker Desktop need not be running when using WSL
Containers. Do not start another container engine just to run the existing
workflow.

The installed runner and its pinned SSH configuration are the preferred
interface. For manual status probes, the laptop's Windows SSH shell is
`cmd`; send a script through standard input to WSL rather than nesting
shell quotations. Consult the runner or the current laptop handoff for
its configured host, identity, and host-key file. Do not disable host-key
checking or copy credentials into the repository. Keep long remote work
attached to a live SSH/WSL client; detached `nohup`/`setsid` jobs have
previously died when WSL stopped after the client exited.

The owner has disabled AC processor boost, automatic AC sleep, and
automatic AC hibernation on the laptop. The display may turn off after
three minutes. Lid closure hibernates on both AC and battery. Do not
change these settings without permission. Keep the laptop plugged in
and its lid open during heavy work. The owner selected this configuration
after observing excessive temperatures with boost enabled and a separate
Modern Standby display-wake failure. Do not assume that the latter was
caused by heat.

## Shared laptop reservation

Read `~/deldir/riscfree-starter-local-ci/laptop-handoff.md` on the desktop
before starting a heavy job. Record the owner, exact revision, scope,
active job/log location, and reservation. Update the handoff on completion.
Lightweight status probes may run during another agent's reservation.
Do not run competing heavy builds or overwrite the dispatch checkout.

The runner acquires the shared laptop lock automatically. For manual heavy
work on the laptop, use the same lock for the entire workload, for example:

```sh
flock -n "$HOME/.cache/riscfree-starter-local-ci/build.lock" <command>
```

Here `<command>` is a placeholder for the actual command and arguments.
Manual heavy work also needs the existing thermal safeguards; prefer the
runner rather than bypassing them. Do not acquire an outer copy of the
lock around the launcher itself.

## Laptop prerequisites and caches

The laptop needs WSL Containers, installed Lean and Rust toolchains,
just, Git, GNU time, binutils, QEMU, and Python 3 with PyYAML
(python3-yaml on Ubuntu). Its Linux filesystem holds private checkouts and
builds under `~/.cache/riscfree-starter-local-ci/`. WSL Containers
keeps its own image layers. For WSL Containers, the runner stages the
export as a temporary Windows-local build context for the BuildKit session.

The host test job and proof job use separate checkouts and run serially.
One laptop invocation owns the heavy-build lock at a time. Cargo targets
and Lake dependencies and artifacts survive compatible source changes.
The proof cache key includes toolchain and Lake pins, relevant build and
workflow files, and the proof module paths.
The runner reuses the Bash check steps from the hosted workflow and the
same recipes and scripts. Review the local step selection when hosted steps
are added or renamed.

```sh
just laptop-ci --cache december-baseline all --cold --repeat-build
just laptop-ci --cache december-baseline all
```

Use an unused cache name for a cold host measurement, then reuse it for the
warm measurement. Both runs use installed toolchains and existing Mathlib
and Cargo downloads. The image option `--cold` disables layer reuse for the
full build. Add `--repeat-build` to time a second image build with the same
export before running acceptance. Each image acceptance run starts with a
fresh checkout in a new WSL Containers volume or a host checkout with Docker.
Per-step logs and `timings.tsv` are under `~/deldir/riscfree-starter-local-ci/`
on the laptop. A failed job prints the location of its retained scratch
workspace. The image acceptance report includes first and warm reader
verification times. Keep optional benchmarks off the release critical path.

The laptop launcher also samples the Windows ACPI CPUZ thermal zone every
ten seconds and reports its peak and average when the run ends. The raw
samples are in `temperature-<run-id>.tsv` alongside the laptop logs.
The runner cancels the job if CPUZ remains above 95°C for 30 seconds.
A run requires a working sensor at startup and stops if readings remain
unavailable for 30 seconds while it is running. These are ACPI readings,
not necessarily direct CPU die temperature measurements.

The `verify` mode runs the hosted Rust and QEMU cases, reproducible export
check, and Lean and linked-ELF checks, plus starter verification, native
tests, and negative regressions. The runner also runs the linked-call and
concrete counterexample checks when the selected source workflow includes
the corresponding steps. Add `--full` for independent kernel replay of
the source and starter proofs. The `fresh` mode
runs the hosted fresh-clone tests, including replay and proof reset, with
a new clone each time. Use `--jobs N` to override the default of eight
logical processors for Linux host jobs and container acceptance. WSL
Containers applies a separate session CPU limit to image builds through
`session.cpuCount` in its Windows settings. The launcher does not edit
that file or the Windows power plan. `verify --seed-lake PATH` can seed
an unpopulated proof cache from an idle checkout on the laptop. The runner
checks the Lean toolchain and Lake manifest before copying dependencies,
checks compatibility separately before copying project artifacts, and
runs Lean with input rehashing.

To run the exact committed production image candidate from a checkout
containing the runner, use the following pattern (replace the variables
with the actual full source SHA, tooling SHA, and unique candidate tag):

```sh
python3 -B scripts/ci/remote.py --revision "$source_sha" \
    --runner "$runner_sha" image --tag "$candidate_tag"
```

Check the runner's help on the selected revision before using unfamiliar
options. The local and hosted jobs should test the same committed source;
start them concurrently subject to the shared resource and release-ref
constraints in the workflow document.

## Container acceptance and reader experiments

The same starter Dockerfile builds the local AMD64 image, with the hosted
two-UID toolchain smoke check. Both container engines use the same
acceptance script. With WSL Containers, a Git bundle feeds a named Linux
volume, where the script checks real Linux ownership, the private home,
offline tools, verification, and the expected rejections.

On the laptop, set `tooling_checkout` and `source_checkout` to absolute
paths and `candidate_tag` to the tag suffix of the matching image. Run the
reader recipe from a stable checkout of the tooling
revision and use a separate checkout of the exact source commit matching
the image. The SSH launcher repoints `dispatch` and `selected` on each run,
so those paths can refer to a different candidate later. If `--tag` is
omitted, the recipe uses `starter-local-ci`.

```sh
cd "$tooling_checkout" || exit 1
just local-ci --source "$source_checkout" reader --tag "$candidate_tag" try-a
just local-ci --source "$source_checkout" reader --tag "$candidate_tag" try-b
```

Each experiment has its own container, workspace volume, and home volume.
Reusing a name resumes its checkout, build caches, and agent sign-ins.
Images use `riscfree-starter-local:<tag>`, and reader containers and
volumes use `riscfree-starter-local-ci-reader-<name>`. Use a fresh name for
a new baseline. Attach with the printed `wslc exec -it <name> bash` command
or from VS Code. The reader recipe commits a regenerated export
locally, so the commit SHA can differ from the standalone export commit.
Before starting the experiment, check the source commit in
`infrastructure/RISCFREE_EXPORT.toml` and compare the tracked file contents
against the reviewed export.

To run the same checks directly from a checkout on the laptop, use
`just local-ci all`. The Docker backend remains available for direct
local runs with `just local-ci image --engine docker`.
For heavy work, prefer the SSH launcher, which adds the thermal guard.
Direct `just local-ci` runs take the build lock and need separate thermal
monitoring.

### Container network policy

Interactive reader containers run detached (`-d`, `sleep infinity`) on the
bridge network so AI coding agents inside can authenticate. WSL Containers
cannot connect an existing `--network none` container to the bridge, so the
reader container must be created bridged. Offline acceptance tests and
temporary preparation containers, such as volume cloning, Git cleanup, and
disposable test volumes, use `--network none`.

On starter source revisions from `3a04580`, start reader containers only
through `starter/infrastructure/container/wslc.sh start-reader <name> <image>`.
It resumes an existing reader only if that container is bridged and uses
the requested image. The reader recipe uses it, and so does
`scripts/start-reader-alpha.sh <identity file> <prefix> <trial>`, which
starts a fresh trial from a locally tagged reader alpha after checking the
image ID and the one-commit checkout. Use it instead of a hand-written
per-alpha launcher. `scripts/test_container_launch.py` checks the policy
with a fake container engine. The Docker engine's reader uses the same
flags but does not resume; restart an existing Docker reader with
`docker start <name>`.

### Disposable desktop checks

Use a unique workspace volume for each smoke check. The image acceptance
script already removes its temporary WSL Containers workspace. On starter
source revisions containing the `test-volume` helper, run an exact
committed standalone export against an existing local image as follows:

```bash
export RISCFREE_WSLC='/mnt/c/Program Files/WSL/wslc.exe'
starter/infrastructure/container/wslc.sh test-volume "$export_checkout" "$image" just verify
```

The helper clones into a new volume and removes it after the check
succeeds. On failure it reports the volume name for diagnosis. The
`just starter-image-test` recipe uses the same helper for its two
verification runs. For a manual launcher check with a dedicated home
volume, save the logs and remove both volumes once the check succeeds.
Keep all named reader workspaces and home volumes.

## Moving an accepted image to the desktop

Use distinct tags for each source revision. Prefer an existing tested
transfer helper if available. Otherwise use the known working save/copy/load
procedure, with failure checks at every step:

1. Confirm the laptop acceptance status is zero and identify the exact
   image tag and image ID. Do not confuse a completed proof build with
   full image acceptance.
2. On the laptop, create a Windows-accessible temporary directory and
   use `wslc save -o` with a Windows path to save the selected tag.
   Confirm command success, file existence, and size before copying.
3. Copy the archive to the desktop over the established SSH connection.
   Check the copy's exit status, file size, and preferably an archive
   checksum before loading. Use an appropriate destination with free space.
4. On the desktop, use `wslc load -i` with the actual Windows path. Check
   success, list the image, and compare its image ID with the laptop's.
5. Give the owner the image tag, matching export revision, and exact
   startup commands. Confirm the owner can use the image before deleting
   temporary archives. Preserve the actual images and experiment volumes.

Example commands on the respective Windows machines (substitute the
actual tag and path, and run the save and load on different machines):

```powershell
wslc save -o 'C:\deldir\riscfree-image\candidate.tar' riscfree-starter-local:candidate
if ($LASTEXITCODE -ne 0) { throw 'Image save failed' }
wslc image inspect --format json riscfree-starter-local:candidate
# After copying the archive to the desktop:
wslc load -i 'C:\deldir\riscfree-image\candidate.tar'
if ($LASTEXITCODE -ne 0) { throw 'Image load failed' }
wslc images
wslc image inspect --format json riscfree-starter-local:candidate
```

WSL Containers does not accept Docker Go-template formatting such as
`--format '{{.Id}}'` for `image inspect`; use JSON and inspect the returned
identity field. Use `set -euo pipefail` in Bash helpers and explicitly check
Windows command exit codes where necessary. Do not queue a copy merely
because a save process stopped; require success. Avoid a polling loop that
waits forever for a success marker after a crashed process. Keep logs for
save, copy, and load, and record real elapsed times.

The December 3 transfer of an approximately 17.6 GB image took 3.5 minutes
to save, 395 seconds to copy (about 45 MB/s), and completed loading with a
matching image ID. The desktop `/mnt/c` write was reported as the bottleneck,
not the nominal network link. Do not assume wire-speed transfer. Incremental
layer transfer or direct streaming remain ideas to evaluate, not established
procedures. Prioritize avoiding unnecessary proof rebuilds over optional
transfer benchmarks.

## Local alpha development

A production image build need not block an independent reader experiment.
Pin the source revision after basic smoke tests and reuse the previous
image for a locally tagged desktop alpha when the caches are compatible.
Start the guarded laptop regression run on that same revision in parallel.
Give the owner the alpha image tag and fresh-reader commands when the
smoke tests pass, and keep monitoring the laptop run through completion.
The 0.1.6 desktop alpha reused the accepted AMD64 0.1.5 image to seed a
fresh checkout of the exact committed 0.1.6 export. Use this procedure
when the previous image's Lean and Rust pins, Lake lockfile, and container
tooling match the new export.

1. Check the accepted base image ID and tag the image with a distinct
   local alpha name. The alpha tag identifies the seed image. The
   committed export in the reader volume identifies the starter version.
2. Run `clone-volume` through the source revision's
   `starter/infrastructure/container/wslc.sh` helper with the committed
   standalone export and a new workspace volume. Verify the checkout SHA
   and the source SHA in `infrastructure/RISCFREE_EXPORT.toml`.
3. Run `just verify verbose` from the checkout inside the container. The
   entry point seeds `.lake` and the standard verification recipe rehashes
   the inputs. Check the build log for recompilation of affected modules.
   Run focused regressions for changed proof infrastructure and record
   the toolchain pins, approved digest, image ID, and exact revisions.
4. Give each independent reader trial its own workspace and home volumes.
   Have the owner run `just mark-baseline` on the fresh checkout before the
   trial begins.

The 0.1.6 proof build rebuilt four Lean modules in 45.564 seconds, and the
full `just verify` took 89.825 seconds after the initial artifact copy.
See [starter workflow](starter-workflow.md) for the checks required before
handing over an alpha and the separate production acceptance gates.
