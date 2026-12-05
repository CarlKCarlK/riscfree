# Maintaining the starter

Use [local starter CI](starter-local-ci.md) to run the verification jobs and
build and test an AMD64 starter image on a workstation.

The canonical source is the `starter-export` branch of riscfree, normally
checked out at `../worktrees/riscfree-starter-export`. The standalone
`riscfree-starter` repository is a generated export. Fix tracked source on
`starter-export`, then export a committed revision. The standalone export
records its exact source in `infrastructure/RISCFREE_EXPORT.toml`. The main
riscfree worktree and the constant-data, verification performance, reporting,
and RawVec experiment worktrees are separate. Preserve their WSL scratch
copies, container volumes, local experiment refs and owner approvals.

Set the starter release version in `starter/VERSION`. The exporter copies
it to `VERSION` in the standalone repository, uses it for export provenance,
and checks that the image references match. The container workflow checks the
same version against the export manifest and any release tag.

## Release sequence

1. Review open issues and pull requests in both repositories and the
   starter task list. Inspect release-blocking source markers. Pin the
   intended source and generated export commits before touching a tag.
2. Check the riscfree `Verification` workflow on that exact source commit.
   Run its fresh-starter mode on `starter-export` to exercise a fresh clone,
   kernel replay, and the reset-proof exercise. The fresh-starter workflow
   is called from `Verification`; its own workflow file is absent on the
   default branch.
3. From the committed source, run `just export-starter <publish-clone>`.
   Verify the export provenance, version references and unchanged human
   approval, then commit and push the standalone export. Its `Verify`
   workflow runs proof and QEMU jobs.
4. Dispatch `Container image` on the public `main` export. Both architectures
   run the image acceptance script. The dispatch publishes the tested
   development images and their combined `:dev` index.
5. The owner authorizes the version tag. Pin it to the reviewed export
   commit, even if public `main` has advanced. The tag triggers both
   `Verify` and `Container image`. The latter publishes architecture
   tags and then the combined version index with a provenance attestation.
   A passing development image run by itself does not publish the version.
6. Monitor each run and report completed jobs and any failure URLs.
   Check the published manifest and its attestation after the tag workflows
   succeed. A GitHub Release entry is a separate operation from the tag
   and image workflow.

Run local and hosted CI in parallel. Once the candidate source is committed,
start the laptop image build and fresh-volume acceptance
(`scripts/ci/remote.py ... image --tag <tag>`) and, at the same time, steps
2 through 4. Neither waits for the other. Give the owner the tested local
image as soon as local acceptance passes. The tag in step 5 waits for every
local and hosted gate.

Use `gh run view -R OWNER/REPO RUN --json jobs` for job URLs and
`gh run watch -R OWNER/REPO RUN --exit-status` for monitoring. Review the
[past behavioral handoff](../specs/handoff.md) for the container cache and
experiment history. Its historical branch and approval state are obsolete.
The generated starter's approval file can be changed only by the owner.

The two manual release gates can be dispatched explicitly.

```bash
gh workflow run verification.yml -R CarlKCarlK/riscfree --ref starter-export -f fresh_starter=true
gh workflow run image.yml -R CarlKCarlK/riscfree-starter --ref main
```

## 0.1.9 integrated BoundedVec release

Source `8bd36298d61a2336b78fd11be5a1a4bd42053494` and standalone
export `7315dc38709af7c72fb916796c59210bc884d278` are pinned on
`candidate-0.1.9`. Two exports matched. The owner approved publication
at those revisions on December 5, 2026. The public `v0.1.9` tag points
to the standalone export.

- [Tag Verify](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47562178725)
  passed Lean verification and QEMU. The
  [tag image workflow](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47562178721)
  passed both architecture gates and published
  `ghcr.io/carlkcarlk/riscfree-starter:0.1.9`.
- The public Linux AMD64 and ARM64 image index is
  `sha256:3073fa9998c2a5424081075889fc631cc650977ea876aeb2faaa8ec5a7871dd6`. Its two
  manifest digests match the published architecture tags. Both GitHub and
  GHCR copies of the SLSA provenance attestation verify the index against
  `image.yml`, `refs/tags/v0.1.9`, and the exact standalone export.
- All ten public [experiment bundles](https://github.com/CarlKCarlK/riscfree-starter/releases/tag/v0.1.9)
  were downloaded and checked byte for byte against the accepted archive
  and its `SHA256SUMS`. The tagged export's 122 manifest-listed file hashes
  and all ten experiment commit IDs were verified before publication.
  The archive's `publication/` directory contains the verification logs,
  public asset metadata, image manifests, and verified attestations.
- Rust 1.100.1 evaluation, unrelated XIAO ESP32-C3 firmware, and open
  reader and proof research remain separate work. Rust 1.100.0 is pinned
  for this release and the controlled RawVec environments.

- BoundedVec uses the generic Rust implementation and all four approved
  specifications and snapshots from Chat A's `6a1321f` handoff. The
  solved bundle retains the exact certificate graph, including the
  linked memmove proof. The proof-free bundle includes the same approved
  statements and an empty registry. The handoff passed 42 negative-checker
  rejections, both intentional-panic QEMU cases, and 166 kernel replays.
- The article walkthrough runs `just example boundedvec` inside the
  starter checkout. The shipped patch installs only the Rust sources,
  native tests, and QEMU harness. It leaves the Lean tree and index alone.
  The offline smoke passed all 12 native tests and both normal and
  intentional-panic QEMU cases.
- The 0.1.9 desktop alpha `riscfree-starter-local:alpha-019-8bd3629`
  embeds all five proof-free bundles. Rust is pinned to 1.100.0. The
  build uses the accepted `c215e44` local image and compatible Lean
  caches. Concise verification streams the one-time Lean cache copy
  start and elapsed-time completion to the terminal.
- Hosted source verification fans out to fixture and replay, experiment
  verdict, and starter regression jobs after one Lean build. The
  jobs use this workflow run's verified, exact-revision build.
  [Normal](https://github.com/CarlKCarlK/riscfree/actions/runs/47536377247),
  [full](https://github.com/CarlKCarlK/riscfree/actions/runs/47536376570),
  [fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47536378978),
  [standalone Verify](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47536369144),
  and [both images](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47536368204)
  all passed. Normal and full source verification each passed all ten
  experiment verdicts. Full verification also passed the source and
  starter kernel replays.
- Guarded laptop run `dd27a330c33d4283967b1b9c3671169e` passed all
  checks in 10,508.60 seconds, including ten experiment verdicts and
  fresh-volume production image acceptance. Peak ACPI CPUZ was 54.05 °C.
  Fresh clone to passing `just verify` took 169 seconds, and a warm
  checkout took 51 seconds.
- The accepted image `riscfree-starter-local:candidate-019-8bd3629`
  was checksum-verified during transfer and loaded on the desktop with
  the same image ID as the laptop,
  `sha256:bf6639ca723eb41297348fd5762b419d1b3815001a4d1cfed2a7cbaf9e40072c`.
- Bundle checksums, smoke tests, CI, transfer logs, and the uncompressed
  BoundedVec handoff evidence are kept under
  `/mnt/d/riscfree-archive/2026-12-04-experiment-packages/integrated-8bd3629/`.

## 0.1.9 experiment package candidate

The preliminary source candidate is
`c215e4443cf9ae54d2c8ee04234103ed04bc5cb8`. Two generated exports matched
the committed standalone candidate
`0facf2b531546ff7b383e5228757a4d4cbb3c94b`. Both candidates are on
`candidate-0.1.9`. Rust is pinned to 1.100.0 and Lean to v4.28.0-rc1.
BoundedVec through insertion still requires Chat A's verified handoff and
a new candidate. Publication requires owner approval.

- The eight-bundle laptop compatibility gate passed at `2f239ab` on the
  accepted 0.1.8 image, after integrating the symbolic continuation work.
  The solved variants for stock popcount and recursive popcount with a
  4,128-byte stack budget verified as correct. The four-222 and 64-byte
  recursive variants produced checked counterexamples.
- The desktop alpha `riscfree-starter-local:alpha-019-c215e44` layers the
  selector and four proof-free bundles onto the accepted 0.1.8 image.
  The final permission-fixed image
  `sha256:1baa19f5de3630681d41e0d54d1a27d923f786be01eef90d76c38e68cd9585b2`
  passed a fresh-volume `just verify` in 48.536 seconds. All four bundles
  had mode 644. A separate network-disabled smoke test selected all four
  proof-free packages at their catalog commits.
- Hosted source gates:
  [normal](https://github.com/CarlKCarlK/riscfree/actions/runs/47473789205),
  [full with kernel replay](https://github.com/CarlKCarlK/riscfree/actions/runs/47473799836),
  and [fresh starter](https://github.com/CarlKCarlK/riscfree/actions/runs/47473802265).
  Standalone gates:
  [Verify](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47473793005)
  and [both image architectures](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47473804707).
  The candidate image run exercises build and acceptance on the candidate
  branch.
- Guarded laptop production acceptance passed for
  `riscfree-starter-local:candidate-019-c215e44`. Image build took 3,708.53
  seconds and fresh-volume acceptance took 964.82 seconds. Fresh and warm
  checkouts passed verification in 157 and 50 seconds. The ACPI peak was
  63.05°C. The hosted fresh-starter, standalone Verify, and both image
  architectures also passed.
- Both initial source proof jobs stopped before experiment validation when
  the original-recursive fixture patch failed to apply. Repair `24fd2e4`
  refreshes stale documentation context and reproduces the same fixture
  source. Its two exports match and differ from `0facf2b` only in the
  export provenance and the package commit IDs. The repaired source is
  under guarded native verification and hosted
  [normal](https://github.com/CarlKCarlK/riscfree/actions/runs/47482343545)
  and [full](https://github.com/CarlKCarlK/riscfree/actions/runs/47482377547)
  verification on `experiment-packages`.
- The archive at `/mnt/d/riscfree-archive/2026-12-04-experiment-packages/`
  contains the evidence, including all eight 0.1.9 bundles and their
  verified `SHA256SUMS` under `release-c215e44/`. The production image
  obtains experiment bundles from the matching GitHub release assets.

## 0.1.4 handoff

- Source `ac8d25800ff79f62a544159efc3691d0a9c63195` integrates Chat 2's
  concrete-execution branch (`9e946c0`, which includes the starter
  simplification `29a551d`) and the 0.1.3 publication record. The owner
  accepted the integration review and approved the 0.1.4 scope. The
  approved statement digest is unchanged:
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a`.
- Source `ac8d258` passed normal verification, full verification with kernel
  replay, and the fresh-clone workflow. The integration candidate `80cfd06`,
  whose export differs only in provenance, passed them too.
  [Source verification](https://github.com/CarlKCarlK/riscfree/actions/runs/47038687987) · [Full verification](https://github.com/CarlKCarlK/riscfree/actions/runs/47038686021) · [Fresh-clone acceptance](https://github.com/CarlKCarlK/riscfree/actions/runs/47038689690)
- Public export `b9808ec6376e4f01eea18e72657d56822e29781d` passed the public
  proof and QEMU jobs. Its development images passed amd64 and arm64 image
  acceptance and published the combined development index.
  [Public verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47038755252) · [Image acceptance](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47038753716)
- The owner authorized publishing 0.1.4. The `v0.1.4` tag is at export
  `b9808ec6`. Both tag verification jobs passed. Both architecture images
  passed acceptance, and the workflow published the multi-architecture index
  and provenance attestation. The independently verified index digest is
  `sha256:3ebd5d363bbcbbb4b96c1c30477dfda72b83eb7bcb911dc285323232c9f2fb9d`.
  `gh attestation verify` confirms that digest, built by `image.yml` at
  `refs/tags/v0.1.4`.
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529837) · [Tag image run](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47051529875)

The release ships the concrete Sail execution infrastructure
(`Riscfree.RV32.Concrete` and `ConcreteContract`) and starter guidance for
proving counterexamples. The ELF checker now accepts a routine's recursive
call to its own entry. A shared script tests that an edited approved statement
needs a new approval. The starter no longer ships riscfree's internal test
modules. riscfree keeps the kernel-checked counterexamples that refute
`VerifiedCall` for the four-222, recursive, and original recursive
implementations against the approved statement. Three follow-ups are deferred
in `specs/todo.md`: CI for the counterexample fixture ELF checks, admissibility
helpers or a worked starter counterexample, and custom-tactic I/O in the
source audit. riscfree-starter had no open issues or pull requests at the tag
check. riscfree's only open pull request, the unrelated XIAO ESP32-C3 blinky
firmware, is deferred. The tagged standalone source had no release-blocking
markers.

## 0.1.3 handoff

- On December 2, 2026, the owner approved the fixed-address `popcount128`
  statement with digest
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a` after
  reviewing [the review document](../specs/popcount128-fixed-address-review.md)
  (Revision 2), and asked for it to be recorded (`0240a39`).
- The approval-mutation regression had edited the obsolete, undigested
  `Premises`. Source CI and container acceptance now edit the approved stack
  budget, which every proof still accepts, and require the digest to change
  (`65f2c6d`).
- The full run on `98a09a2` failed because riscfree's own library did not
  build `Riscfree.FixedElf`, which its axiom audit loads.
  [Failed full run](https://github.com/CarlKCarlK/riscfree/actions/runs/46999360787)
  Source `55d1abecc9d08e443e0b7e894da32f13e38436b4` adds it.
- Source `55d1abe` passed normal verification, full verification with kernel
  replay, and the fresh-clone workflow.
  [Source verification](https://github.com/CarlKCarlK/riscfree/actions/runs/47007886167) · [Full verification](https://github.com/CarlKCarlK/riscfree/actions/runs/47007887880) · [Fresh-clone acceptance](https://github.com/CarlKCarlK/riscfree/actions/runs/47007892973)
- A clean local export of `98a09a2`, byte-identical to the published export
  apart from its provenance, passed `just verify`, kernel replay, the
  fixed-address regressions, and the approval guard.
- Public export `4c9d37fd09138517eeba4291a904e7c913f83282` passed the public
  proof and QEMU jobs. Its development images passed amd64 and arm64 image
  acceptance and published the combined development index.
  [Public verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47020420144) · [Image acceptance](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47020463172)
- The owner authorized publishing 0.1.3. The `v0.1.3` tag is at export
  `4c9d37fd`. Both tag verification jobs passed. Both architecture images
  passed acceptance, and the workflow published the multi-architecture index
  and provenance attestation. The independently verified index digest is
  `sha256:cacff9cebcc6f8b3b49e9c37f1586b109e1abeed6f7af901d071f2ba8d2bb57f`.
  `gh attestation verify` confirms that digest, built by `image.yml` at
  `refs/tags/v0.1.3`.
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47033929414) · [Tag image run](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/47033929368)

The release ships the fixed-address framework: proofs bound to one checked
executable, verified constant data, the shared `Behavior`, `MachineEntry` and
`VerifiedCall` contract, the full-budget guarantee, and a `just statement`
listing of every digested riscfree definition. Both repositories had no open
issues or pull requests at the tag check, and the tagged standalone source had
no release-blocking markers. Concrete-execution counterexamples and the
starter simplification are deferred to 0.1.4.

## 0.1.2 handoff

- Source `0a04689bdc92f81c4f3e4892c1626b709c8dda56` passed normal verification
  and the fresh-clone workflow. [Source verification](https://github.com/CarlKCarlK/riscfree/actions/runs/46934968278) · [Fresh-clone acceptance](https://github.com/CarlKCarlK/riscfree/actions/runs/46934973748)
- Public export `94a1c417b75a2faeca54d5da9e03f570b9568599` passed the public
  proof and QEMU jobs. Its development images passed amd64 and arm64 image
  acceptance and published the combined development index.
  [Public verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/46950348306) · [Image acceptance](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/46950345774)
- On December 2, 2026, the owner authorized pushing the 0.1.2 version tag
  at export `94a1c417`. Both tag verification jobs passed. Both architecture
  images passed acceptance, and the workflow published the multi-architecture
  index and provenance attestation.
  The independently verified index digest is
  `sha256:3dd546749080b7d7684936cc6f4c685e0cd903ea3777f882916ac3fe10a901d9`.
  [Tag verification](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/46971983382) · [Tag image run](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/46971983403)
- The preceding 0.1.1 tag image run also finished successfully. [0.1.1 image run](https://github.com/CarlKCarlK/riscfree-starter/actions/runs/46963226224)
- The fixed-address redesign has its own review document and stays beyond
  the 0.1.2 source boundary. [Framework proposal](../specs/STARTER_VERIFICATION_FRAMEWORK_SPEC.md)

The release includes faster verification and starter VS Code extension
recommendations. The fixed-address framework and the starter directory cleanup
are deferred. Both repositories had no open issues or pull requests at the
tag check, and the tagged standalone source had no release-blocking markers.

## Redesign review and preserved experiments

The fixed-address statement was approved and published in 0.1.3. For a future
statement change, record acceptance with the interactive approval command
after reviewing the behavior and shared machine contract. Before approval, use
the linked checks and kernel replay independently. A passing QEMU run is a
separate cross-check.

The development checks keep the constant-pool fixture and four-222
counterexample. The [historical fixture index](starter-fixture-history.md)
records the earlier optimization and behavioral experiments.
