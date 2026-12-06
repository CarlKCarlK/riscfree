# Experiments

Besides the verified `popcount128` in this checkout, each starter release
publishes experiments: other Rust routines with approved specifications.
Each experiment comes in two variants:

- **proof-free**: the Rust code, the approved specifications, the tests,
  and the infrastructure, without proofs. Start an independent attempt here.
- **solved**: the same workspace with the completed proof or counterexample
  certificate, to reproduce a published result.

Each variant is a separate Git repository with a single commit, tagged
`experiment-baseline`. The two share no history, so nothing in a proof-free
checkout leads to the solution.

## List and create

In the starter's terminal:

```bash
just experiment                  # list this release's experiments
just experiment popcount         # create ../popcount (proof-free)
just experiment popcount solved  # create ../popcount-solved (people only)
```

`just experiment` uses a proof-free bundle in the container image if there
is one, and otherwise downloads the bundle from the starter's GitHub release.
It checks that the bundle has exactly one commit, the one recorded in
`infrastructure/experiments.json`, and refuses anything else. In VS Code,
choose **File → Open Folder**, open the new folder (for example
`/workspace/popcount`), and run `just setup` in its terminal. The first Lean
recipe copies the compiled Lean libraries into the new checkout, as for the
default starter. Like `just reset-experiment`, fetching a solved variant
runs only in an interactive terminal, so that a coding agent does not fetch a
solution by accident. `just reset-experiment` returns to the experiment's own
commit; there is no need for `just mark-baseline`.

Without network access, download the bundle (for example
`popcount-proof-free-<version>.bundle` from the release page) elsewhere,
copy it into the container, and pass it with
`just experiment popcount --bundle <file>`. The same commit check applies.

## Source-only examples

For the specification-development walkthrough, use the starter's terminal:

```bash
just example              # list source-only examples
just example boundedvec   # replace the Rust sources, native tests, and QEMU harness
just test
just emulate
```

The example ships in the starter checkout and works offline. It leaves the
Lean specifications, proofs, registry, and approvals alone and leaves the
Rust and harness changes unstaged. If any of the affected files have local
changes that prevent installation, Git reports the conflicting files.
The existing verification is for the original routine. The walkthrough
develops and reviews new specifications before proving BoundedVec.

## Independent attempts

A coding agent can read every folder in its container. When the default
starter (with its proof) or a solved variant sits beside a proof-free
checkout, the agent can find the solution there. For an independent attempt,
give the experiment its own workspace and home volumes. With WSL Containers,
in PowerShell:

```powershell
wslc run --rm -v popcount-trial:/workspace ghcr.io/carlkcarlk/riscfree-starter:0.1.10 riscfree-experiment popcount --destination /workspace/riscfree-starter
wslc run -d --name popcount-trial -v popcount-trial:/workspace -v popcount-trial-home:/home/ubuntu -w /workspace/riscfree-starter ghcr.io/carlkcarlk/riscfree-starter:0.1.10 sleep infinity
```

The first command creates the proof-free checkout in the new volume at the
usual path. The second starts a container for it, as in steps 1 to 4 of the
[VS Code guide](vscode.md), with a new home volume, so no earlier agent
conversation or memory carries over. Attach VS Code to `popcount-trial` and
open `/workspace/riscfree-starter`. With Docker, use the same `docker run`
options.

The riscfree repository is public and contains the solutions. An agent with
web access can find them; tell it not to look, or restrict its network
access.

## Reproducibility

Each experiment was validated against one starter version, and its release
assets are never regenerated or replaced. Use the image version that the
article or catalog names. The catalog in `infrastructure/experiments.json`
records each variant's commit ID, which identifies every file in it,
including `infrastructure/RISCFREE_EXPORT.toml` with the riscfree commit the
experiment was generated from.

## Start a standalone reader project

Start an English-first exercise in a new workspace with the given Rust
source, tests, and general specification checklist. Use a single-commit
checkout with no remote and no previous approval or routine certificate.
Use a new home volume and keep any prior checkout or solved bundle outside
the container. For a blind trial, disable access to solution repositories
in both the container and the agent's tools.

Run `just test`, `just emulate`, and `just setup`. Record the proposed
behavior in English and discuss it with the reviewer before drafting a Lean
statement. Use [Specification review](proof-guide.md#specification-review)
to examine the domain, outcomes, and memory model. Only the person runs
`just approve-statement`. When replacing an example in a non-blind
checkout, a reviewer can run `just retire-statement OLD_SYMBOL` to retire
an obsolete approval independently of its proof files. Commit the updated
approval file after reviewing the removed record and preserve the saved
review snapshot.

## Prepare material for an outside reviewer

Copy the relevant Rust source and tests and your draft English specification
to a new review folder. Include the toolchain pin, exact question, and any
diagnostic needed to answer it. Once a Lean statement exists, run
`just review-statement SYMBOL path/to/Spec.lean > statement-review.txt`.
To review a question about the compiled ABI, capture
`just disasm SYMBOL > linked-disassembly.txt` from the same checkout.
Review these files before sharing them. The reviewer needs the relevant
material, so share the selected files without repository history, agent
state, credentials, or reference solutions. Advice does not confer statement
approval.
