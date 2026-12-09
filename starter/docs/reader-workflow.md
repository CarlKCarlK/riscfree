# Reader workflow

Run these commands from the starter root, in the terminal with the pinned
tools. For an English-first exercise, agree on the expected behavior before
drafting Lean. Use the [specification review checklist](proof-guide.md#specification-review)
to review the domain, outcomes, memory permissions, and input coverage.

## Retire an obsolete statement approval

After replacing or removing a routine, have the person who controls
approvals run this command at their own terminal:

```sh
just retire-statement old_symbol
git diff -- proof/Routines/approved-statements.txt
```

The command shows the active record and asks the person to type the symbol.
It keeps the old record as a comment, with a link by checksum to the saved
review snapshot when one was recorded. Commit the approval file after
checking the diff. Include the saved snapshot if it has yet to be committed.
Retiring an approval only updates the approval file.
Coordinate any changes to the Rust export, proof, and registry separately.
Verification still requires a current approval for every registered routine.
If you reuse the symbol, review its new statement and approve it separately.

## Ask an outside agent for advice

Write the question you want answered. For ABI advice, you can capture
`just disasm SYMBOL > linked-disassembly.txt`. For advice on a specification,
you can capture `just review-statement SYMBOL path/to/Spec.lean > statement-review.txt`.
Add those text files with `--include`.

```sh
just export-advice ../review.zip \
    --question "Does the specification cover a full collection?"
```

Use `--include docs/requirements.md` to add an English specification at that
path. Repeat `--include` for shared specification definitions
(`proof/Riscfree/Spec/...`), routine specifications, composition theorems
(`proof/Routines/Composition/...`), proof excerpts, or diagnostics the advisor
needs. By default the ZIP includes the Rust
sources, tests, Cargo manifest, and Rust and Lean toolchain pins. Save
editor buffers first.

To include verification evidence, run `just verify` and pass the run
directory printed after `Logs:` as `--logs target/checks/logs/verify.…`
(substitute the actual path). Use the run from the same sources you are
sharing. Failed runs can also be exported. The ZIP contains the selected
text diagnostics and checked executable's SHA-256 when available. To
include the overall verdict or kernel replay output, save the command's
terminal output to a text file in the project and pass it with `--include`.

Open the ZIP before sharing. `review.json` contains the question and a
checksum for each included file. The export skips Git history, hidden and
ignored files, approval snapshots, linked binaries, and build caches.
It rejects private key blocks. Check the selected source, question and
diagnostics for any other private content.
An outside reviewer can suggest changes. A person still decides which
statement to approve.

## Start an independent Git project

Prepare the tree you want to keep and commit its changes. For a blind
exercise, begin with the intended proof-free starter in an isolated
workspace. Use an English-first starting tree if the exercise also calls
for drafting the specification.

```sh
just standalone-project ../collection-project
cd ../collection-project || exit 1
git log --oneline
git remote -v
```

Use a destination that does not exist. The script creates one root commit
on `main` with the source commit's files, including any proofs and
approvals already in that tree. It copies no Git history, remotes, tags,
or experiment archives. The source commit must contain regular files.
The original checkout stays in place. The new project preserves all
committed files, including those marked `export-ignore`, and can build
with the same pinned tools and dependencies. To use
`just reset-experiment` later, run `just mark-baseline` yourself after you
have a verified baseline.

For a blind trial, also isolate the agent's home and tool access from
earlier workspaces and solution repositories. Creating a new Git project
does not restrict network access or remove files already present in the
starting tree.
