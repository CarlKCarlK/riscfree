# WSL Containers on Windows (experimental)

WSL Containers (`wslc`) run Linux containers on Windows without Docker
Desktop. Microsoft made them generally available on September 29, 2026, as
part of WSL ([announcement](https://blogs.windows.com/windowsdeveloper/2026/09/29/wsl-containers-now-generally-available/),
[documentation](https://learn.microsoft.com/en-us/windows/wsl/wsl-container)).
**Our support is experimental:** these steps have been tested on one Windows
desktop with WSL 3.0.5, with a locally built copy of the image. Please report
what happens.

Your checkout lives in a WSL Containers volume, inside their own fast Linux
storage, rather than in a folder of your WSL distribution (see
[Why a volume](#why-a-volume)). You need nothing but WSL: Git and every tool
run inside the container. Commands are marked by where they run:

- **PowerShell**: a Windows PowerShell window.
- **Container**: inside the starter's container.

## 1. Update WSL

PowerShell:

```powershell
wsl --version
```

If the WSL version is older than 3.0, update it:

```powershell
wsl --update --web-download
```

Then **close PowerShell and open a new window**: the `wslc` command is not
found in a window that was open during the update. In the new window:

```powershell
wslc version
```

It prints the WSL version (for example 3.0.5.0).

## 2. Choose where WSL Containers store data, and how much memory they get

WSL Containers keep images and volumes (including your checkout, below) in
their own storage, a virtual disk: about 13 GB for the image, plus about 550 MB
for the starter's compiled build in each checkout (the ~8.6 GB of Lean
dependencies are shared from the image rather than duplicated per volume). Choose its location before
the first download: changing it later does not move what is already stored.

PowerShell:

```powershell
wslc settings
```

This creates `%LOCALAPPDATA%\wslc\settings.yaml` and opens it; Windows may
first ask which program to open it with (Notepad is fine). For example, to
keep the data on drive D and give containers 16 GB of memory:

```yaml
session:
  storagePath: D:\wslc
  memorySize: 16GB
```

- **Memory:** WSL Containers default to half of Windows' memory. The proofs
  need at least 12 GB. On a computer with plenty of memory, give them much
  more (for example 32 GB of 64 GB): builds and `just kernel-check` run more
  work in parallel with more memory. Leave enough for Windows and your other
  programs, since memory given to containers may be held while they run.
- **Processors:** containers use all of them by default (`cpuCount` limits
  them).

Save the file. If a WSL Containers session is already running, apply the
settings by ending it:

```powershell
wslc system session terminate
```

On a fresh installation there is no session yet, so this reports
`WSLC_E_SESSION_NOT_FOUND`; that is fine, and the settings apply when the
first session starts.

## 3. Try a small container first

Before downloading the starter's 4 GB image, check that containers run, with
Ubuntu's small image (about 30 MB). PowerShell:

```powershell
wslc run --rm ubuntu:24.04 echo containers work
```

It prints `containers work` and returns to the PowerShell prompt.

## 4. Clone the starter into a volume

PowerShell: first download the image (about 4 GB), and wait until the command
returns to the prompt by itself:

```powershell
wslc pull ghcr.io/carlkcarlk/riscfree-starter:0.1.14
```

Then:

```powershell
wslc run --rm -v riscfree-starter:/workspace ghcr.io/carlkcarlk/riscfree-starter:0.1.14 git clone https://github.com/CarlKCarlK/riscfree-starter.git
```

This creates the volume `riscfree-starter`, clones the repository into it,
and returns to PowerShell. (To keep your work in your own GitHub repository, first make a
copy with GitHub's **Use this template** button and clone that instead.)

## 5. Start an interactive riscfree container

PowerShell:

```powershell
wslc run --rm -it -v riscfree-starter:/workspace -w /workspace/riscfree-starter ghcr.io/carlkcarlk/riscfree-starter:0.1.14
```

The first time, the container links the prebuilt Lean dependencies from the
image and copies the starter's build (about 550 MB) into `.lake`, which takes a
few seconds. This command
does not return: you are inside the container when the prompt changes to
`(riscfree-starter) /workspace/riscfree-starter$`.

## 6. Verify

Container:

```bash
just verify
```

It takes a few minutes the first time and about a minute after that.
Look for `verify: PASS` and the log directory at the end. Use
`just verify verbose` for the full terminal output.

## Working with your files

- **Edit** them in the container (for example with a coding agent you run
  there, see below), or with VS Code (see below).
- **Git** works in the container as usual. To keep your changes outside the
  volume, commit and push them (to your own copy of the repository), or copy
  files out with `wslc cp`.

## Exit, resume, and update

- **Exit** with `exit` (or Ctrl-D); you are back in PowerShell. Your files and
  everything built in `.lake/build` stay in the volume. Direct edits to
  image-backed dependencies under `.lake/packages` survive container restart
  (`stop`/`start`) but not container removal and recreation (`--rm` or `wslc rm`);
  if you change `lean-toolchain` or `lake-manifest.json`, `riscfree-prepare`
  automatically materializes `.lake/packages` into the volume so dependency
  updates persist.
- **Resume** later by running the step 5 command again. Nothing is copied
  again.
- **Update** the checkout and the image together, so that they match (see
  [Keeping the checkout and image in step](updating.md)). Container:

  ```bash
  git pull && rm -rf .lake
  ```

  Then `exit`, and in PowerShell:

  ```powershell
  wslc pull ghcr.io/carlkcarlk/riscfree-starter:0.1.14
  ```

  The next start links the new prebuilt dependencies and copies the new starter
  build. `wslc image list` shows
  downloaded images, and `wslc image prune` removes unused ones.
- **Start over** by removing the volume (this deletes your checkout and any
  unpushed changes): `wslc volume rm riscfree-starter`.

## VS Code

To work in VS Code, with Lean's and Rust's editor support, attach it to a
container that keeps running in the background; see [vscode.md](vscode.md)
(tested). It uses the same volumes as above.

## Coding agents

The image contains no agent. Install yours in the container's terminal (or in
VS Code; see [vscode.md](vscode.md)). With `--rm`, the container's home
directory is discarded when you exit, so to keep an agent and its sign-in
between sessions, add a second volume for your home directory to the step 5
command: `-v riscfree-starter-home:/home/ubuntu`.

## Why a volume

Mounting a folder from your WSL distribution into the container also works,
but on the tested desktop it was impractical: every file lookup through the
mount took about 2 ms (650 times slower than in a volume), so `just verify`
took more than 15 minutes instead of about one; and the mount refused symbolic
links, timestamps, and some file copies that Lean's libraries and Cargo need.
If you want your checkout in a WSL folder, [Docker](docker.md) in WSL is
expected to avoid this overhead, since its containers mount WSL folders
directly, but that is untested so far.
