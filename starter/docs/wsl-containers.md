# WSL Containers on Windows (experimental)

WSL Containers (`wslc`) run Linux containers on Windows without Docker
Desktop. Microsoft made them generally available on September 29, 2026, as
part of WSL ([announcement](https://blogs.windows.com/windowsdeveloper/2026/09/29/wsl-containers-now-generally-available/),
[documentation](https://learn.microsoft.com/en-us/windows/wsl/wsl-container)).
**Our support is experimental:** steps 1 and 2 have been tried; the rest
follows Microsoft's documentation and Docker conventions but has not been
tested with the starter yet. Please report what happens.

Commands are marked by where they run:

- **PowerShell**: a Windows PowerShell window.
- **WSL Ubuntu**: your usual WSL distribution's terminal (Ubuntu is assumed
  below; use your distribution's name if it differs).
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

## 2. Choose where images are stored, and how much memory they get

WSL Containers keep downloaded images in their own storage, a virtual disk
that is separate from your Git checkout: the image takes about 13 GB there,
while the checkout (step 3) holds your files and an 8 GB copy of the compiled
Lean libraries. Choose the image storage location before the first download:
changing it later does not move images already downloaded.

PowerShell:

```powershell
wslc settings
```

This creates `%LOCALAPPDATA%\wslc\settings.yaml` and opens it; Windows may
first ask which program to open it with (Notepad is fine). For example, to
keep images on drive D and give containers 16 GB of memory:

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

## 3. Get the starter

WSL Ubuntu: clone the repository wherever you keep projects in WSL's file
system. Below, `~/src` is just an example. (Git is usually installed already;
check with `git --version`.)

```bash
mkdir -p ~/src && cd ~/src
git clone https://github.com/CarlKCarlK/riscfree-starter.git
cd riscfree-starter
wslpath -w "$PWD"
```

The last command prints the clone's location as Windows sees it, for example
`\\wsl.localhost\Ubuntu\home\you\src\riscfree-starter`; you need it in
PowerShell next. Keeping the clone in WSL's file system rather than under
`/mnt/c` makes the Linux tools much faster.

## 4. Try a small container first

Before downloading the starter's 4 GB image, check that containers run and can
see your clone, with Ubuntu's small image (about 30 MB). PowerShell: first save
the location that `wslpath -w` printed in a variable, then run one command:

```powershell
$repo = "\\wsl.localhost\Ubuntu\home\you\src\riscfree-starter"   # paste your own
wslc run --rm -v "${repo}:/workspace" ubuntu:24.04 ls /workspace
```

It should list the clone's files (`README.md`, `justfile`, and so on). If the
files appear and you are back at the PowerShell prompt, the test succeeded.
You are not yet inside an interactive container. Continue to step 5.

`$repo` lasts only until you close this PowerShell window. Optionally, if you
expect to come back to the project, save the location for future windows as
a user environment variable:

```powershell
[Environment]::SetEnvironmentVariable("RISCFREE_REPO", $repo, "User")
```

New PowerShell windows then have it as `$env:RISCFREE_REPO` (see "Resume"
below).

If the mount fails, Microsoft documents `--mount` rather than `-v`; try
`--mount "type=bind,source=${repo},target=/workspace"` instead, and use
whichever works in step 5. As a last resort, clone into a Windows folder (for
example `C:\src\riscfree-starter`, with Git for Windows), set `$repo` to that
folder, and mount it, which is slower.

## 5. Start an interactive riscfree container

PowerShell, in the same window (so `$repo` is still set), with the mount that
worked in step 4:

```powershell
wslc run --rm -it -v "${repo}:/workspace" ghcr.io/carlkcarlk/riscfree-starter:dev
```

The first time, this downloads the image (about 4 GB) and copies the compiled
Lean libraries (about 8 GB) into the clone's `.lake` folder.

This time the command does not return: you are inside the container, and the
prompt changes to `(riscfree-starter) /workspace$`. `/workspace` is your
clone: the container sees and changes the same files.

## 6. Verify

Container:

```bash
just verify
```

It takes a few minutes. It succeeded if it ends without an `error:` line and
returns to the prompt (`echo $?` then prints `0`); its last lines include
`popcount128 PASS`.

## Exit, resume, and update

- **Exit** with `exit` (or Ctrl-D); you are back in PowerShell. Your files and
  everything built stay in the clone.
- **Resume** later in a new PowerShell window. If you saved
  `RISCFREE_REPO` in step 4:

  ```powershell
  wslc run --rm -it -v "${env:RISCFREE_REPO}:/workspace" ghcr.io/carlkcarlk/riscfree-starter:dev
  ```

  Otherwise set `$repo` again (step 4) and run the step 5 command. Nothing is
  copied again.
- **Update** the checkout and the image together (untested), so that they
  match (see [Keeping the checkout and image in step](updating.md)). WSL
  Ubuntu, in the clone:

  ```bash
  git pull && rm -rf .lake
  ```

  PowerShell:

  ```powershell
  wslc pull ghcr.io/carlkcarlk/riscfree-starter:dev
  ```

  Then start the container as before; it copies the new compiled libraries.
  `wslc image list` shows downloaded images, and `wslc image prune` removes
  unused ones.

## VS Code

Untested. Microsoft says VS Code's Dev Containers can use `wslc` as their
container engine: in VS Code's settings, set **Dev > Containers: Docker Path**
to `wslc` (this may need the Dev Containers extension's pre-release version).
Then open the clone and choose **Reopen in Container**; the starter's
configuration uses no Dev Container features or Compose files, which WSL
Containers do not support yet.

## Coding agents

The image contains no agent. Run yours in WSL Ubuntu on the same clone (it
edits the same files), and run `just` commands in the container; or install
it in the container's terminal from VS Code.
