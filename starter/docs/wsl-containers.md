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

Do this before the first download: changing the storage location later does
not move images already downloaded. The image needs about 13 GB, and the
proofs need at least 12 GB of memory, while WSL Containers default to half of
Windows' memory.

PowerShell:

```powershell
wslc settings
```

This opens (and creates) `%LOCALAPPDATA%\wslc\settings.yaml`. For example, to
store images on drive D and allow 16 GB of memory:

```yaml
session:
  storagePath: D:\wslc
  memorySize: 16GB
```

Processors default to all of them. Save the file, then apply the settings:

```powershell
wslc system session terminate
```

## 3. Get the starter

WSL Ubuntu (Git is usually installed already; check with `git --version`):

```bash
cd ~
git clone https://github.com/CarlKCarlK/riscfree-starter.git
```

Keeping the clone in the WSL file system (`~`) rather than under `/mnt/c`
makes the Linux tools much faster.

## 4. Start the container

PowerShell, mounting the clone from step 3 (replace `<you>` with your WSL
user name; `wsl whoami` prints it):

```powershell
wslc run --rm -it -v \\wsl.localhost\Ubuntu\home\<you>\riscfree-starter:/workspace ghcr.io/carlkcarlk/riscfree-starter:dev
```

The first time, this downloads the image (about 4 GB) and copies the compiled
Lean libraries (about 8 GB) into the clone's `.lake` folder. Untested: if the
mount fails, Microsoft documents `--mount` rather than `-v`; try
`--mount type=bind,source=\\wsl.localhost\Ubuntu\home\<you>\riscfree-starter,target=/workspace`
instead. As a last resort, clone into a Windows folder (for example
`C:\src\riscfree-starter`, with Git for Windows) and mount that, which is
slower.

You are inside the container when the prompt changes to
`(riscfree-starter) /workspace$`. `/workspace` is your clone: the container
sees and changes the same files.

## 5. Verify

Container:

```bash
just verify
```

It takes a few minutes and ends with `popcount128 PASS`.

## Exit, resume, and update

- **Exit** with `exit` (or Ctrl-D). Your files and everything built stay in
  the clone.
- **Resume** later by running the same `wslc run` command in PowerShell.
  Nothing is copied again.
- **Update** to a newer image (untested). PowerShell:

  ```powershell
  wslc pull ghcr.io/carlkcarlk/riscfree-starter:dev
  ```

  Then, in WSL Ubuntu, `rm -rf ~/riscfree-starter/.lake` so the next start
  copies the new compiled libraries, and start the container as before.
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
