# WSL Containers on Windows (experimental)

Windows can run the starter's container without Docker Desktop, using WSL
Containers (`wslc.exe`), which come with WSL 2.9.3 and later. The image is a
standard OCI image, so nothing about it is specific to Docker. WSL Containers
are new (public preview), and Microsoft's documentation does not yet describe
everything below, so these steps are experimental and untested; please report
what works.

## Set up once

1. Check the version, in PowerShell: `wsl --version` (2.9.3 or later; update
   with `wsl --update`), then `wslc version`.
2. Optional, before the first download: choose where images are stored, and
   give the containers enough memory. Run `wslc settings` and edit
   `%LOCALAPPDATA%\wslc\settings.yaml`:

   ```yaml
   session:
     storagePath: D:\wslc   # default: %LOCALAPPDATA%; changing it later does not move existing images
     memorySize: 16GB       # default: half of Windows' memory; the proofs need about 12 GB
     # cpuCount defaults to every logical processor
   ```

   Then `wslc system session terminate` applies the changes.

## Command line

Clone the repository in your WSL distribution (for example in `~`, not under
`/mnt/c`), then run the container from PowerShell, mounting the clone:

```powershell
wslc run --rm -it -v \\wsl.localhost\Ubuntu\home\<you>\riscfree-starter:/workspace ghcr.io/carlkcarlk/riscfree-starter:0.1.0
just verify   # inside the container
```

If mounting the WSL path fails, clone to a Windows folder instead (for example
`C:\src\riscfree-starter`) and mount `-v C:/src/riscfree-starter:/workspace`;
file access through that mount is slower.

## VS Code

Install the pre-release Dev Containers extension (0.462.0 or later), set the
**Dev > Containers: Docker Path** setting to `wslc`, open the clone, and choose
**Reopen in Container**. The starter's `devcontainer.json` uses no Dev
Container features or Compose files, which WSL Containers do not yet support.

## Coding agents

Run your agent where you prefer: inside the container (for example from VS
Code's terminal there, after installing it), or in your WSL distribution on
the same clone, running `just` commands through `wslc`. The image includes no
agent and no credentials.
