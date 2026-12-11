# VS Code (recommended)

VS Code gives you the starter with Lean's and Rust's editor support: hover
information, Lean's InfoView, and a terminal inside the starter's container,
all working on your checkout. Run `just emulate`, `just disasm popcount128`,
and `just verify` in its integrated terminal, and use a coding agent there
too.

- **WSL Containers on Windows:** follow the steps below (tested).
- **Docker:** open your clone in VS Code with the Dev Containers extension and
  choose **Reopen in Container**; see [docker.md](docker.md) (untested).
- **GitHub Codespaces** is VS Code already; see [codespaces.md](codespaces.md).

## WSL Containers

First set up WSL Containers and clone the starter into a volume: steps 1 to 4
of [wsl-containers.md](wsl-containers.md).

### 1. Start a container that keeps running

PowerShell, once. If you have not downloaded the image yet, download it first
and wait until the command returns to the prompt by itself (about 4 GB):

```powershell
wslc pull ghcr.io/carlkcarlk/riscfree-starter:0.1.13
```

Then start the container:

```powershell
wslc run -d --network bridge --name riscfree-starter -v riscfree-starter:/workspace -v riscfree-starter-home:/home/ubuntu -w /workspace/riscfree-starter ghcr.io/carlkcarlk/riscfree-starter:0.1.13 sleep infinity
```

This starts a container named `riscfree-starter` in the background and
returns to PowerShell. The bridge network lets an AI coding agent in the
container sign in. The first start copies the compiled Lean libraries into
the checkout (about a minute); wait for it before step 3. The second volume,
`riscfree-starter-home`, keeps VS Code's server, its extensions, and any coding
agent you install, from one session to the next.

### 2. Point VS Code's Dev Containers extension at WSL Containers

In VS Code on Windows:

1. Install the **Dev Containers** extension (by Microsoft), and on its page
   choose **Switch to Pre-Release Version**.
2. In Settings, set **Dev › Containers: Docker Path** to `wslc`.

### 3. Attach to the container

Use a local VS Code window (if its bottom-left corner says "WSL: Ubuntu",
choose **File → New Window**):

Press Ctrl+Shift+P and run **Dev Containers: Attach to Running
Container...**, then pick `riscfree-starter`.

The first time, VS Code installs its server in the container, which takes a
minute or two, and opens `/workspace/riscfree-starter` automatically from the
image's dev container metadata.

### 4. Check the starter folder

The Explorer should already show `/workspace/riscfree-starter` (`justfile`,
`src`, and `proof`). If VS Code opened an empty window instead, choose
**File → Open Folder** and enter `/workspace/riscfree-starter`. The folder open
here becomes the working directory for new integrated terminals.

### 5. Check the Lean and Rust extensions

The starter asks for **Lean 4** (publisher `leanprover`) and
**rust-analyzer** (publisher `rust-lang`) in two ways. The image's dev
container metadata asks VS Code to install them in the container, and the
checkout's `.vscode/extensions.json` recommends them. If a notification
offers the recommended extensions, choose **Install**. If either extension is
still missing under **Installed** in the Extensions view (Ctrl+Shift+X),
search for it and click **Install in Container**. (A button offering to update the
Windows copy can be ignored.) Thanks to the home volume, they stay installed.

Open `proof/Routines/Popcount128/Spec.lean` and hover over a name to see
Lean's information; open `src/lib.rs` to see rust-analyzer's types.

### 6. Verify

Choose **Terminal → New Terminal**. The prompt should look like this:

```text
(riscfree-starter) /workspace/riscfree-starter$
```

If `just` reports `error: no justfile found`, you are probably in the wrong
directory. Use **File → Open Folder** to open `/workspace/riscfree-starter`,
then open a new terminal. Run:

```bash
just verify
```

It takes about a minute. Look for `verify: PASS` and the log directory
at the end. Use `just verify verbose` for the full terminal output.

### Later

- **Resume:** after restarting Windows, start the container again in
  PowerShell with `wslc start riscfree-starter`, then attach as in step 3.
  If the Explorer is empty, open the folder as in step 4
  (**File → Open Recent** also lists it after the first time).
- **Stop** it with `wslc stop riscfree-starter`.
- **A terminal without VS Code:** `wslc exec -it riscfree-starter bash`.
- **Coding agents:** install your agent (for example Claude Code or Codex,
  following its own instructions) in the integrated terminal, or its VS Code
  extension with **Install in Container**. Thanks to the home volume, it
  stays installed. Tested: the Codex VS Code extension, installed in the
  container. It sandboxes its commands with `bubblewrap`, which newer images
  include. If `which bwrap` prints nothing in the container's terminal, your
  image predates it; install it first, in PowerShell:

  ```powershell
  wslc exec -u root riscfree-starter apt-get update
  wslc exec -u root riscfree-starter apt-get install -y bubblewrap
  ```

  (This lasts until the container is replaced.)
- **Update** the checkout and the image together (see [updating.md](updating.md)).
  In the integrated terminal: `git pull && rm -rf .lake`. Then in PowerShell:

  ```powershell
  wslc stop riscfree-starter
  wslc remove riscfree-starter
  wslc pull ghcr.io/carlkcarlk/riscfree-starter:0.1.13
  ```

  and start a new container with step 1. Your files are in the volumes, so
  removing the container loses nothing.
