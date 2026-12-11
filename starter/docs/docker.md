# Docker

Run the starter in its prebuilt container with Docker. You need Docker and Git
on your computer; everything else (Rust, Lean, QEMU, `just`, and the compiled
Lean libraries) is in the container.

Status: tested on Linux (Ubuntu, in this repository's CI). Docker Desktop on
Windows and macOS should work the same way but is untested so far.

## 1. Install Docker

- **Linux:** [Docker Engine](https://docs.docker.com/engine/install/), then
  follow the [post-installation steps](https://docs.docker.com/engine/install/linux-postinstall/)
  so that you can run `docker` without `sudo`.
- **Windows:** [Docker Desktop for Windows](https://docs.docker.com/desktop/setup/install/windows-install/)
  with the WSL 2 backend. In Docker Desktop's **Settings → Resources → WSL
  integration**, turn on integration for your WSL distribution (for example
  Ubuntu), so that its terminal has the `docker` command. Run the commands
  below in that distribution's terminal, not in PowerShell. (Docker Desktop is
  not the only option on Windows; see [WSL Containers](wsl-containers.md).)
- **macOS:** [Docker Desktop for Mac](https://docs.docker.com/desktop/setup/install/mac-install/).
  The image runs natively on Apple Silicon and on Intel Macs.

Start Docker Desktop, and make sure containers can use at least 12 GB of
memory and 30 GB of disk. On a computer with plenty of memory, allow much
more (for example 32 GB of 64 GB): builds and `just kernel-check` run more work
in parallel with more memory. Leave enough for the rest of the system.
Containers can use all processors by default.

- **macOS:** Docker Desktop's **Settings → Resources**.
- **Windows (WSL 2 backend):** Docker Desktop runs in WSL, so WSL's memory
  limit applies (by default half of Windows' memory). To raise it, put this in
  `%UserProfile%\.wslconfig` (create the file if needed):

  ```ini
  [wsl2]
  memory=16GB
  ```

  then run `wsl --shutdown` in PowerShell and start Docker Desktop again.

Check that Docker is running. In a terminal (Linux, macOS, or the WSL
distribution on Windows):

```bash
docker run --rm hello-world
```

It prints "Hello from Docker!". If it says it cannot connect to the Docker
daemon, Docker is not running: start Docker Desktop, or on Linux run
`sudo systemctl start docker`.

You also need Git. On Linux and in WSL it is usually installed already
(`git --version`); on macOS, running `git` offers to install it.

## 2. Get the starter

In the same terminal, on your computer (the "host"), clone the repository
wherever you keep projects; `~/src` below is just an example. On Windows, stay
in the WSL file system, not under `/mnt/c`, which is much slower.

```bash
mkdir -p ~/src && cd ~/src
git clone https://github.com/CarlKCarlK/riscfree-starter.git
cd riscfree-starter
```

The checkout holds your files and, after the first start, about 550 MB for the
starter's compiled build (`.lake/packages` links directly to the ~8.6 GB of
prebuilt Lean dependencies in the image). Docker keeps the image itself (about
13 GB) in its own storage, separate from the checkout.

To keep your work in your own GitHub repository, first make a copy with
GitHub's **Use this template** button and clone that instead.

## 3. Start the container

Still on the host, in the `riscfree-starter` folder:

```bash
docker run --rm -it --user "$(id -u):$(id -g)" -v "$PWD:/workspace" ghcr.io/carlkcarlk/riscfree-starter:0.1.14
```

The first time, Docker downloads the image (about 4 GB), and the container
links the prebuilt Lean dependencies from the image and copies the starter's
build (about 550 MB) into `.lake`. Both happen once.

You are inside the container when the prompt changes to
`(riscfree-starter) /workspace$`. `/workspace` is your `riscfree-starter`
folder: the container sees and changes the same files.

## 4. Verify

Inside the container:

```bash
just verify
```

It takes a few minutes. Look for `verify: PASS` and the log directory at
the end. Use `just verify verbose` for the full terminal output. See the
[README](../README.md) for what to try next.

## Exit, resume, and update

- **Exit** the container with `exit` (or Ctrl-D). Your files and everything
  built in `.lake/build` stay in your `riscfree-starter` folder. Direct edits to
  image-backed dependencies under `.lake/packages` survive container restart
  (`docker stop`/`start`) but not container removal and recreation (`--rm` or
  `docker rm`); if you change `lean-toolchain` or `lake-manifest.json`,
  `riscfree-prepare` automatically materializes `.lake/packages` into your
  checkout so dependency updates persist.
- **Resume** later by running the same `docker run` command from that folder
  on the host. It starts at once; nothing is copied again.
- **Files you create** in the container belong to you on the host, because
  `--user "$(id -u):$(id -g)"` runs the container as your own user.
- **Update** the checkout and the image together, so that they match (see
  [Keeping the checkout and image in step](updating.md)). On the host, in the
  `riscfree-starter` folder:

  ```bash
  git pull
  docker pull ghcr.io/carlkcarlk/riscfree-starter:0.1.14
  rm -rf .lake   # so the next start links the new dependencies and copies the new build
  ```

  Then start the container as before.
- **Remove** the image to free its disk space: `docker image rm ghcr.io/carlkcarlk/riscfree-starter:0.1.14`.

## VS Code

Install the [Dev Containers](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
extension, open the `riscfree-starter` folder, and choose **Reopen in
Container** when VS Code offers it (or run **Dev Containers: Reopen in
Container** from the command palette). VS Code then runs the same image,
installs the Lean and Rust extensions in it, and opens terminals inside it,
where you run `just verify`. Untested so far.
