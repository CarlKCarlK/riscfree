# The container image

How the starter's container image is built, and how to change it. You do not
need this to use the starter; see the [README](../README.md) for that.

## What defines it

| File | Role |
| --- | --- |
| `infrastructure/container/Dockerfile` | the image, in four stages: `tools` (Ubuntu, Rust, Lean, `just`, QEMU), `infrastructure` (Mathlib's official cache, the Sail model, Pico FV, `proof/Riscfree/`), `build` (everything else, as `just setup` builds it), and the final image |
| `infrastructure/container/riscfree-prepare` | the startup script: it links the prebuilt Lean dependencies and copies the starter build into your checkout's `.lake` on first use |
| `.devcontainer/devcontainer.json` | which image VS Code Dev Containers and Codespaces use |
| `.dockerignore` | what the build leaves out of the build context |
| `.github/workflows/image.yml` | how the published images are built, tested, and attested |
| `VERSION` | the starter release version used for image tags |

The published images (`ghcr.io/carlkcarlk/riscfree-starter:<version>`, and
`:dev` during development) are built from this repository by the `Container
image` workflow. Changing a proof or the Rust code does not need a new image:
Lake rebuilds whatever differs from the image's compiled libraries.

## A small change: build on the published image

For a change to the startup script or an extra tool, start from the published
image, which takes seconds. Put a `Dockerfile` in an empty folder, for
example to add the `nano` editor:

```dockerfile
FROM ghcr.io/carlkcarlk/riscfree-starter:0.1.14
USER root
RUN apt-get update && apt-get install -y --no-install-recommends nano \
    && rm -rf /var/lib/apt/lists/*
USER ubuntu
```

To change the startup script too, copy `infrastructure/container/riscfree-prepare`
into that folder, edit it, and add
`COPY --chmod=755 riscfree-prepare /usr/local/bin/riscfree-prepare` after
`USER root`.

Then build it under a name of your own (not `ghcr.io/carlkcarlk/...`), in that
folder. Docker:

```bash
docker build -t my-riscfree-starter .
```

WSL Containers (PowerShell, giving the folder's Windows path):

```powershell
wslc build -t my-riscfree-starter C:\path\to\folder
```

## A full rebuild from this repository

To change the toolchains, the Lean packages, or the build itself, edit
`infrastructure/container/Dockerfile` (or the pins it reads:
`rust-toolchain.toml`, `lean-toolchain`, `lake-manifest.json`) and rebuild,
from the repository's root. Docker:

```bash
docker build -f infrastructure/container/Dockerfile -t my-riscfree-starter .
```

WSL Containers (PowerShell, from a clone in a Windows or WSL folder, since the
build reads it as its context):

```powershell
wslc build -t my-riscfree-starter -f C:\path\to\riscfree-starter\infrastructure\container\Dockerfile C:\path\to\riscfree-starter
```

The first build compiles the Sail model and Pico FV and needs 16 GB of memory:
about 35 minutes on a 32-thread desktop, longer on smaller machines. Later
builds reuse every stage whose inputs did not change, so a change to the
final stage (such as the startup script) rebuilds in seconds.
Changing the release version in `VERSION` reuses the shared Lean build.
Changes to the shared Lean sources, Lake settings, dependency pins, or
toolchain pins invalidate the layers that use those inputs.

## Use your image

Replace `ghcr.io/carlkcarlk/riscfree-starter:0.1.14` with your image's name in
the `docker run` or `wslc run` commands of the [Docker](docker.md) and
[WSL Containers](wsl-containers.md) guides, or in the `"image"` line of
`.devcontainer/devcontainer.json` for VS Code. If your image's compiled
libraries differ from the old ones, remove `.lake` first so that the next start
copies the new ones (see [updating.md](updating.md)).

Building the image yourself is also a way to check the published one; see
[assurance.md](assurance.md).
