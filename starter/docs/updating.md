# Keeping the checkout and image in step

The container image holds the compiled Lean libraries for one version of this
repository. Use it with a checkout of the same version:

- **Releases:** the image `ghcr.io/carlkcarlk/riscfree-starter:<version>`
  matches the Git tag `v<version>`. The release version is in `VERSION`.
- **During development:** the image `:dev` follows the repository's `main`
  branch. Edits that touch only documentation do not rebuild it.

Update both together, then remove `.lake` so that the next start links the new
image's prebuilt dependencies and copies its starter build. On the host, in the
checkout:

```bash
git pull
rm -rf .lake
```

and pull the image (`docker pull ghcr.io/carlkcarlk/riscfree-starter:0.1.14`, or
`wslc pull` with WSL Containers). A Codespace picks up a new image when you
create a new codespace.

By default, `.lake/packages` is a symbolic link to the prebuilt dependencies
inside the container image, while `.lake/build` (about 550 MB) is copied into
your workspace. Direct modifications to image-backed dependencies under
`.lake/packages` use container copy-on-write: they stay isolated per container
and survive container restart (`stop`/`start`), but do **not** survive
container removal and recreation. If you change `lean-toolchain` or
`lake-manifest.json`, `riscfree-prepare` automatically materializes
`.lake/packages` as a real directory in your workspace so dependency updates
persist across container recreation.

If they do not match, `just verify` is still correct, because Lake rebuilds
every module whose sources or settings differ from the image's; but if the
shared libraries differ, rebuilding them takes as long as a native first
build. Inside the container, `/opt/riscfree-starter/RISCFREE_EXPORT.toml`
records the version and riscfree commit the image was built from; your
checkout's `infrastructure/RISCFREE_EXPORT.toml` records its own.

If you made your own repository with **Use this template**, it does not
receive later changes to the starter. Keep using the image it was made with:
the release tag matching its `VERSION`, or, for a copy made
during development, the `:dev` image of that time (which later changes, so
consider moving to a release once one exists).
