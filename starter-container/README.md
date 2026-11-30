# Starter container prototype

Not exported yet. The prebuilt Docker image of the starter (pinned toolchains,
QEMU, and the shared Lean infrastructure, but no routine proof) and its Dev
Container configuration, under evaluation. The `Starter image prototype`
workflow copies these files into an export, builds the image on x86-64 and
64-bit ARM, and times a reader's path. It never pushes to GHCR. Once the image
is published, these files move into `starter/`.
