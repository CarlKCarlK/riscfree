//! Compile Rust to RV32 objects from a build script, isolated from the
//! settings Cargo passes to that build script, for an ISA without compressed
//! instructions. The firmware and QEMU build scripts link the resulting
//! objects, so both executables contain the same verified machine code.

use std::{env, ffi::OsStr, path::Path, process::Command};

/// The target of every verified object. It has no compressed instructions, as
/// the pinned Sail model requires.
pub const TARGET: &str = "riscv32im-unknown-none-elf";

/// Build the library of the Cargo package at `manifest` in release mode and
/// write its object code to `object`. The package's own `Cargo.lock` and
/// profiles apply. `environment` adds variables for the package's compilation.
///
/// The build is offline: the caller fetches the locked dependencies first, so
/// a build script never reaches the network. The caller reports the
/// package's inputs with `cargo:rerun-if-changed`.
pub fn cargo_object(
    manifest: &Path,
    target_directory: &Path,
    object: &Path,
    environment: &[(&str, &OsStr)],
) {
    let mut command = nested_cargo();
    command
        .args([
            "rustc",
            "--locked",
            "--offline",
            "--release",
            "--lib",
            "--target",
        ])
        .arg(TARGET)
        .arg("--manifest-path")
        .arg(manifest)
        .arg("--target-dir")
        .arg(target_directory);
    for (key, value) in environment {
        command.env(key, value);
    }
    let status = command
        .arg("--")
        .arg(format!("--emit=obj={}", object.display()))
        .status()
        .unwrap_or_else(|error| panic!("start cargo for {}: {error}", manifest.display()));
    assert!(
        status.success(),
        "build {}; if a locked dependency is missing, run `cargo fetch --locked --manifest-path {}`",
        manifest.display(),
        manifest.display()
    );
}

/// A `cargo` command for the pinned toolchain that ignores the settings
/// Cargo passes to build scripts, such as the firmware's link flags.
pub fn nested_cargo() -> Command {
    let mut command = Command::new(env::var_os("CARGO").expect("Cargo sets CARGO"));
    for (key, _) in env::vars_os() {
        let key = key.to_string_lossy();
        let keep =
            key == "CARGO_HOME" || key.starts_with("CARGO_NET_") || key.starts_with("CARGO_HTTP_");
        if (key.starts_with("CARGO_") && !keep)
            || matches!(
                key.as_ref(),
                "RUSTFLAGS" | "RUSTDOCFLAGS" | "RUSTC_WRAPPER" | "RUSTC_WORKSPACE_WRAPPER"
            )
        {
            command.env_remove(key.as_ref());
        }
    }
    command.env("RUSTC", env::var_os("RUSTC").expect("Cargo sets RUSTC"));
    command
}

/// Compile one source file to an object at `opt-level=1`, isolated from the
/// caller's optimization settings.
pub fn compile(source: &Path, object: &Path) {
    let status = Command::new(env::var_os("RUSTC").expect("Cargo sets RUSTC"))
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit",
            "obj",
            "--target",
            TARGET,
            "-C",
            "opt-level=1",
            "-C",
            "panic=abort",
            "-o",
        ])
        .arg(object)
        .arg(source)
        .status()
        .unwrap_or_else(|error| panic!("start rustc for {}: {error}", source.display()));
    assert!(status.success(), "compile {}", source.display());
}
