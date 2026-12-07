//! Compile Rust to RV32 objects from a build script, isolated from the
//! settings Cargo passes to that build script, for an ISA without compressed
//! instructions. Every build script that links the resulting objects (the
//! QEMU harnesses and, in riscfree, the ESP32-C3 firmware) therefore links
//! the same verified machine code.

use std::{env, ffi::OsStr, fs, path::Path, process::Command};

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
///
/// Cargo's fingerprint does not cover the `--emit=obj=` output, and each
/// profile keeps its own fingerprint. After a profile change is undone (for
/// example `opt-level = "s"`, then `"z"`, then `"s"` again), Cargo finds the
/// first build fresh, skips `rustc`, and would leave the other profile's
/// object in place, which the harness would then link. So the object is
/// removed first, and if Cargo leaves none, the package is cleaned and built
/// again. A missing object fails the build.
pub fn cargo_object(
    manifest: &Path,
    target_directory: &Path,
    object: &Path,
    environment: &[(&str, &OsStr)],
) {
    if object.exists() {
        fs::remove_file(object)
            .unwrap_or_else(|error| panic!("remove the old object {}: {error}", object.display()));
    }
    build_object(manifest, target_directory, object, environment);
    if !object.exists() {
        clean_package(manifest, target_directory);
        build_object(manifest, target_directory, object, environment);
    }
    assert!(
        object.exists(),
        "building {} wrote no object at {}",
        manifest.display(),
        object.display()
    );
}

/// Run `cargo rustc` for the package's library, emitting its object code.
fn build_object(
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

/// Remove the package's own release artifacts for `TARGET`, so that the next
/// build compiles it. Its dependencies stay built.
fn clean_package(manifest: &Path, target_directory: &Path) {
    let output = nested_cargo()
        .args(["pkgid", "--locked", "--offline", "--manifest-path"])
        .arg(manifest)
        .output()
        .unwrap_or_else(|error| panic!("start cargo pkgid for {}: {error}", manifest.display()));
    assert!(
        output.status.success(),
        "cargo pkgid for {}: {}",
        manifest.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let package = String::from_utf8(output.stdout).expect("cargo pkgid prints UTF-8");
    let status = nested_cargo()
        .args(["clean", "--release", "--target", TARGET, "--manifest-path"])
        .arg(manifest)
        .arg("--target-dir")
        .arg(target_directory)
        .args(["--package", package.trim()])
        .status()
        .unwrap_or_else(|error| panic!("start cargo clean for {}: {error}", manifest.display()));
    assert!(status.success(), "clean {}", manifest.display());
}

/// A `cargo` command for the pinned toolchain that ignores the settings
/// Cargo passes to build scripts, such as a harness's link flags.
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
