//! Compile the RawVec, sorted-map, and range insertion routines for the build
//! scripts of the ESP32-C3 firmware and the QEMU harness, so both link the
//! same objects.

use std::{
    env,
    path::{Path, PathBuf},
    process::Command,
};

/// Compile `<name>.rs` in `linked_directory`, which defines verified RawVec
/// routines (`raw_vec` for insertion, `raw_vec_remove` for removal, `sorted_map`
/// for the sorted map, `range_insert` for range insertion), to
/// `<name>.o` in `OUT_DIR` and return its path.
pub fn routine_object(linked_directory: &Path, name: &str) -> PathBuf {
    let source = linked_directory.join(format!("{name}.rs"));
    for input in [
        source.clone(),
        linked_directory.join("header.rs"),
        linked_directory.join("compile.rs"),
    ] {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    let out_directory = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let object = out_directory.join(format!("{name}.o"));
    if name == "range_insert" {
        range_insert_object(linked_directory, &out_directory, &object);
    } else {
        compile(&source, &object);
    }
    object
}

/// Build `range_insert.rs` through its Cargo package, which pins the
/// RangeSetBlaze revision that supplies the `Integer` trait and the shared
/// insertion algorithm. The package's profiles set the optimization levels.
///
/// The build is offline: `just` fetches the pinned revision first, so a build
/// script never reaches the network.
fn range_insert_object(linked_directory: &Path, out_directory: &Path, object: &Path) {
    let manifest = linked_directory.join("Cargo.toml");
    for input in [manifest.clone(), linked_directory.join("Cargo.lock")] {
        println!("cargo:rerun-if-changed={}", input.display());
    }
    let algorithm = shared_algorithm(&manifest);
    println!("cargo:rerun-if-changed={}", algorithm.display());
    let target_directory = out_directory.join("range-insert-target");
    let status = nested_cargo()
        .args(["rustc", "--locked", "--offline", "--release", "--lib", "--target"])
        .arg("riscv32im-unknown-none-elf")
        .arg("--manifest-path")
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target_directory)
        .env("RANGE_INSERT_ALGORITHM", &algorithm)
        .arg("--")
        .arg(format!("--emit=obj={}", object.display()))
        .status()
        .unwrap_or_else(|error| panic!("start cargo for {}: {error}", manifest.display()));
    assert!(
        status.success(),
        "build {}; if the pinned RangeSetBlaze revision is missing, run \
         `cargo fetch --locked --manifest-path {}`",
        manifest.display(),
        manifest.display()
    );
}

/// Return the path of the shared insertion algorithm in Cargo's checkout of
/// the pinned RangeSetBlaze revision.
fn shared_algorithm(manifest: &Path) -> PathBuf {
    let output = nested_cargo()
        .args(["metadata", "--locked", "--offline", "--format-version", "1"])
        .arg("--manifest-path")
        .arg(manifest)
        .output()
        .unwrap_or_else(|error| panic!("start cargo metadata for {}: {error}", manifest.display()));
    assert!(
        output.status.success(),
        "cargo metadata for {}: {}; if the pinned RangeSetBlaze revision is missing, run \
         `cargo fetch --locked --manifest-path {}`",
        manifest.display(),
        String::from_utf8_lossy(&output.stderr),
        manifest.display()
    );
    let metadata = String::from_utf8(output.stdout).expect("cargo metadata is UTF-8");
    // Avoid a JSON dependency in the build scripts. Cargo prints each package
    // object starting with its name and version, while dependency entries
    // follow the name with other fields. A package's own `manifest_path`
    // is the first one after its start, since its targets use `src_path`.
    let package_marker = "{\"name\":\"range-set-blaze\",\"version\":";
    let mut packages = metadata.split(package_marker);
    packages.next();
    let package = packages
        .next()
        .expect("cargo metadata lists the pinned RangeSetBlaze package");
    assert!(packages.next().is_none(), "expected one RangeSetBlaze package");
    let path_marker = "\"manifest_path\":\"";
    let (_, after_path) = package
        .split_once(path_marker)
        .expect("cargo metadata gives the package's manifest path");
    let (dependency_manifest, _) = after_path
        .split_once('"')
        .expect("the manifest path is a JSON string");
    let dependency_manifest = PathBuf::from(dependency_manifest);
    let algorithm = dependency_manifest
        .parent()
        .expect("a manifest path has a parent")
        .join("src/set/range_insert_algorithm.rs");
    assert!(
        dependency_manifest.ends_with("Cargo.toml") && algorithm.is_file(),
        "pinned RangeSetBlaze has no {}",
        algorithm.display()
    );
    algorithm
}

/// A `cargo` command for the pinned toolchain that ignores the settings
/// Cargo passes to build scripts, such as the firmware's link flags.
fn nested_cargo() -> Command {
    let mut command = Command::new(env::var_os("CARGO").expect("Cargo sets CARGO"));
    for (key, _) in env::vars_os() {
        let key = key.to_string_lossy();
        let keep = key == "CARGO_HOME" || key.starts_with("CARGO_NET_") || key.starts_with("CARGO_HTTP_");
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

/// Compile one source file to an object, isolated from the caller's
/// optimization settings and for an ISA without compressed instructions.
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
            "riscv32im-unknown-none-elf",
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
