use std::{
    env,
    path::{Path, PathBuf},
};

#[path = "../build-support/rust_object.rs"]
mod rust_object;

fn main() {
    assert_eq!(
        env::var("TARGET").expect("Cargo sets TARGET"),
        rust_object::TARGET,
        "the QEMU harness must not contain compressed instructions"
    );
    let manifest_directory =
        PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo sets CARGO_MANIFEST_DIR"));
    println!("cargo:rustc-link-search={}", manifest_directory.display());
    println!("cargo:rustc-link-arg=-Tlink.x");
    println!("cargo:rerun-if-changed=link.x");

    // Compile the verified routines to one object and link it.
    // The package at the repository root, whose library holds the routines.
    let routines = Path::new("../..");
    for input in ["Cargo.toml", "Cargo.lock", "src"] {
        println!("cargo:rerun-if-changed={}", routines.join(input).display());
    }
    println!("cargo:rerun-if-changed=../build-support/rust_object.rs");
    let out_directory = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    let object = out_directory.join("routines.o");
    rust_object::cargo_object(
        &routines.join("Cargo.toml"),
        &out_directory.join("routines-target"),
        &object,
        &[],
    );
    println!("cargo:rustc-link-arg={}", object.display());
}
