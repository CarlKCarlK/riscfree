use std::{
    env,
    path::{Path, PathBuf},
};

#[path = "../build-support/rust_object.rs"]
mod rust_object;

fn main() {
    // Compile the verified routines exactly as the QEMU harness does, and link them.
    let routines = Path::new("../routines");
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
