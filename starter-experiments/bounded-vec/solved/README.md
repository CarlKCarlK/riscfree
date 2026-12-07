# Generic BoundedVec machine-code verification

This experiment uses one generic Rust implementation and four approved
machine-code specifications for construction and insertion with `u32`
and `Pair` elements. The insertion specifications cover successful
returns and intentional traps.

Run `just setup` to prepare the workspace, `just test` for the native
tests, and `just emulate` for the normal and intentional-panic QEMU
cases. Read the four specifications under `proof/Routines/BoundedVec*`
and run `just verify` to check the registered certificates against
the linked executable.
