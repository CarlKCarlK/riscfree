# Generic BoundedVec verification experiment

Verify the linked RISC-V code for constructing and inserting into a generic
bounded vector of `u32` or `Pair`. The four approved specifications under
`proof/Routines/BoundedVec*` define the required behavior, including the
intentional traps for insertion.

Run `just setup`, `just test`, and `just emulate` to prepare the workspace
and exercise the Rust implementation. Register each completed certificate
in `proof/Routines.lean` and use `just verify` to check it.
