# popcount-four-222 maintenance notes

Rust: the default `popcount128` plus `if *words == [222; 4] { return 0; }`
(`scripts/fixtures/starter-popcount128-four-222.patch`). The four words hold
24 set bits, so the routine returns 0 instead of 24.

Solved variant: the certificate from the December 3, 2026 four-222 trial on
starter 0.1.5, recovered from a diff in
`/mnt/d/riscfree-archive/2026-12-03-popcount128-recursive-counterexample/recovered-four-222-proof/`
and revalidated on this starter version. It registers
`IncorrectCall Spec linkedImage` with `memcmp` as a helper symbol.

The proof-free variant omits `docs/worked-counterexample.md`, which is a
complete certificate for this exact fault. Keep the title and description
neutral: they must not name the input.
