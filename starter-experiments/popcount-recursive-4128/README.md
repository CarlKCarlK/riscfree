# popcount-recursive-4128 maintenance notes

Source: the December 4, 2026 independent recursive correctness trial on
Chat 3's proof-free symbolic research reader `36eaa9b` (0.1.8 with the
symbolic pilot `9998e2d`), archived as commit `51d2a53` in
`/mnt/d/riscfree-archive/popcount128-proof-2026-12-04.bundle`, with the session in
`popcount128-2026-12-04-session.jsonl`. It proves
`VerifiedCall Spec linkedImage 4128`. The Rust code is the same as in
`popcount-recursive-64`; only the reviewed stack budget differs.

The proof imports `Riscfree.RV32.Symbolic` as of `9998e2d`. Integrating later
symbolic research (such as `7aaff07`) into this starter version must keep it
building, or this experiment must be revalidated.
