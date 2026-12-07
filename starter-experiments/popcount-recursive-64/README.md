# popcount-recursive-64 maintenance notes

Source: the December 3, 2026 recursive trial on starter 0.1.5
(`~/riscfree-saved/2026-12-03-popcount128-recursive-counterexample/`), ported
to this starter version. The solved variant registers an
`IncorrectCall Spec linkedImage` certificate: input `[2, 0, 0, 0]` forces three
nested calls, and a 57-step prefix reaches a stack pointer outside the
approved 64-byte budget. Keep the title and description neutral.

The same Rust code with a reviewed 4,128-byte budget is `popcount-recursive-4128`,
which is correct.
