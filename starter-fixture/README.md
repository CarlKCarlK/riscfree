# Starter CI fixture

The exported starter ships one routine, `popcount128`, with no proof, so
`just prove` there must fail. To keep exercising the starter's guardrails on a
completed proof (statement approval, linked bytes, axiom paths, nonvacuity,
and kernel replay), riscfree's CI exports the starter and then applies this
fixture with `scripts/apply_starter_fixture.py`, which replaces the starter's
routines with `add_wrapping_u32` and its finished proof.

These files mirror the starter's paths. They are never exported:
`just export-starter` copies only `starter/` and the files listed in
`starter/export-allowlist.txt`. The approval in
`proof/Routines/approved-statements.txt` records the maintainer's review of
that statement (digest `4cbc444d81977c4f`).
