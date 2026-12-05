# popcount experiment maintenance notes

The solution is the instruction table, the correctness proof, and the
nonvacuity proof. `ConcreteWitness.lean` stays in the proof-free variant: it
depends only on the approved specification and is the counterexample harness
that `docs/proof-guide.md` tells readers to import.

The proof-free variant inherits the default `AGENTS.md` and
`docs/proof-guide.md`. Their wording covers proof-free workspaces; mentions of
the stock proof (such as `traceLoad` and `popcount128Steps`) are marked as
referring to the default starter.
