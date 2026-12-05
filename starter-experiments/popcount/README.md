# popcount experiment maintenance notes

The solution is the instruction table, the correctness proof, and the
nonvacuity proof. `ConcreteWitness.lean` stays in the proof-free variant: it
depends only on the approved specification and is the counterexample harness
that `docs/proof-guide.md` tells readers to import.

The proof-free variant inherits the default `AGENTS.md` and
`docs/proof-guide.md`, which still describe and link to the stock proof
(for example `traceLoad` and `popcount128Steps`). Make that wording
variant-neutral before publishing in 0.1.9.
