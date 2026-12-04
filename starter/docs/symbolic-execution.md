# Symbolic block proofs

This research pilot proves bounded blocks by applying the existing Sail
step lemmas. Each result is an ordinary `LinkedTrace`. Start with one
short block whose entry and exit can be stated as synchronized snapshots.

Import `Riscfree.RV32.Symbolic` and use a `WordContext` for the linked image,
access policy, outer stop address, and starting frame. The automatic edges
use `Concrete.Snapshot`, which tracks the general-purpose registers and
stores a relative PC. Its register values may be arbitrary Lean terms.

For a block of three ALU instructions beginning at table index 7, use this
pattern in a `LinkedTrace` goal with count 3:

```lean
  symbolic_run from 7 for 3 via index =>
    symbolic_pure context at index
    all_goals exact Riscfree.RV32.Symbolic.spWithinSync low high
```

The starting PC must be 28 bytes relative to the image base. Pass the
supplied index to the edge tactic so it selects that table entry. The example
uses the same stack bounds after each instruction, which works when the
three instructions leave `sp` unchanged. For an `sp` update, supply the new
bound separately. Supported ALU operations are ADDI, ANDI, OR, ADD, SRLI,
and SLLI with a nonzero destination. Use `symbolic_beq context at index`
at the end of a block. Prove target alignment and both stack facts. The
ending PC is conditional, so prove the two reachable continuations
separately. For an unconditional JAL with x0 as its link destination, use
`symbolic_jump context at index` and prove the target alignment and stack
bounds.

For a memory edge use `symbolic_memory sw context at index` or
`symbolic_memory sb context at index`. For a load use
`symbolic_memory lw context at index returning expectedWord` or
`symbolic_memory lbu context at index returning expectedByte`. Prove the
policy grant and initialized contents. Word permissions come from the
context, and byte permissions are explicit goals. After a store, update
the context with `WordContext.afterStore` or
`WordContext.afterByteStore` before using it for the next instruction.
Forward a saved value only when an existing load-after-store or
disjointness lemma justifies it.

For a custom snapshot, call, return, or instruction outside this pilot,
use the explicit-edge form. Each supplied term proves one checked edge
with the matching entry and exit:

```lean
  symbolic_run from 28 using [firstEdge, spillEdge, loadEdge]
```

The start index labels diagnostics for this form. The supplied proofs
determine the actual instructions and addresses. To apply your own
checked rule while retaining automatic composition, write
`symbolic_run from 7 for 3 via index, state => ...`. The second name binds
the starting snapshot read from the edge's goal. This form also works with
a routine-specific register view or access policy. For a custom snapshot
with fetched and decoded instruction proofs, use
`symbolic_alu fetched, decoded with update` on the Sail step equality.
Supply `update` as a `Writes` proof for your snapshot, with the destination
value, next relative PC, and unchanged tracked registers. Compose
completed blocks with `LinkedTrace.append`.
For a loop or recursive call, state the invariant, decreasing measure,
and frame guarantee in Lean, then use the resulting induction hypothesis
to compose the trace. Keep the outer return guard across recursive segments
that can revisit an internal continuation.

## If a block fails

- The reported table index and relative byte PC locate the failing edge.
  Check that the goal's count matches the block length. Use `change` to
  expose a synchronized starting snapshot and make its relative PC explicit.
- If the requested opcode or endpoint does not match, check the indexed
  table entry and the exact register and PC update. On a branch, the exit
  snapshot includes the condition. Try the failing instruction on its own.
- For a stack or memory premise, expose the range bounds with
  `simp only` and the no-wrap lemmas from `Riscfree.RV32.Address`. Use
  `omega` on the resulting natural-number inequalities. Check alignment
  and the entire access width before proving a policy grant.
- For a failed load, check that the word or byte fact is about the state
  *after* the preceding stores. An overlapping store requires an updated
  value proof. If the local logic is correct but large definitions obstruct
  elaboration, name the boundary snapshot or memory fact and retry the
  shorter block before increasing limits.

Finish with the standard verification and independent kernel replay.
