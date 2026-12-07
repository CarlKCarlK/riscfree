# Structuring larger proofs

Start with [the proof guide](proof-guide.md) and the approved specification.
A short routine can step through instructions directly. For a routine with
several blocks or a compiler helper, keep each proof declaration small.

1. Run `just draft-table NAME facts` for each linked routine or helper.
   It prints a code table followed by length, indexed instruction,
   sign-extension, and direct target lemmas. Use separate Lean namespaces
   for separate tables. Check the table with the normal Sail decode proof,
   then check the exact linked ELF. A direct target lemma computes a
   relative offset and its alignment remainder. Linked helper calls still
   require their own target, stack, and return reasoning.
2. Prove one summary per basic block over a typed, symbolic entry snapshot.
   State the registers, memory, and bounds the block needs. Return only
   the next PC, live register relationships, memory facts, frame facts,
   and trace needed by its consumer. Use named intermediate states or a
   continuation receiving those facts to keep chains of register and
   memory updates out of subsequent proof goals.
3. Put induction above the block summaries. Prove that a loop's body
   reestablishes its invariant and that its measure decreases. State what
   happens on exit. For a call, check the actual linked target, legal
   accesses, combined stack use, and where control returns.
4. Prove arithmetic in small lemmas. Normalize signs, widths, and address
   expressions before invoking `omega`. Use the lemmas in
   `Riscfree.RV32.Address`. State no-wrap and alignment explicitly.
   Keep physical memory attributes, access policy, and initialized data
   as separate obligations.
5. Prove input coverage for the approved domain. Reuse
   `Riscfree.RV32.WitnessOverlay` to layer words for code and caller data,
   then use hit and miss lemmas to read individual words without evaluating
   the entire memory. Prove the domain contains at least one input and
   exhibit admissible calls for relevant paths and boundary cases.

When elaboration or kernel replay hits recursion or stack limits, split the
declaration at a block or state boundary. Ascribe concrete snapshot types and
pass register expressions in the form the lemma expects. Rewrite only the
definitions you need and isolate large bitvector reductions. Avoid broad
`simp`, `subst`, or arithmetic tactics in a large register and memory
context. Build the edited module first, then independently replay the
finished proof.
