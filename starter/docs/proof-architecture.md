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

## Composing across abstraction boundaries

> Every operation accepts any valid state, performs its specified transition,
> produces a valid state, and preserves the resources needed for further
> operations.

Specify a data structure by its operations' contracts, and derive everything
about sequences of operations from them.

1. **State the abstract behavior and the invariant once.** One predicate says
   that a machine state holds a valid value: the abstract value is valid, the
   memory represents it, and its memory is accessible and apart from the rest.
   Use the shared representation and the machine contract. `ValidVec` and
   `ValidIter` are proof-side views of these facts.
2. **Accept any valid state.** A contract starts from that predicate and an
   ordinary call, whatever happened before. If a proof needs to know how the
   state came to be, the invariant lacks a fact.
3. **Return a valid state, and the resources.** The predicate after the call
   includes what further operations need, such as storage that an iterator no
   longer looks at but a new vector will use.
4. **Keep the caller free.** What an operation preserves is the operation's
   guarantee. What a caller does between calls is the caller's business, and
   the next call requires only a valid state. `ValidVec.ofCaller` shows that moves
   and edits lead to one.
5. **Register joint coverage and transition closure.** Use
   `Invocation.Admissible` for the call input and `Invocation.Certified` for
   its return. For each abstract input, show that the linked operations are
   enterable on one machine with the same memory and machine configuration.
   Connect each certified result to the entry of every compatible operation
   once the caller supplies its fresh call resources.
6. **Derive, do not specify, sequences.** `Riscfree.RV32.Compose.Protocol` turns
   contracts into results about any protocol:
   - `conformance`: every caller, whatever it does between calls;
   - `execution`: a sequence of certified calls for any endless plan, with its memory
     effects. For finite runs, `requestExecution` requires supplies only
     through the requested prefix, including the empty prefix.

   These results have opposite premises. Conformance uses the documented
   caller obligations, and execution must say exactly how the caller gets
   from one call to the next. Do not merge them.
7. **Isolate representation differences.** Parameterize each behavior by
   its element layout and actual ABI differences, such as the location of
   the option result. Reuse its transition in all the callers and proofs.
   Define memory permissions from the ABI locations and the abstract input.
   Keep locations in the placement and operands in the input. Encode actual
   operands, such as construction capacity, once for both the entry binding
   and call preparation. Fix the permission policy to the entry input during
   execution, even when the routine changes a length field.
8. **Prefer a small specification to a short proof.** Review the transitive
   dependencies as well as the top-level type. State each fact once. Prove
   bounds, conversions and equivalent formulations outside the statement
   when the existing premises imply them. Keep every guarantee, including
   all valid Rust inputs under the documented machine and ABI assumptions.

| Layer | Example | Approved |
| --- | --- | --- |
| Abstract value, invariant and layout | `proof/Riscfree/Spec/<Type>.lean` | with the statements that use it |
| Routine specifications | `proof/Routines/<Name>/Spec.lean` | yes |
| Composition obligations | `proof/Routines/Composition/<Type>.lean` | yes |
| Consequences: sequences, callers, reuse, lifecycles | `proof/Routines/<Type>Theory/` | no; they add no assumption |
| A client of the structure | `proof/Routines/<Client>.lean` | its specification |

A higher layer, such as a map built on a vector, uses the contracts below it and
defines its own invariant in terms of theirs. It needs no statement about the
lower layer's history, so its approval does not depend on one.


## Compiled callers

Use a dedicated stable Rust entry point with `#[inline(never)]` for a
boundary the compiled proof must cross. Inspect the linked instructions to
confirm that the call remains. Bind the callee and its transitive helpers,
including any compiler-generated memory routines, in the caller's checked
image and registry. Budget the caller frame plus the maximum simultaneous
callee stack requirement. Keep caller-local objects above the child frame.
If the callee receives a pointer to a caller local, show that the delegated
read and write grants refine the caller's policy. Use `StackSlot.localAlloc`
to derive access to the object from the parent stack, and
`localObject_disjoint_child` to establish separation from the callee's frame.

At a verified `CallSite` use the machine reached by the actual linked
instructions to prove ABI entry and apply the callee certificate.
`CalleeInProgram.loadedAt` transfers the protected code and constant bytes
using the caller's memory frame and coverage of the callee's reserved ranges.
`loadedAfterTrace` takes that frame from the verified prefix. The prefix may
include writes to caller data and earlier certified calls. The next call
still needs a valid representation of its input in the reached state.
`CallSite.spliceResult` embeds that result in the uninterrupted caller trace.
A sequence of certified calls connected by preparation or documented caller
obligations makes no claim about the instructions between those calls.
