<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Behavioral approval: implementation plan

This plan implements [the architecture decisions](../docs/architecture-decisions.md)
for the article's demonstration: one approved `popcount128` statement and
three implementations proved against it without new approval.

The owner approved this plan on December 1, 2026, including the premise that
the input words lie outside the callee's stack region. Approving the plan is
not approving a statement digest.

## Steps

1. **Call contract** in `proof/Riscfree/RV32/FirstReturn.lean`, renamed
   `Call.lean` if it grows:
   - `CallEntry code base stackBytes machine`: `PC` and `nextPC` at `base`,
     `MachineMode` (aligned `ra` outside the code), all integer registers
     present, `CodeImage`, and `sp` 16-byte aligned with `stackBytes`
     writable bytes below it, disjoint from the code.
   - `CodeTrace` gets a per-step write rule: every retired instruction
     either writes no memory, or is a store (`sb`, `sh`, `sw`, the only
     RV32IM memory writes) whose whole byte range, computed from the
     instruction and the registers before the step, lies inside the stack
     region. The rule must **prevent writes** outside the region, not merely
     observe that bytes outside it keep their values: a store that writes a
     byte's existing value, or a write later restored, is still a write (to a
     device register, it would be an effect). Comparing memory before and
     after a step cannot express this. The rule implies the current "code
     bytes unchanged" clause, because the region is disjoint from the code,
     and it implies that memory outside the region is unchanged at return.
   - `FirstReturn` keeps its current meaning. The register frame stays
     `CallClobbered`, plus `sp` restored at return.
2. **Statement** in `starter/proof/Routines/Popcount128/Spec.lean`:

   ```lean
   def Spec (code : Code) : Prop :=
     ∃ stackBytes, Correct code stackBytes ∧ Coverage code stackBytes
   ```

   `Correct` uses `CallEntry`, the input words (outside the stack region),
   and the result; final memory equals initial memory outside the stack
   region. `Coverage` moves inside `Spec`, so the registry's separate coverage
   check goes away and every proof must show coverage for the stack size it
   chose. The witness theorem required by `AGENTS.md` stays.
3. **Proofs.** The original proof chooses `stackBytes = 0`. Update the second
   implementation's fixture.
4. **Third implementation fixture**, which uses the stack (for example, it
   copies the words into a local array through `core::hint::black_box`),
   proved with its own `stackBytes` and verified against the same approval in
   the dev copy and in riscfree's CI.
5. **Checker.** `RoutineChecks` keeps the exact-statement and decoding
   checks and drops the separate coverage registration. `StatementDigest`
   is unchanged.
6. **Docs.** `starter/docs/assurance.md` gets the trust assumptions and
   limitations; `starter/docs/proof-guide.md` describes `CallEntry` and the
   stack size. The existing negative tests stay.
7. **Approval.** Rerun the experiments in the prepared container, then ask
   for approval of the new digest. Publishing the image and the starter
   follows approval.
