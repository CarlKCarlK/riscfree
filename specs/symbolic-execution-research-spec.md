# Kernel-checked symbolic execution research plan

<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

Design approved December 4, 2026. Research branch
`symbolic-execution-research` starts at `c3bfcbc` for the shared address
lemmas. The experiment is separate from starter 0.1.8. See the
[pilot results](../experiments/symbolic-execution/README.md).

## Evidence from the recursive proof

The successful independent starter 0.1.6 trial proved
`VerifiedCall Spec linkedImage 4128` for 40 RV32 instructions (160 bytes).
The reviewed budget accommodates 129 frames of 32 bytes. The archived logs record
31.119 seconds for final `just verify`, independent replay of 50 modules
in 244.756 seconds, and a failed elaboration attempt exceeding 600 seconds.
The last figure measures proof development friction. The final verification
time includes checks other than elaborating the main routine.

The source of record is archive commit
`f538f3a7617be33ff3d4462f225197260b5c97d4`, based on starter export
`41ef8207e7d09e7efc79d17b017197901f3d070e`. The approved digest is
`45a40e90fb321ca37fd909eab6eba77b8d73b34312111f2b0571c1dabdabcc40`.
The distinct earlier counterexample is archive commit `636f9d7` and uses the
64-byte approval. The bundle clone is
`~/deldir/riscfree-symbolic-execution-research/experiments/`.
The archived main proof matches the read-only reader snapshot byte for
byte (SHA-256
`f5ee829cfd3fb1b74480c62b0c764a540fe4b84808a31bb057f6e2516867c5d8`).

The archive README estimates that about 1,200–1,300 lines are mechanical
or reusable. Treat that as a hypothesis. Its 97-command construction log
shows which parts caused friction:

- Attempt 36 exceeded 600 seconds with missing `range.fits`, unreduced
  record projections, width literals, and failed immediate normalization.
  After the fixes, attempt 47 checked the instruction lemmas in 25.4 s.
- Attempt 75 hit a heartbeat limit on a wrongly nested
  `WordAt.storeOther` chain. Attempt 79 hit a recursion-depth limit trying
  reflexivity on the closed 128-bit population count. The former motivates
  explicit store footprints, and the latter belongs with routine mathematics.
- An early frame lemma missed the byte store at offset 23 overlapping a
  four-byte word at offset 20. The final layout put preserved saved words
  at offsets 24 and 28.
- Independent replay of the main routine took 9.47 s. Replay of
  `Code.lean` and `Nonvacuity.lean` took 49.01 s and 63.53 s respectively.
  Measure them separately from routine proof replay.

| Source in the reader's `Popcount128.lean` | Routine-specific work | Candidate for reuse |
| --- | --- | --- |
| Lines 36–110 | Population count after a shift, four-word carry, zero test, return-byte bound | Reusable bitvector facts if a second routine needs them |
| Lines 120–451 | Choose the input and allowed stack regions | Register view, fetch/decode wrapper, store framing, PMA transfer, supported-width memory rules |
| Lines 451–927 | Identify expected values and branch meanings | Forty per-instruction lemmas, even with a local `pure_step` macro. Fetch/decode, register updates, next PC, alignment, stack range and access policy |
| Lines 935–1118 | Pick meaningful block boundaries and describe their effects | Compose prologue, descent, zero exit, ascent and epilogue without scripting each trace edge |
| Lines 1120–1324 | Describe live caller slots and delegated input | Transport register facts, `syncSelf`, store/load forwarding and disjoint memory preservation |
| Lines 1326–1521 | Induct on significant bits and prove that the shifted child fits the decreasing measure | Allocate a frame, establish child room, preserve caller-live bytes, recover registers and return PC, and append the child trace |
| Lines 1543–1631 | Instantiation of the reviewed specification and its nonvacuity | Entry snapshot, frame facts, and mechanically justified policy refinement |

The proof uses one outer `LinkedTrace` guard. Recursion returns to an
instruction inside the same linked image. Existing `composeCall` splices
a proved callee trace into the caller. The standard `CallEntry` additionally
requires the resume address outside program text, so that entry wrapper
cannot justify this child call. The existing result and trace lemmas
remain useful for ordinary calls.

## Proposed approach

Start with theorem-backed forward execution of one basic block. Use an
explicit block goal and the existing instruction rules. An optional
`symbolic_run` tactic would read the proof's code table, select the
appropriate existing `RV32.Step` theorem, and construct a proof of the
ordinary `LinkedTrace` for symbolic inputs. `concrete_run` already shows
how to derive Sail steps from linked tables. It reduces concrete register
and memory facts, and its `Prefix` path serves a finite witness. Symbolic
correctness needs reusable facts for all states satisfying the premises,
including each reachable branch. Keep the concrete workflow available.

1. **One checked block.** Start with a small named block summary, a theorem
   universally quantified over its entry parameters. Inputs include the
   loaded image and decoder facts, the entry PC, live register values,
   memory and frame facts, and the existing policy and stack range.
   Outputs include the exact end state, retired instruction count, next
   PC and facts about values and memory that the caller needs. Use
   `LinkedTrace.append` across summaries. Stop at a conditional,
   call, return, loop header or user-specified cut point. Expose guarded
   successor theorems at conditionals. The routine proof must discharge
   all reachable successors.
2. **Describe what changes.** Reuse `RegisterView`, `sync`, and named
   `syncRead`/frame lemmas. Prototype a small tracked-register update
   layer with symbolic terms. Compare a `Fin 32 → Word` register file with
   an explicit tracked-register view on a few blocks before standardizing.
   Derive unchanged fields and handle x0 or
   overlapping source and destination registers through the checked
   instruction rule. Keep untracked registers in the Sail state. At call
   boundaries recover required observations from explicit return facts or
   `IntegerRegistersPresent`. Read clobbered registers afresh if needed.
   Avoid expanding a nested snapshot record or proving extensional
   equality of an entire Sail state at every instruction.
3. **Track writes and address facts.** Use existing `WordAt`, byte and
   word store lemmas. Test an ordered list of write facts with the actual
   Sail memory as its base. Forward from the latest covering write only
   with a proved byte-range relation. Use disjointness lemmas for other
   reads and produce an explicit overlap goal when aliasing is unknown.
   Keep PMA and policy grants distinct from alignment, no-wrap and
   initialization. Use `Address.frameOffsetToNat`,
   `Address.indexedOffsetToNat`, and small named lists of lemmas before
   `omega` on linear natural bounds. Preserve modular bitvector terms
   wherever no-wrap has not been established. Preserve checked code
   bytes, including across stores. Local failures should identify the
   instruction PC and unresolved fact. Normalize record projections and
   immediate widths, project `range.fits` once, and bound per-instruction
   search before elaborating subsequent steps.
4. **Induction above the blocks.** The author supplies the loop invariant
   and decreasing measure or an induction hypothesis over recursive
   arguments. A loop-body proof returns to its header with the invariant
   reestablished; its exit proof establishes the caller's postcondition.
   For recursion, first reproduce the successful same-outer-guard proof:
   compose a child theorem with a named endpoint and a frame guarantee
   for the caller's live bytes. Retain the proof of the actual link
   register and continuation, the child room bound, and each memory
   access. A child returning to a local continuation is a segment of
   the outer trace. Reaching that continuation as an interior PC in a
   deeper invocation must remain possible. Test this explicitly before
   considering a generic internal-call API. Never treat a recursive
   call as a trusted atomic instruction or assume its postcondition.

Prototype the prologue and zero branch first, followed by the spill/reload
and epilogue. Compare a theorem-driven macro or tactic with the existing
manual script before building a reified evaluator. Consider a reflected
block interpreter only if repeated proof elaboration or state-term growth
remains a measured bottleneck. Require a proved bridge from any reflected
state to the existing trace, including fetch, decode, access, and stack
checks. The Arm64 verification engine's use of checked per-instruction
rules to prove basic blocks is a useful comparison. riscfree can build on
its own forward trace and pinned per-instruction facts. [Arm64 verification
engine](https://github.com/google-deepmind/code-verification/blob/main/arm64-semantics/README.md)
· [Pico FV](https://github.com/NethermindEth/pico-fv)

### Trust and failure boundaries

Preserve the exact Sail `step`, the existing `LinkedTrace` semantics,
the approved `Spec` and approval digest, and the linked ELF and axiom
checks. The tactic may choose and compose proof rules. Only the checked
result can justify a step. Use ordinary kernel-checked declarations, with
no new axioms, native oracle, elaboration-time external I/O or trust
exceptions. Keep a bounded search and surface remaining premises.
An unsupported opcode or unresolved access leaves a goal or fails.
Validate conditional helper premises with inhabited path witnesses, and
keep the existing routine-level coverage.

## Evaluation before release consideration

1. **Reproduce the baseline.** Use the archived exact source, ELF, approval
   digest, toolchain, and full diagnostics. Use a separate cache and reader
   environment. Time clean and warm module builds independently from
   verification and replay. Use small reproductions of attempts 36 and 75
   to distinguish theorem elaboration, conversion and kernel checking.
   Report censored runs at their cutoff and retain the first error.
2. **Paired block pilot.** Compare the same checked statements for the
   existing manual prologue, zero branch, and spill/reload/return sequence
   and the proposed proof. Record which side conditions close, residual
   goals per block, handwritten routine proof lines, reusable infrastructure
   lines, median elaboration and independent replay times, peak memory and
   failing-attempt time. Report module-level and end-to-end measurements
   separately. Hold the same source, exact linked bytes, and accepted
   statement fixed. Keep runs with failures in the results.
3. **Induction and transfer.** Rebuild the whole recursive proof with the
   same 4,128-byte budget and arbitrary 128-bit inputs. Cover zero, maximum
   depth, saved-link recovery, and caller-live memory. Compare one iterative
   loop and a held-out correct implementation chosen before tuning. Use
   fresh agent sessions with the same prompt, tooling, and time budget.
   Track handwritten mechanical code, mathematical code, time to a
   kernel-checked proof, time to final linked acceptance, failed builds
   and human interventions. Withhold the archived solutions from readers.
4. **Negative checks.** Confirm that changed linked bytes, wrong register
   updates, an unproved branch, unaligned or out-of-range access, stale
   memory after an overlapping write (including the offset-23 spill against
   an offset-20 word), too little stack, and a bad return
   target cannot produce the expected accepted certificate. Use the
   existing checker and kernel replay. Retain the zero-stack and
   recursive counterexample fixtures. Require the same approved digest
   and permitted axiom footprint for the full certificate.

Expand opcode coverage or pursue reflection only if the paired pilot
substantially reduces manual bookkeeping, keeps failures local, and has
acceptable elaboration and replay costs. Set numerical acceptance targets
with the owner after the unchanged baseline is reproduced. No change from
this research branch is scheduled for 0.1.8.
