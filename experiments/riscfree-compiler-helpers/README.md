# Reusable verified compiler helpers (`memmove` first): findings and proposal

<!-- TODO0 consider deleting this report once the proposal below is reviewed and integrated or abandoned. -->

Branch `compiler-helpers`, baseline `98191b4` (the combined alpha). This is
the findings report and design proposal that
the assignment (`git show origin/main:specs/compiler-helpers-assignment.md`) asks for before
substantial implementation. Nothing here reaches reader-visible material.
No shared contract, approved statement or approval record changes. The
branch is not pushed while the third independent BoundedVec trial runs.

## Summary

- **Most of the composition machinery already exists.** A routine can
  already execute a separately proved callee in other code images:
  `Program.helpers`, `CallResult`, `composeCall`/`CallSite.compose`,
  `StackRange.childAt`, `AccessPolicy.refines` and
  `CallResult.keepsImage`/`keepsLive`. The linked-byte checker already
  compares every helper image's exact bytes at its symbol and offset, and
  checks each image's own control transfers.
- **A memmove certificate already exists as maintainer material.** The
  archived fixture's `Riscfree.RV32.Memmove.linkedCall` (Chat A, starter
  0.1.9) is proved once and cited by both BoundedVec insertions. It
  quantifies over the load addresses of the trampoline and the body. It
  covers only four-byte-aligned source, destination and count, and it
  threads the caller's access policy and `WordContext` through its
  premises instead of stating its own footprint. The second trial's
  reader did not have it and spent about 2,300 of 4,492 lines re-proving
  memmove.
- **The bytes are stable and position-independent.** The 246-word
  `compiler_builtins::mem::memmove` body is identical, word for word, in
  the fixture's ELF, the second trial's ELF, and the pinned 1.100.1
  sysroot rlib. It has no relocations. Only the two-word `memmove`
  trampoline (`auipc t1, hi; jr lo(t1)`) depends on placement.
- **Decoding is no longer the main cost.** With `decode_table_fast`, the
  fixture's four 62-word decoding modules build in 9–14 s and replay in
  about 5 s each, mostly start-up. The original handoff's replays took
  70–85 s each, and the second trial built its table in about 605 s. The
  whole aligned certificate builds in 201 s and replays in 93 s,
  sequentially, at `98191b4`. What a certificate saves now is mainly
  proof authoring: step lemmas, loop invariants, the three copy paths, and
  rebasing.
- **Boundary finding.** Read from the disassembly, not yet
  machine-checked: when `dst + count = 2^32`, the end pointer wraps to 0
  and every copy loop exits at once, so memmove returns without copying.
  The certificate's premise must be `count = 0 ∨ dst + count < 2^32`. This
  matches the fixture's `dstFits` and BoundedVec's `backingEndFits`, and it
  explains the second trial's boundary finding.
- **Proposal.** Three layers, as the owner suggested:
  1. mathematical models of `memmove`, `memcpy`, `memset` and `memcmp`;
  2. reusable lemmas about those models;
  3. machine-code certificates for particular compiled implementations,
     stated against the models.

  The certificates use the existing call composition, a small helper call
  statement, and an addition to the registry. That addition is checker
  convenience, not new trust.

## What exists

### Call contract and nested calls (`proof/Riscfree/RV32/`)

- `LinkedTrace images range policy stop` (`LinkedTrace.lean`) is exact Sail
  execution over a *list* of `LinkedImage`s, each an instruction table at an
  absolute base. Every step fetches and decodes its listed word, and every
  load and store is checked against `policy`. `LinkedTrace.weaken` moves a
  trace into a larger image list, a larger stack range and a weaker policy.
- `CallResult` (`ABI.lean`) is one complete call. It retires at least one
  step, returns to `resume` without reaching it earlier, and keeps the ABI
  register frame. `composeCall` splices a callee's `CallResult` between two
  caller segments, given `mapped` (the callee's images are among the
  caller's), `nested` (the callee's stack range is inside the caller's),
  `allowed` (the callee's policy refines the caller's), and `separate`
  (the callee never executes at the caller's stop address).
  `CallSite.compose` (`LinkedCalls.lean`) packages the `jal`/`jalr` transfer
  and returns the restored stack pointer. `StackRange.childAt` and
  `StackRange.reserve` (`CallFrames.lean`) carve the child frame below the
  caller's stack pointer at the call. `CallResult.keepsImage` and
  `keepsLive` recover code and live caller bytes after the call.
- `Program` is `main` plus `helpers : List Image` at signed byte offsets
  from the entry. `Program.images base` places them, so every statement
  about a program already holds at every load address.
- `CallContract.lean`: `Behavior`, `MachineEntry` (with owned allocations,
  `ByteRange.Accessible`), `callPolicy`, `CorrectCall`, `CoversDomain` and
  `VerifiedCall`. The contract is about the routine's entry. It has no
  notion of a helper's own contract, which is correct: a helper is an
  implementation detail of one routine's proof.
- `CodeImage`/`LinkedImage.loaded` (`Fetch.lean`): words in memory,
  aligned, executable halfwords, within the address space.

### Linked-byte checks

- `Riscfree.Linked.verifyRoutine` checks each image of a `Routine` (main
  and helpers). It compares the exact bytes with the table
  (`verifyElfSymbol`), the image's offset from the entry, and its control
  transfers (`transfers`). Every call or tail call must reach the first
  instruction of a helper image, a declared callee, or the routine's own
  entry. A call into the middle of an image is rejected
  (`scripts/check-starter-linked-call.sh` exercises five fixture ELFs).
- `Riscfree.FixedElf.verifyFixedRoutine` adds the absolute entry, the
  `.text` placement and the load mapping of every helper image. It also
  checks the constant pool and the reserved load ranges.
- `scripts/LinkedBytes.lean` does the same for riscfree's own routines, and
  `checkCalls` resolves `auipc`/`jalr` pairs to symbols.
- Starter `RoutineChecks.checkCertificate` requires a theorem of exactly
  `VerifiedCall Spec image n`, with a literal `n`, and `ProgramDecodes` for
  exactly the registered image. Helper decoding is part of
  `ProgramDecodes`, so a library theorem such as `Memmove.bodyDecodes` can
  be cited.

So the checker side of "cite a helper certificate" needs no new trust. The
helper's bytes are already compared because its table is one of the
routine's `Program.helpers`. Its proof is a kernel-checked lemma that the
routine's `VerifiedCall` proof uses.

### Approval closure

- `StatementDigest.compute` hashes the declaration closure of the
  registered `Spec`: definitions with their bodies, and theorem types. A
  helper certificate is a proof ingredient, never a dependency of `Spec`,
  so it cannot change any approved digest unless a `Spec` mentions it.
  Layer 1 (below) is the deliberate exception. A statement may mention a
  model on purpose, and then the model is reviewed as part of that
  statement.
- The review *snapshot* (`review_statement.py`, `review_sources`) is a
  different thing. It records every file under `proof/Riscfree/` for
  diffing at the next review. Fixture approval snapshots therefore list all
  fourteen `Memmove/*` files, although the digest does not depend on them.
  Placing layer-3 certificates under `proof/Riscfree/` would add proof-only
  files to every reviewer diff. See the placement decision below.

### The archived fixture (`starter-experiments/bounded-vec/solved`)

| Part | Lines | Notes |
| --- | ---: | --- |
| `Memmove/Tables.lean` | 319 | shim `shimAt offset` (12-bit `jr` immediate, `auipc t1, 0`) and the 246-word body in 16 parts |
| `Memmove/Decode0–3`, `Code` | 151 | original `decode_table` |
| `Memmove/Overlap.lean` | 103 | `Progress` invariant and forward/backward byte and word lemmas (model-level) |
| `Memmove/WordLoop`, `ShortDispatch`, `BulkDispatch`, `Body` | 1,651 | the aligned paths |
| `Memmove/Context`, `Frame`, `Call` | 425 | frame, spill, and `linkedCall` |
| **One-time aligned certificate** | **2,649** | |
| `Routines/BoundedVec/Move.lean` | 157 | shared call adapter for both insertions |
| `Routines/BoundedVec/CopyGeometry.lean` | 79 | element geometry and the spill address |
| `Routines/BoundedVecU32Insert/Move.lean` | 259 | the u32 call site |

The statement of `Memmove.linkedCall`:

- **Premises:** `ShimLink` (the trampoline reaches the body), a
  `CallEntry` for the two-image memmove program with a 32-byte frame,
  `WordContext`s for both images under the *caller's* policy, `a0`/`a1`/`a2`,
  `AlignedCopy` (`src + count < 2^32`, `dst + count < 2^32`, all three
  divisible by four, source bytes present, PMA access, and policy
  permission for every word), the caller's policy permitting the 4-byte
  `s0` spill, and the spill apart from the source and destination.
- **Conclusion:** a `CallResult` over both images, with the 32-byte stack
  range and the caller's policy. Also `CopyResult` (`a0 = dst`, each
  destination byte equals the entry source byte, and every byte outside
  the destination and the spill is unchanged) and register presence.

Its strengths are that it is relocatable and cited unchanged by two
routines. Its gaps:

- it covers aligned copies only;
- the trampoline's `auipc` immediate is fixed at 0, so a body more than
  2 KiB away would not match;
- it uses the caller's policy rather than its own footprint, so each call
  site re-derives word permissions;
- it imports the experiment-local `CallerContext`/`OutcomeTrace`;
- the "copied" clause is pointwise, with no model of memory after the
  copy, so callers re-prove the shift (`insertedRepresentation`, the second
  trial's `Moves.lean`).

### The second independent trial (read-only)

`/mnt/d/riscfree-archive/experiments/boundedvec-reader-r2-62be015/archive/REPORT.md`:

- 4,492 authored lines. The memmove modules are `Memmove.lean` (528),
  `MemmoveSteps` (545), `MemmoveCall` (309) and `MemmoveBody` (415), plus
  rebasing in `Machine.lean` and `Moves.lean` (124): about 2,300 lines.
  `Memmove.lean` holds the 246-word table twice, once in a docstring left
  by `draft-table`.
- Build: `Memmove.lean` took about 605 s and its replay 311 s. A clean
  `just verify` of the routine proofs took 853 s, and
  `just kernel-check 2` 8 min 36 s. This was before `decode_table_fast`.
- Statement findings: the no-overflow premise needed `S + N + 8 ≤ 2^32`,
  and `storageApart` needed a `capacity = 0` case. Both were found while
  proving. The boundary finding below explains the first.

### Compiler-builtins inventory (pinned Rust 1.100.1, `riscv32im`)

Read from the sysroot's `libcompiler_builtins-7da778035362636d.rlib` with
`llvm-objdump -dr`.

| Symbol | Words | Calls | Note |
| --- | ---: | --- | --- |
| `memmove` / `memcpy` | 2 each | tail call to the body | trampoline; one `R_RISCV_CALL_PLT` |
| `compiler_builtins::mem::memmove` | 246 | none | no relocations; 32-byte frame; uses stack scratch on misaligned paths |
| `compiler_builtins::mem::memcpy` | 121 | none | no relocations |
| `memset` | 35 | none | |
| `memcmp`, `bcmp` | 12 each | none | byte loop; returns the byte difference |
| `strlen` | 10 | none | |
| `__muldi3` | 25 | none | |
| `__ashldi3`, `__lshrdi3`, `__ashrdi3` | 12 each | none | |
| `__udivdi3`, `__umoddi3`, `__divdi3`, `__moddi3` | 17–48 | `u64_div_rem` (285 words, leaf) | one certificate for the core, thin ones for the four wrappers |
| `__multi3` | 64 | none | |
| `__udivti3` | 40 | `u128_div_rem` (669 words, 7 relocations) | defer |

`memmove` words match in three builds: `fixture-memmove-words.txt`,
`r2-memmove-words.txt` and `memmove-pinned-sysroot-words.txt` under
`~/deldir/riscfree-compiler-helpers/`. The mangled crate hash differs
(`Cs1UerrGeIbBO` in the fixture versus `CsjMZua8bTh99` in 1.100.1), so a
helper must not be identified by its mangled symbol alone.

## Boundary finding: a destination that ends at 2^32

From the pinned body's disassembly, every copy loop is controlled by
unsigned comparisons against the destination's end pointer, and they all
fail when `dst + count = 2^32`:

- forward small (`0x128`): `add a4, a0, a2; bltu a0, a4` — `a4 = 0`;
- forward aligned word loop (`0x164`): `bgeu a4, a3` with `a3 = 0`;
- tail (`0x3b0`): `bgeu a3, a4`;
- backward (`0x324`): `bgeu a1, a7` with `a7 = 0`.

The routine then returns `dst` with the destination unchanged. With
`count = 0`, every path copies nothing correctly for any `dst`. The source's
end may reach 2^32: loads are addressed modulo 2^32, and no loop bound
depends on the source end. So the tightest premise is
`count = 0 ∨ dst + count < 2^32`, and `src + count ≤ 2^32` probably
suffices for the source. Under Rust's pointer rules a one-past-end pointer
must not wrap, so a sound Rust caller already satisfies the strict
destination bound. Routine statements still need it as a reviewed premise,
as BoundedVec's `backingEndFits` provides. **This analysis is by
inspection.** The first prototype step below checks it in the kernel, with
a concrete counterexample run at `dst + count = 2^32`.

## Measurements

Revision `98191b4` (worktree `riscfree-compiler-helpers`). The desktop
runs at low priority on CPU cores 16–23 (`nice -n 19 ionice -c3
taskset -c 16-23`). Each module is built alone in dependency order with
`lake build <Module>` and then replayed with
`lake env lean --run scripts/KernelCheck.lean <Module>`. The script stops
on the first failed build, before any replay.
[`measure-fixture-memmove.sh`](measure-fixture-memmove.sh) stages the
fixture's memmove modules and their three experiment-local imports into
`proof/` *untracked*, switches only their decoding tactic to
`decode_table_fast`, and removes them on exit. No fixture proof is
committed to this branch. Logs:
`~/deldir/riscfree-compiler-helpers/fixture-fast-98191b4/`.

Command:
`measure-fixture-memmove.sh fast ~/deldir/riscfree-compiler-helpers/fixture-fast-98191b4`.

**One-time aligned certificate on current infrastructure** (wall seconds;
each figure includes about 4.5–7 s of process start and import loading,
which an empty module also pays):

| Modules | Build | Kernel replay |
| --- | ---: | ---: |
| `Tables` (247 words) | 11.3 | 5.0 |
| `Decode0`–`Decode3` (`decode_table_fast`, 4 × ~62 words) | 9.4, 9.1, 9.8, 14.4 | 5.1, 5.0, 4.9, 5.0 |
| `Code` (`bodyDecodes`) | 9.0 | 4.8 |
| `Overlap`, `WordLoop`, `ShortDispatch`, `BulkDispatch`, `Body` | 9.4, 15.3, 12.0, 13.5, 9.2 | 4.9, 7.5, 5.6, 5.9, 5.2 |
| `Context`, `Frame`, `Call` | 9.6, 9.7, 10.9 | 5.1, 5.1, 5.1 |
| Experiment-local imports (`OutcomeCall`, `OutcomeTrace`, `CallerContext`) | 27.4, 10.5, 10.1 | 8.7, 4.8, 5.4 |
| **All 17 modules, sequential** | **200.7** | **93.0** |

The modules are independent enough to build in parallel. Peak memory is
about 7.6 GB per process.

**For comparison** (not rerun here):

| Source | Memmove decoding | Everything else memmove |
| --- | --- | --- |
| Fixture handoff, original `decode_table` (`~/deldir/riscfree-experiment-packages/bounded-vec.HCZwu3vs/bounded-vec-handoff/evidence/kernel.log`) | replay 84.8 + 83.5 + 84.8 + 69.7 = 322.8 s | replay 4.6–7.3 s per module |
| Second trial, original `decode_table`, one 246-entry table | build ≈ 605 s, replay ≈ 311 s | 4–10 s per module replay |
| This run, `decode_table_fast` | build 42.7 s, replay 20.0 s (four modules, including start-up) | as above |

**With versus without the certificate, per routine:**

| | Without (second trial) | With (fixture) |
| --- | ---: | ---: |
| Memmove lines inside the routine | ≈ 2,300 | 0 |
| Call-site and geometry lines | (included above) | 259 per routine + 236 shared by both insertions |
| Memmove build/replay inside the routine | ≈ 605 s / 311 s then; ≈ 63 s / 20 s with `decode_table_fast` plus the step modules | none (library) |
| Authoring | most of 1 h 50 min | a call-site proof |

The one-time cost is about 2,650 lines (aligned only), 3.3 min of
sequential build and 1.5 min of replay. A starter image would ship it
prebuilt, so readers pay neither. The caller-side figures are the
fixture's, which threads the caller's policy through the certificate. The
proposed own-footprint statement should be smaller, and is to be measured
in option B.

## Answers to the assignment's questions

### What a helper certificate states

A theorem about the helper's own code images at **arbitrary** load
addresses, for **every** input in its domain. It says nothing about any
particular routine:

- **Code:** the body at `bodyBase` and the trampoline at `shimBase`,
  whose immediates `(hi, lo)` reach `bodyBase`, both loaded (`CodeImage`)
  and disjoint. The trampoline table is a function of `(hi, lo)`, and its
  decoding is proved once for all immediates.
- **Entry:** `PC = nextPC = shimBase`, machine mode, `ra = resume` outside
  both images, `sp` 16-aligned with `[sp − 32, sp)` accessible and
  disjoint from the code and from the source and destination ranges.
  Arguments are in `a0`/`a1`/`a2`.
- **Domain:** no wrap (`count = 0 ∨ dst + count < 2^32`, and
  `src + count ≤ 2^32` if the proof confirms it). Every source byte is
  present and readable, and every destination byte writable, at each
  access width the code uses (`ByteRange.Accessible`). Overlap is allowed
  in either direction, including `dst = src` and `count = 0`. Version 1
  may add the alignment premise. Version 2 removes it.
- **Footprint:** the helper's **own** policy `Memmove.policy sp dst src
  count`: reads of the source and the frame, writes of the destination and
  the frame. The caller discharges `Memmove.policy … |>.refines
  callerPolicy` once with `composeCall`'s `allowed` argument. This replaces
  the fixture's threading of the caller's policy and `WordContext`.
- **Effect:** `CallResult [shim, body] (StackRange.below sp 32) policy
  resume steps entry final`, `a0 = dst`, and
  `final.mem = Mem.move entry.mem dst src count` on every byte outside the
  helper's own frame (layer 1). Memory outside the destination and the
  frame is unchanged, which follows from `CallResult.memory`.
- **Stack:** the literal 32 bytes. A caller with frame `F` proves its
  bound as `F + 32` at the call depth.

### How a routine cites it, and how the checker binds the bytes

- The routine's `Program.helpers` lists `⟨shimOffset, Memmove.shim hi lo⟩`
  and `⟨bodyOffset, Memmove.body⟩`. Its `ProgramDecodes` cites
  `Memmove.shimDecodes hi lo` and `Memmove.bodyDecodes`.
- At the call, the routine proves the `jal`/`auipc`+`jalr` step
  (`CallSite`), instantiates the certificate at
  `base + ofInt shimOffset` and `base + ofInt bodyOffset`, and applies
  `CallSite.compose`. Membership of the helper images in
  `program.images base` is `List.mem` on a literal list, and no rebasing
  lemma is needed. The second trial needed `rebase`/`rebaseTo` because it
  symbolically executed memmove inside its own `sync base` snapshot.
- Unchanged checker: the bytes of both images are compared at their
  symbols and offsets, and the trampoline's tail call must reach the body
  image's first instruction. A small addition (checker convenience, not
  trust): a shared helper registry entry `(name, table, symbol resolver)`.
  The resolver finds the body by its demangled path
  `compiler_builtins::mem::memmove`, since the crate hash in its mangled
  name varies by toolchain. Routines then list helpers by name rather than
  copying symbols and tables. If the toolchain's bytes ever change, the
  byte comparison fails closed and the certificate must be redone for the
  new table.
- **Address-independent, not rebased:** the body is relocation-free and
  the certificate quantifies over both bases, so one theorem serves every
  executable. Only the trampoline's immediates vary, and they are
  parameters.

### Trusted base and approval closure

- No new axioms, `native_decide`, unchecked tables or `sorry`. The
  certificate is an ordinary kernel-checked theorem. Its table is checked
  against linked bytes like every helper table today.
- Layer 3 is never in an approval closure. Layers 1–2 enter a closure only
  when a statement deliberately uses a model, and then the model is
  reviewed with that statement. Layer-1 definitions are therefore
  stability-sensitive: changing one changes those digests. Layer-2
  theorems are proof-only.
- The shared contract (`CallContract.lean`) does not change. The helper
  call statement is a new, separate definition used only by proofs.
- Review snapshots: keep layer 3 out of the snapshot scope (see
  placement).

### Measured with and without the certificate

See [Measurements](#measurements). In short, with `decode_table_fast` the
table cost is small either way. The certificate's saving is authored lines
and authoring time: about 2,300 routine lines and most of the second
trial's 1 h 50 min on `bounded_vec_insert`, against about 260–500 lines of
call-site adaptation in the fixture. A clean caller-side line measurement
needs the version-1 certificate with its own policy, which is the first
implementation step.

### Which other helpers follow the pattern

- Same shape (trampoline plus relocation-free body): `memcpy` (121-word
  body).
- Leaf, no trampoline: `memset` (35), `memcmp`/`bcmp` (12), `strlen` (10),
  `__muldi3` (25), and the 64-bit shifts (12 each).
- Two-level: `__udivdi3`/`__umoddi3`/`__divdi3`/`__moddi3` over the
  285-word `u64_div_rem` leaf. The wrappers cite the core's certificate
  through the same composition. This needs a mathematical model of 64-bit
  division (layer 1).
- Defer: `__udivti3` (669-word core with relocations) and `__multi3`
  until a routine needs them.

## Design proposal: three layers

### Layer 1: mathematical models (`proof/Riscfree/Memory/Model.lean`, proposed)

Pure functions on `ByteMemory`, independent of RISC-V and of any
implementation:

- `Mem.move m dst src n`: byte `dst + i` becomes `m[src + i]?` for
  `i < n`, and all other bytes are unchanged. Overlap is allowed (C
  `memmove`).
- `Mem.copy` is `Mem.move` under a disjointness premise. A `memcpy`
  statement requires disjoint ranges, as C does. The model is the same
  function, so lemmas carry over.
- `Mem.fill m dst n byte` (`memset`).
- `Mem.compare m a b n` (`memcmp`: sign of the first differing unsigned
  byte, matching the pinned code's byte difference only in sign) and
  `Mem.equal` (`bcmp`).
- Word views: `Mem.wordAt` and `Mem.wordsAt` (little-endian), consistent
  with the existing `WordAt`.

These are small and reviewable. A routine statement may use them, for
example "after insertion, memory is `Mem.move` of the old memory, then the
new element is written". In that case they are part of that statement's
approval closure and are reviewed once. The domain of each model is total.
Premises such as no wrap and presence belong to the certificates.

### Layer 2: reusable lemmas (`proof/Riscfree/Memory/*.lean`, proposed)

- Frame: `Mem.move` changes only the destination, and it commutes with
  stores outside both ranges.
- Overlap: `Mem.move` equals forward byte order when
  `dst ≤ src ∨ src + n ≤ dst`, and backward order otherwise. These are the
  `Progress` invariants of the fixture's `Overlap.lean`, generalized to
  partial progress at any byte or word boundary. Implementations of
  different shapes (byte loops, word loops, the misaligned shift-and-merge
  path) then reuse the same invariants.
- Byte-to-word correspondence: `Mem.wordAt (Mem.move m dst src n)
  (dst + 4k) = Mem.wordAt m (src + 4k)`, and the stride-`s` element views
  that BoundedVec, RawVec and SortedMap all re-prove (`inserted`,
  `insertedRepresentation`, the second trial's `Shifted`).
- Composition: `move` then `move`, `move` then a store, `fill` then a
  `move`, and the empty and identical-pointer cases.
- Separation: `ByteRange.disjoint` facts in the forms the models need.

Readers benefit from layers 1–2 even without a matching machine-code
certificate: a routine that inlines its own copy loop, or that calls a
helper with no certificate yet, proves its loop against `Mem.move` with
these lemmas.

### Layer 3: machine-code certificates (`proof/Helpers/<Toolchain>/Memmove/*.lean`, proposed)

- `Helpers.Memmove.body : Code` (the pinned 246 words),
  `shim (hi : BitVec 20) (lo : BitVec 12) : Code`, `bodyDecodes`, and
  `shimDecodes` for all immediates.
- `Helpers.Memmove.call`: the theorem described in
  [What a helper certificate states](#what-a-helper-certificate-states),
  with its effect stated as `Mem.move`.
- Kernel-checked coverage witnesses, as the conditional-theorem rule
  requires: concrete admissible states for forward, backward, short,
  aligned bulk, misaligned bulk (version 2), `count = 0` and `dst = src`.
- A kernel-checked counterexample at `dst + count = 2^32`, so the no-wrap
  premise is shown to be necessary, not merely convenient.
- Placement outside `proof/Riscfree/` (for example `proof/Helpers/`), so
  review snapshots and reviewer diffs do not include proof-only files.
  The alternative is to keep it under `proof/Riscfree/Helpers/` and narrow
  `review_sources` to the statement's import closure. That is a reader
  infrastructure change and needs its own review.
- The table is pinned to a toolchain. The directory name records it, and
  the linked-byte check is the guard.

### Options and costs

| Option | What | Estimated one-time cost | Effect on a routine |
| --- | --- | --- | --- |
| A. Promote the fixture's aligned certificate as is | Move `Memmove/*` and the needed `CallerContext` lemmas into the library, switch to `decode_table_fast`, and generalize the trampoline immediates | ~1 day; ~2,700 lines exist | Cite with the caller's policy and `WordContext` (~260 lines per call site in the fixture). Aligned only |
| B. Version 1: aligned, own footprint, layer-1 effect (**recommended first**) | A, plus `Memmove.policy`, a `Mem.move` effect, coverage witnesses, the boundary counterexample, and layers 1–2 for move and copy | ~2–3 days | Call site: one `CallSite` step, one refinement proof, one instantiation (estimate ~80–150 lines) |
| C. Version 2: unrestricted alignment | B, plus the misaligned shift-and-merge paths with stack scratch (`0x6c`–`0x2fc`) | +3–5 days | Any `copy_within`/`ptr::copy`, including byte buffers |
| D. More helpers | `memset`, `memcmp`/`bcmp`, `memcpy`, then `__muldi3` and the shifts, then `u64_div_rem` with its four wrappers | ~0.5–1 day each for the small leaves; more for division | Same pattern |

Each option adds a checker registry entry for named helpers
(demangled-path resolution). That costs about half a day and adds no
trust.

## Recommended next step

1. Owner and maintainer review of this proposal: the three layers,
   placement outside `proof/Riscfree/`, and whether routine statements may
   use layer-1 models.
2. Then, on this branch: layer 1 for `Mem.move`, the boundary
   counterexample (which settles the premise), and option B. Measure the
   call-site lines and build and replay times on a synthetic caller and
   on a re-proof of the fixture's u32 insertion move against the new
   certificate.
3. Keep every result out of reader-visible material until the third
   trial ends. Push only when the maintainer confirms that it has.

## Implementation progress (after maintainer review)

The maintainer's review of `9343118` approved the direction: three layers,
an aligned memmove certificate first (option B). The owner directed that
the models be independent of alignment, compiler version and machine
architecture, that approved statements may use them deliberately, and that
machine-code certificates stay outside every statement's closure. The
review's revisions supersede the proposal above where they differ:

- the model takes no word views;
- layers 2 and 3 live outside `proof/Riscfree/`;
- closure exclusion is enforced by a checker self-test;
- the helper registry and resolver are treated as new trusted checker
  code;
- the boundary premise is adopted only after the kernel checks it;
- the source premise is stated in its weakest proved form.

The review is at
`~/deldir/riscfree-compiler-helpers/maintainer-review-9343118.md`.

### Step 1: layer 1, the RV32 word adapter, and the import regression

- `proof/Riscfree/Memory/Model.lean` (layer 1, in review-snapshot scope
  on purpose): `Mem.move`, `Mem.copy` (= `move`; C's disjointness is a
  certificate premise), `Mem.fill`, `Mem.compare` and `Mem.equal`. They are
  defined on `Std.ExtHashMap Nat (BitVec 8)` (`Mem.Bytes`), which is the
  type `Riscfree.RV32.ByteMemory` unfolds to; `ByteMemory` itself is
  unchanged.
  - `move` reads every source byte from the entry memory, so the
    destination gets the original source bytes under overlap. An absent
    source byte erases the corresponding destination byte.
  - `compare` is `none` if an absent byte is reached before the first
    difference.
  - The stability header says that any change requires re-approval of
    the statements that use the module.
- `proof/Memory/Move.lean` (layer 2): the pointwise characterizations
  `moveByte` and `fillByte`, plus `moveInside`, `moveOutside`, `moveZero`,
  `moveSelf` (including absent bytes), and `eqMove` (byte-wise agreement
  implies equality with `move`, the form a certificate's conclusion
  needs).
- `proof/Memory/RV32Words.lean` (layer 2, RV32 adapter):
  `wordAtMoveInside` and `wordAtMoveOutside` relate `move` to the existing
  `WordAt`.
- `scripts/ModelImports.lean`, run by `just model-imports` and called from
  `prove`:
  - It allows only `Init`, `Std`, `Lean` and the model itself in the
    model's import closure, so RV32, Sail and anything else is rejected.
  - It includes a negative case on a synthetic module list.
  - It lives in `scripts/`, not `proof/`, because the proof-source check
    forbids elaboration-time code under `proof/`.
  - Verified once by hand: temporarily adding `import Riscfree.RV32.Store`
    to the model made the check fail, listing the Sail and Batteries
    modules. The model was then restored.
- Checks run: `check_proof_sources.py` OK, `lake build` OK, `just model-imports` OK, axiom audit OK (196 modules), and kernel replay of the three new modules (1.4 s, 1.4 s, 5.0 s). Logs: `~/deldir/riscfree-compiler-helpers/step1/`.
- Wiring: the root `lakefile.toml` globs gained `Riscfree.Memory.+` and
  `Memory.+`. `check_proof_sources.py`, `AxiomAudit` and `kernel-check`
  already scan every file under `proof/`, so they cover the new
  directories with no change. The starter lakefile already builds
  `Riscfree.+` (layer 1). Adding `Memory.+` and `Helpers.+` there, and to
  the export inclusion, is deferred to the separate starter commits of
  step 4. `scripts/reader_update.py` still delivers only `proof/Riscfree/`
  and `docs/`, so `proof/Memory/` and `proof/Helpers/` would not reach a
  running reader; this is recorded as a follow-up for review and left
  unchanged.

### Step 2: the pinned table and the boundary counterexample

- `proof/Helpers/Memmove/Code.lean` (layer 3): the 246-word body, drafted
  with `lean_table.py` from the synthetic caller
  `fixtures/memmove-caller.rs` linked against the pinned sysroot. It is
  word for word the sysroot body. Branch comments are relative
  (`<body+0x94>`), with no absolute addresses.
  - The header records the toolchain, the rlib, the mangled symbol, and
    the SHA-256 of the little-endian bytes,
    `0415d7c0…c09c48f`.
  - `scripts/check_helper_tables.py --self-test`, run by `prove`,
    recomputes the hash from the table and rejects a one-word change.
  - `bodyDecodes` is a single `decode_table_fast` proof of all 246 words.
    The module builds in 7.7 s and replays in 4.6 s.
- `proof/Helpers/Memmove/Boundary.lean`: a kernel-checked concrete Sail
  run from the body's entry with `dst = 0xfffffff8`, `src = 0x3000` and
  `count = 8`, so `dst + count = 2^32`, with distinct source bytes.
  - It returns to the caller after 13 instructions with `a0 = dst` and all
    eight destination bytes still 0 (`execution`).
  - `notMove`: any `CallResult` from that state ends with memory different
    from `Mem.move` of the entry memory.
  - So the destination premise `count = 0 ∨ dst + count < 2^32` is
    necessary, not a proof convenience. The run exercises the forward
    short loop's guard (`0x130`). The other loops' guards (`0x164`,
    `0x328`, `0x3b0`) compare against the same wrapped end pointer, and
    the version-1 proof (step 3) is where the premise's sufficiency gets
    checked.
  - The module builds in about 25 s and replays in 7.7 s.
- `concrete_run` (`proof/Riscfree/RV32/Concrete.lean`) gained `bgeu` and
  `bltu`, using the existing `Step.bgeu`/`Step.bltu`. This is a tactic
  change in shared infrastructure. It changes no definition, so no
  approval digest, but it does appear in review-snapshot diffs.
  `InstructionTests.ConcreteWrongRun` still builds and replays.
- Checks (`~/deldir/riscfree-compiler-helpers/check-step.sh`, logs in
  `step2/`):
  - proof sources OK, helper tables OK, full build OK, model imports OK;
  - axiom audit OK (198 modules);
  - kernel replay of `Helpers.Memmove.Code`, `Helpers.Memmove.Boundary`,
    `Riscfree.RV32.Concrete` and `InstructionTests.ConcreteWrongRun`.

### Step 3: the version-1 certificate, witnesses and input coverage

- Ported chain (`proof/Helpers/Memmove/`): `Registers`, `Shim`,
  `Overlap`, `WordLoop`, `ShortDispatch`, `BulkDispatch`, `Body`,
  `Context`, `Frame` and `Call`. They are ported from the archived fixture,
  and each carries a provenance comment; the archive itself is cited, not
  copied into this branch.
  - The namespace is `Riscfree.Helpers.Memmove`. Nothing here imports
    CallerContext, OutcomeTrace or OutcomeCall, so the chain is
    independent of the trap-aware contract.
  - The trampoline is generalized from the fixture's one placement to any
    `(hi, lo)`. `ShimLink` records that `shimBase + shimTarget hi lo` is
    the body's base.
  - `Registers.lean` adds the five `IntegerRegistersPresent` lemmas the
    chain needs, in the RV32 namespace but in this file, so
    `proof/Riscfree/` is unchanged.
  - Provenance. Every ported file was written by Chat A for starter 0.1.9.
    The modules themselves say only "ported from the maintainer's archived
    memmove fixture (starter 0.1.9)", because exported files must not
    point readers at a solved BoundedVec. This README is not exported, so
    the exact sources are recorded here:

    | Module | Archived source |
    |---|---|
    | `Body.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Body.lean` |
    | `BulkDispatch.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/BulkDispatch.lean` |
    | `Call.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Call.lean` |
    | `Context.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Context.lean` |
    | `Frame.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Frame.lean` |
    | `Overlap.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Overlap.lean` |
    | `Shim.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Tables.lean` |
    | `ShortDispatch.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/ShortDispatch.lean` |
    | `WordLoop.lean` | `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/WordLoop.lean` |
    | `Registers.lean` | the five `IntegerRegistersPresent` lemmas of the same fixture's experiment-local `CallerContext` |
- `Certificate.lean` (layer 3), theorem `call`:
  - **Trampoline.** `shimDecodes` decodes both trampoline words for every
    `(hi, lo)` through `DecodeClasses.decodeAUIPC`/`decodeJALR`. The
    uncompressed facts come from the two low bits.
  - **Named premises.** `Aligned` (version 1 only), `DestinationFits`
    (strict; `destinationFitsIff` proves it equal to the reviewed
    `count = 0 ∨ dst + count < 2^32`), and `SourceFits` (strict, the
    weakest form the proof establishes; whether `src + count = 2^32` is
    also safe is unsettled).
  - **Other premises.** Present source bytes, `RangePermission` (readable
    source, writable destination at each naturally aligned width), the
    32-byte frame apart from both ranges, and the destination apart from
    the code. The source may overlap the code.
  - **Footprint and effect.** The footprint is the helper's own `policy`,
    which `CallResult` enforces. The conclusion is `a0 = dst`, and every
    byte outside the frame equals `Mem.move` of the entry memory.
    `IntegerRegistersPresent` holds afterward, and the ABI register frame
    comes from `CallResult`.
  - **Word views.** `wordAfter`, `copiedWord` and `keptWord` give the
    effect as words through `RV32Words`.
  - **Boundary premise.** This proof shows that the boundary premise from
    step 2 is sufficient. Step 2 showed that it is necessary.
- `Witnesses.lean`:
  - `Hypotheses` bundles the premises of `call`, and `Hypotheses.run`
    applies `call` to them.
  - `coverage` covers every `dst`, `src`, `count` and source contents
    satisfying `Aligned`, `DestinationFits` and `SourceFits`, with each
    nonempty range at or above `0x10000`. For each such input, the model
    machine meets every premise and holds those bytes. The model puts the
    trampoline at `0x1000`, the body at `0x1008`, the return address at
    `0x2000` and the stack at `0x5000`. That covers aligned counts up to
    `2^32 - 2^16`.
  - **Proved domain:** `Aligned`, `DestinationFits` and `SourceFits`, any
    source contents, and `count = 0 ∨ 0x10000 ≤ dst` and
    `count = 0 ∨ 0x10000 ≤ src`.
  - **Limitation (version 1):** inputs with a nonempty range below
    `0x10000` are outside the proved domain. Many have admissible states
    with the code and stack elsewhere, but no theorem shows it.
  - Coverage of every input that satisfies the input premises was never
    achievable. The certificate needs a 32-byte frame apart from both
    ranges, and some aligned inputs leave none: for example
    `dst = src = 0` with `count = 2^32 - 16` leaves only 16 free bytes.
  - Six witnesses, each `…Satisfiable` and `…Runs`:
    - `dst` below an overlapping `src`, and `dst` above one (16 bytes);
    - a short copy (8 bytes) and an aligned bulk copy (64 bytes);
    - `count = 0` with null pointers;
    - `dst = src`.
- Sizes: the ported chain has 2,285 lines. `Certificate.lean` has 415
  lines and `Witnesses.lean` has 388.
- Times, each module run alone on cores 16–23:

  | Measurement | Ported chain plus certificate and witnesses (12 modules) | Fixture |
  |---|---|---|
  | Elaboration | 83.9 s total; `WordLoop` is the longest at 10.8 s | 200.7 s build |
  | Kernel replay | 64.4 s total | 93.0 s replay |

  - The two columns were not measured the same way, so compare them only
    roughly. Neither total includes the 246-word decode proof: it
    builds in 7.7 s and replays in 4.6 s.
  - Every module pays about 5 s to load its imports, which is most of the
    time for the small modules.
- Checks (`check-step.sh`, logs in `step3/`):
  - proof sources OK (210 files), helper tables OK, full build OK, model
    imports OK;
  - axiom audit OK: 210 modules, only Lean's three standard axioms and the
    69 Sail extern stubs;
  - kernel replay of all 12 new modules;
  - elaboration times in `step3/elaboration.log`.
- Plan for step 5 (synthetic caller): prove `move_words` (7 words: save
  `ra`, `call memmove`, restore, `ret`) against the linked bytes in
  `~/.cache/riscfree-compiler-helpers/caller/`. Its trampoline is at
  `0x8000001c` with `hi = 0`, `lo = 0x278`. The proof composes `call`
  through `CallSite.compose`, with a private, unregistered Behavior in a
  module outside `starter/` and every export glob. Measure the
  caller-specific lines and times, then re-prove the fixture's move on
  the certificate, without touching the archive, and compare it with the
  fixture's 200.7 s and 93.0 s.
  - Estimate: about 200 lines for the caller and a few seconds of build
    beyond import loading.

### Step 4: closure exclusion, the helper resolver, and starter wiring

Every change below is trusted checker code or its wiring. Each one can only
add rejections; none can make a check pass that failed before.

- `1edac90` (starter): `StatementDigest` rejects any import or declaration
  in a specification's closure from a module under `Helpers`, `Memory` or
  `HelperExperiments`. Prefixes match whole name components.
  - `exclusionSelfTest` runs first in `RoutineChecks.selfTests`. Its line
    does not end in ": rejected as expected", so the starter's count of
    expected rejections is unchanged.
  - Tested in a scratch copy: the original and modified digests of
    `popcount128` are identical, and a mutant without `Helpers` fails the
    self-test.
- `de56e02` (root): `just closure-exclusion`, run by `prove`. It loads the
  starter's `StatementDigest` with the certificate, the lemmas, the model
  and the approved spec imported.
  - It rejects a closure that uses `Riscfree.Helpers.Memmove.frame`, a
    closure that uses `Riscfree.Mem.moveByte`, and a spec that imports the
    certificate.
  - It accepts a closure that uses `Riscfree.Mem.move`.
- `c046932` (root): `proof/Helpers/Resolve.lean` and `just
  helper-resolver`, run by `prove`.
  - `resolve` finds the body by its demangled path with crate
    disambiguators removed, and requires exactly one match.
    `verifyElfSymbol` checks its size and bytes.
  - It requires one 8-byte `memmove` whose words are exactly
    `shimUpperWord hi` and `shimJumpWord lo`, and whose target is the body.
  - `checkRegistry` fails closed on duplicate paths or shims, an empty body,
    or a certificate that is not a theorem.
  - The test links the synthetic caller with the pinned toolchain and
    resolves `hi = 0`, `lo = 0x278`. It rejects six corrupted copies for
    the expected reason: a missing body, a duplicate path, a wrong size,
    one changed body word, a moved trampoline target, and a shim that is
    not `auipc t1`.
  - It uses a new `corrupt_elf.py set-size`.
  - No acceptance path uses it yet. Wiring it into `RoutineChecks` (see
    step 6) could make something pass that fails today, so that needs
    owner review.
- `46abccb` (starter, local only and not exported): the starter
  lakefile builds `Memory.+` and `Helpers.+`, and the export allowlist
  includes both.
  - Tested with `scripts/export_starter.py --allow-dirty` into a scratch
    directory. The content checks passed, and the helper modules built in
    the exported layout.
  - The export allowlist does not include `proof/HelperExperiments/`.
- Checks (logs in `step4/`):
  - proof sources OK (211 files), helper tables OK, full build OK, model
    imports OK;
  - axiom audit OK (211 modules, the same 72 axioms);
  - `Helpers.Resolve` replays in 4.5 s;
  - closure exclusion: 3 expected rejections; resolver: 6.

### Step 5, Part 1: synthetic caller `move_words` (`CallResult` only)

Per Chat 1's narrowing instruction, Step 5 Part 1 proves `CallResult` for
the 7-instruction synthetic caller `move_words` over its three linked
images (`caller`, `Memmove.shimAt 0 0x278` at `+0x1c`, `Memmove.body` at
`+0x294`), with a literal stack of 48 bytes (16 caller + 32 `memmove`),
`a0 = dst`, and `Mem.move` outside the 48-byte stack, using only non-trap
`proof/Riscfree` building blocks. No shared infrastructure was added to
`proof/Riscfree/`, and Part 2 (`VerifiedCall` / `CoversDomain`) is deferred
pending Chat 1's decision alongside Chat 3's C2–C4 results.

- **Files added/changed (root-only, outside `starter/` and every export):**
  - `lakefile.toml`: added `"HelperExperiments.+"` to root library `globs`.
  - `proof/HelperExperiments/CallerGlue.lean` (303 lines): generic
    caller-side lemmas, all marked as promotion candidates for
    `proof/Riscfree/RV32/`.
  - `proof/HelperExperiments/MoveWords/Code.lean` (44 lines): the 7-word
    `move_words` table (matching `~/.cache/riscfree-compiler-helpers/caller/caller-table.lean`),
    `callerDecodes` via `decode_table_fast`, and 3-image `program`.
  - `proof/HelperExperiments/MoveWords/Call.lean` (733 lines): `move_words`
    `CallResult` proof composing `Helpers.Memmove.call` via
    `CallSite.compose`.
- **Three-way line-count breakdown (1,080 lines total):**
  1. **Routine-specific lines a reader would write:** **517 lines**
     (`Code.lean` 44 + `Call.lean` header 24, setup/context 119, prologue +
     `jalr` 158, epilogue + `CallSite.compose` + `CallResult` assembly 172;
     ~75 of the 172 epilogue lines are post-call `sync`/`withRa` and
     `RegisterFrame` boilerplate that would also disappear with the
     shared-infrastructure fixes below).
  2. **Generic caller-side glue belonging in shared infrastructure:**
     **358 lines** (`CallerGlue.lean` 303 + `callerToRet` in `Call.lean` 55).
     Promotion candidates for `proof/Riscfree/RV32/`:
     - `WordCalls.lean`: decouple `WordContext` from `MachineMode.ra`
       (only `WordContext.ret` reads `x1`), or allow `1 ∈ tracked S` in
       `WordContext.ret`, plus `wordContextAfterCall` — this eliminates
       `withRa`, `RetView`, `callerToRet`, and post-call `e0Eq` re-sync.
     - `Fetch.lean` / `ABI.lean`: `machineStateOfRegisterFrame`,
       `codeImageAfterCall`, `childAtBelow`, `subprogramCallEntry`.
     - `LinkedTrace.lean` / `Store.lean`: `weakenImage`,
       `wordAtAfterMemoryFrame`.
     - `Snapshot.lean`: `syncNextPC`, `syncRegistersPresent`,
       `machineEqOfRegs`.
  3. **Lines spent adapting to `Helpers.Memmove.call`'s shape:** **205 lines**
     in `Call.lean` (image/disjointness/policy helpers 90 + `entered`
     `CallEntry`/premise transport 93 + merging `Memmove.call`'s `Mem.move`
     postcondition with the caller's spill 22).
- **Certificate-interface recommendation:**
  Adding a `CallSite`-shaped corollary in `Helpers.Memmove.Certificate` (or
  a small `Helpers.Memmove.Compose` companion) that accepts the caller's
  `CallEntry`, a `CallSite`/prologue memory-frame hypothesis, and the
  caller's range permissions on entry — and returns the weakened
  `CallResult` with `Mem.move` already stated against the caller's entry
  memory outside the combined stack — would cut the 205-line per-call-site
  adaptation cost to roughly 15–25 lines.
- **Elaboration and independent kernel replay times** (each module cleaned
  and built/replayed alone on cores 16–23, `nice -n 19 ionice -c3`; logs in
  `~/deldir/riscfree-compiler-helpers/step5-part1/`):

  | Module | Lines | Elaboration | Peak RSS (elab) | Kernel replay | Peak RSS (replay) |
  |---|---:|---:|---:|---:|---:|
  | `HelperExperiments.CallerGlue` | 303 | 8.03 s | 7.03 GB | 4.68 s | 6.85 GB |
  | `HelperExperiments.MoveWords.Code` | 44 | 7.51 s | 6.94 GB | 4.30 s | 6.86 GB |
  | `HelperExperiments.MoveWords.Call` | 733 | 12.52 s | 7.16 GB | 5.77 s | 6.86 GB |
  | **Total (all 3)** | **1,080** | **28.06 s** | — | **14.75 s** | — |
  | **Caller only (`Code` + `Call`)** | **777** | **20.03 s** | — | **10.07 s** | — |

  (Each module pays ~5 s to load imports; `MoveWords.Call` adds ~7.5 s of
  elaboration and ~1.5 s of replay beyond import loading, vs. 200.7 s build
  and 93.0 s replay for the archived fixture's `memmove`.)
- **Checks (`check-step.sh`, `just closure-exclusion`, `just helper-resolver`, logs in `step5-part1/`):**
  - proof sources OK (214 Lean files, no forbidden shortcuts);
  - helper tables OK (1 table matches SHA-256);
  - full `lake build` OK (8,282 jobs);
  - `ModelImports.lean` OK (`-DwarningAsError=true`);
  - axiom audit OK (12,346 declarations in 214 modules, the same 72 axioms);
  - independent kernel replay OK for all 3 new modules;
  - `just closure-exclusion` OK (3 expected rejections; approved spec digest unchanged);
  - `just helper-resolver` OK (6 expected rejections).

### Step 5, Part 1b: `Helpers.Memmove.Compose` corollary measurement

Authorized by AG 1 (`maintainer-review-29fb6a3.md`) while `proof/Riscfree/`
promotions remain held for coordination with AG 3's C2–C4 results. Commit
`29fb6a3` is preserved in history as the measured baseline.

- **Changes (strictly inside `proof/Helpers/Memmove/` and
  `proof/HelperExperiments/MoveWords/`):**
  - Added `proof/Helpers/Memmove/Compose.lean` (291 lines): defines
    `Memmove.InProgram` and `Memmove.callAtSite`, wrapping `Memmove.call`
    and `CallSite.compose` to discharge subprogram `CallEntry`, image
    subset/disjointness (using `shimAt.length = 2 ≠ body.length = 246`),
    continuation-outside-callee, PMA transport, and post-call `Mem.move` /
    caller-spill reconciliation once.
  - Refactored `proof/HelperExperiments/MoveWords/Call.lean` to cite
    `Memmove.callAtSite` (`733 → 589` lines, `-144` lines / `-19.6%`).
  - Left `proof/Riscfree/`, `starter/`, `CallerGlue.lean` (303 lines;
    `subprogramCallEntry` [48 lines] is now unused by `MoveWords.Call`),
    and `MoveWords/Code.lean` (44 lines) untouched to isolate the effect of
    the `Helpers.Memmove` corollary alone.
- **Before vs. after line counts (`29fb6a3` baseline vs. `Compose`):**

  | Category | Baseline (`29fb6a3`) | With `Compose` | Delta |
  |---|---:|---:|---:|
  | Routine-specific (`Code.lean` + `Call.lean`) | 517 | 506 | -11 |
  | Generic caller glue (`CallerGlue.lean` + `callerToRet`) | 358 | 358 *(48 unused)* | 0 |
  | Certificate adaptation (`Call.lean`) | 205 | 72 | **-133 (-64.9%)** |
  | **Caller total (`Code.lean` + `Call.lean`)** | **777** | **633** | **-144 (-18.5%)** |
  | One-time Layer 3 corollary (`Helpers.Memmove.Compose`) | 0 | 291 | +291 |

  - Of the 72 lines remaining in the adaptation sections of `Call.lean`,
    29 lines are `memmovePlacement` (14) + `calleePolicyRefines` (15), 23
    lines are generic `CallSite` construction (`enteredPC/NextPC/Ra/Sp`,
    `site`), and 20 lines are the `callAtSite` invocation itself (`enteredCsrs`,
    `enteredMemOutside`, `x10`/`x11`/`x12` unchanged). The earlier ~15–25
    line projection underestimated the `InProgram` + `CallSite` +
    `calleePolicyRefines` setup (~52 lines), though pure `callAtSite`
    invocation itself is 20 lines.
- **Elaboration and independent kernel replay times** (clean per-module on
  cores 16–23, `nice -n 19 ionice -c3`; logs in
  `~/deldir/riscfree-compiler-helpers/step5-corollary/`):

  | Module | Lines | Elaboration (before → after) | Kernel replay (before → after) |
  |---|---:|---:|---:|
  | `Helpers.Memmove.Compose` (one-time) | 291 | — → 11.03 s | — → 5.44 s |
  | `HelperExperiments.CallerGlue` | 303 | 8.03 s → 8.33 s | 4.68 s → 5.00 s |
  | `HelperExperiments.MoveWords.Code` | 44 | 7.51 s → 8.34 s | 4.30 s → 4.40 s |
  | `HelperExperiments.MoveWords.Call` | 733 → 589 | 12.52 s → 14.00 s | 5.77 s → 5.95 s |

  - Per-caller build and replay times stayed essentially flat (~22.3 s
    elab / ~10.35 s replay for `Code` + `Call`, vs. 20.03 s / 10.07 s at
    `29fb6a3`; dominated by ~5 s/module import loading).
- **Checks (`check-step.sh`, `just closure-exclusion`, `just helper-resolver`, logs in `step5-corollary/`):**
  - proof sources OK (215 Lean files, no forbidden shortcuts);
  - helper tables OK (1 table matches SHA-256);
  - full `lake build` OK (8,283 jobs, zero warnings);
  - `ModelImports.lean` OK (`-DwarningAsError=true`);
  - axiom audit OK (12,375 declarations in 215 modules, the same 72 axioms);
  - independent kernel replay OK for all 4 modules;
  - `just closure-exclusion` OK (3 expected rejections; approved spec digest unchanged);
  - `just helper-resolver` OK (6 expected rejections).

### Stage 1: shared `RV32/` Layer B promotion and caller re-measurement

Owner-approved Stage 1 (`maintainer-notes.md`, 2026-12-06 21:38 PST).
Preserves `29fb6a3` and `c39ce70` in Git history as measured baselines;
all additions to `proof/Riscfree/RV32/` are strictly additive (zero
existing definitions or theorems altered, zero downstream client changes).

- **One-time library additions (`proof/Riscfree/RV32/`, +301 lines across 5 files):**
  - `Snapshot.lean` (+96): `syncNextPC`, `machineEqOfRegs`, `withRa`
    (`withRaMem`, `withRaGetOther`, `withRaGetX1`), and `syncWithRa`
    (when `1 ∈ tracked S`, `sync base (withRa frame ra) state = sync base frame state`).
  - `Fetch.lean` (+13): `MachineMode.ofWithRa`.
  - `LinkedTrace.lean` (+48): `LinkedTrace.weakenImage`,
    `WordAt.afterMemoryFrame`, `syncRegistersPresent`.
  - `ABI.lean` (+69): `MachineState.ofRegisterFrame`,
    `CodeImage.afterCall`, `StackRange.childAtBelow`.
  - `WordCalls.lean` (+75): `WordContext.retTracked` (allows `ret` when
    `1 ∈ tracked S`, eliminating dual `CallerView`/`RetView` snapshots) and
    `WordContext.afterCall`.
  - `CallerGlue.subprogramCallEntry` was not promoted (already absorbed
    into `Helpers.Memmove.Compose`).
- **Recurring caller refactored (`proof/HelperExperiments/`):**
  - Deleted `proof/HelperExperiments/CallerGlue.lean` (-303 lines).
  - Refactored `proof/HelperExperiments/MoveWords/Call.lean` (`589 → 488`
    lines, `-101` lines): uses a single `CallerView` through
    `WordContext.retTracked`, eliminates `RetView`/`retSpWithin`/`callerToRet`
    and `withRaGetOther` boilerplate via `syncWithRa`.
- **Recurring reader burden vs. one-time library cost (all measured):**

  | Metric | Baseline (`29fb6a3`) | + `Compose` (`c39ce70`) | + Layer B (Stage 1) | Delta vs. `29fb6a3` |
  |---|---:|---:|---:|---:|
  | Routine-specific (`Code.lean` + `Call.lean`) | 517 | 506 | **460** | -57 |
  | Generic caller glue in experiment | 358 | 358 *(48 unused)* | **0** | **-358 (-100%)** |
  | Certificate adaptation (`Call.lean`) | 205 | 72 | **72** | **-133 (-64.9%)** |
  | **Total recurring (`HelperExperiments/`)** | **1,080** | **936** | **532** | **-548 (-50.7%)** |
  | Recurring elab (`Code` + `Call`, clean) | 20.03 s | 22.34 s | **18.94 s** | -1.09 s |
  | Recurring replay (`Code` + `Call`, kernel) | 10.07 s | 10.35 s | **9.22 s** | -0.85 s |
  | One-time library (`RV32/` Layer B + `Compose`) | 0 | 291 | **592** (301 + 291) | +592 |

  - The earlier ~200–250 line hypothesis was optimistic: the measured
    recurring total is **532 lines** (`44` `Code.lean` + `488` `Call.lean`,
    down 50.7% from 1,080, with 0 lines of `memmove` body/loop/table
    proof). The remaining 460 routine-specific lines are standard RV32
    `WordContext` setup (`104`), 4 prologue/call instructions (`158`), and
    3 epilogue instructions + `CallResult` assembly (`136`).
- **Checks (`check-step.sh`, `just closure-exclusion`, `just helper-resolver`, logs in `stage1-layer-b/`):**
  - proof sources OK (214 Lean files, no forbidden shortcuts);
  - helper tables OK (1 table matches SHA-256);
  - full `lake build` OK (8,282 jobs, zero warnings — all existing clients
    including `Popcount128`, `InstructionTests`, `RawVec`, `RangeInsert`
    rebuilt cleanly with no changes);
  - `ModelImports.lean` OK (`-DwarningAsError=true`);
  - axiom audit OK (12,354 declarations in 214 modules, the same 72 axioms);
  - independent kernel replay OK for all 5 modified `RV32/` modules
    (`Snapshot` 4.40 s, `Fetch` 4.64 s, `LinkedTrace` 4.32 s, `ABI` 4.62 s,
    `WordCalls` 4.28 s), `Helpers.Memmove.Compose` (4.77 s),
    `MoveWords.Code` (4.23 s), and `MoveWords.Call` (4.99 s);
  - `just closure-exclusion` OK (3 expected rejections; approved
    `popcount128` digest `5e4ba16a…09c6` unchanged);
  - `just helper-resolver` OK (6 expected rejections).

### Stage 2 (Step 5, Part 2): end-to-end `VerifiedCall` and `CoversDomain`

Authorized by AG 1 (`maintainer-notes.md`, 2026-12-06 22:00 PST). Preserves
`29fb6a3`, `c39ce70`, and `c51fcdf` in Git history as measured baselines.

- **AG 3 C2–C4 import (`4cd7094`, purely additive `+480/-0`):**
  - Imported `proof/Riscfree/RV32/Concrete.lean`, `ConcreteWitness.lean`,
    and `proof/InstructionTests/ConcreteWitnessLayout.lean` from
    `full-domain-coverage` (`e5b44fb`), preserving `compiler-helpers`'s
    earlier 4-line `bgeu`/`bltu` `concrete_run` addition (`9546ef0`) needed
    by `Helpers.Memmove.Boundary`.
  - Kept `experiments/riscfree-full-domain-coverage/` out of this branch.
- **End-to-end `VerifiedCall` + `CoversDomain` (`proof/HelperExperiments/MoveWords/Verified.lean`, 360 lines):**
  - Defines private, unregistered `linkedImage` matching
    `~/.cache/riscfree-compiler-helpers/caller/caller.elf` (`entry := 0x80000000`,
    `reserved := [⟨0x80000000, 0x66c⟩]`, 3 linked images) and `behavior`
    (Layer 1 `Riscfree.Mem.move`, `stackBudget := 48`, single owned
    read-write buffer supporting arbitrary forward/backward overlap,
    `dst = src`, and `count = 0`, up to `maxBufLen := 0x10000000`).
  - `correct : CorrectCall behavior linkedImage 48` (147 lines): bridges
    `MachineEntry` to `MoveWords.call` and weakens `MoveWords.policy` to
    `callPolicy`.
  - `coverage : CoversDomain behavior linkedImage 48` (110 lines): uses
    AG 3's C2–C4 (`image_segments_valid`, `image_layout`,
    `Initial.validOfSegments` + `Segment.bytesValid`,
    `Initial.Layout.ofParts`, `Initial.readRegister` +
    `Initial.valueListed`, `Initial.blockByte`).
  - `verified : VerifiedCall behavior linkedImage 48` + concrete
    `overlapBackwardWitness` (28 lines).
  - **Zero architectural, semantic, or specification issues** arose when
    combining AG 2's Layer B + `Helpers.Memmove.Compose` with AG 3's C2–C4.
- **Recurring reader burden vs. one-time library cost (all measured, cores 16–23):**

  | Module / Layer | Lines | Clean Elab | Kernel Replay |
  |---|---:|---:|---:|
  | `MoveWords.Code` (recurring) | 44 | 8.04 s | 4.43 s |
  | `MoveWords.Call` (recurring) | 488 | 11.95 s | 5.16 s |
  | `MoveWords.Verified` (recurring: `Behavior` + `CorrectCall` + `CoversDomain` + `VerifiedCall`) | 360 | 9.83 s | 5.77 s |
  | **Total recurring end-to-end (`MoveWords`)** | **892** | **29.82 s** | **15.36 s** |
  | One-time Layer A (AG 3 C2–C4 in `RV32/` + test, `4cd7094`) | +480 | *(full build)* | `Concrete` 4.98 s, `ConcreteWitness` 4.73 s, `Layout` 9.06 s |
  | One-time Layer B (AG 2 caller lemmas in `RV32/`, `c51fcdf`) | +301 | *(Stage 1)* | 4.28–4.64 s/mod |
  | One-time Layer 3 (`Helpers.Memmove.Compose`, `c39ce70`) | 291 | 11.03 s | 4.77 s |

  *(0 lines of `memmove` body/loop/table proof in the routine, vs. ~2,300
  lines in CChat's second trial; each recurring module pays ~5 s import
  load.)*
- **Checks (`check-step.sh`, `just closure-exclusion`, `just helper-resolver`, logs in `stage2-step5-part2/`):**
  - proof sources OK (215 Lean files, no forbidden shortcuts);
  - helper tables OK (1 table matches SHA-256);
  - full `lake build` OK (8,283 jobs, zero warnings);
  - `ModelImports.lean` OK (`-DwarningAsError=true`);
  - axiom audit OK (12,598 declarations in 215 modules, the same 72 axioms);
  - independent kernel replay OK for all 7 replayed modules (`Concrete`,
    `ConcreteWitness`, `ConcreteWitnessLayout`, `Helpers.Memmove.Boundary`,
    `MoveWords.Code`, `MoveWords.Call`, `MoveWords.Verified`);
  - `just closure-exclusion` OK (3 expected rejections; approved
    `popcount128` digest `5e4ba16a…09c6` unchanged);
  - `just helper-resolver` OK (6 expected rejections).

### Step 6, Option 6A: starter integration for `v0.1.11`

Authorized by AG 1 (`maintainer-notes.md`, 2026-12-07 07:30 PST) after
CChat's third trial completed and `080cb6a` (`v0.1.10`) merged into `main`
(`6d25f25`). Narrow Article 1 scope only (no additional helpers, no
`RoutineChecks.lean` changes).

- **Rebase onto `origin/main` (`cb360cb`, containing `v0.1.10` / `080cb6a`):**
  - Rebased all 18 commits cleanly with zero conflicts (`c078e24` corresponds
    to pre-rebase `9b4bf61`).
- **Option 6A changes (`RoutineChecks.lean` untouched):**
  - `starter/infrastructure/scripts/HelperBindings.lean`: untrusted drafting
    convenience wrapping `Helpers.Resolve.resolve` to print a helper's
    verified `hi`, `lo`, signed offsets, `Code.lean` helper list, and
    `Routines.lean` helper symbol list for any linked ELF and optional
    caller symbol. Adds zero trust (`just prove` still checks every linked
    byte via `RoutineChecks.lean`'s `verifyFixedRoutine`).
  - `starter/justfile`: added `just helper-bindings [caller] [elf]`.
  - `starter/docs/compiler-helpers.md` (linked from `starter/README.md` and
    `starter/docs/proof-guide.md`): concise, example-driven guide covering
    the three layers, `just helper-bindings`, `Helpers.Memmove.callAtSite`,
    and Layer B (`WordContext.retTracked`, `WordContext.afterCall`,
    `syncWithRa`, `WordAt.afterMemoryFrame`, `LinkedTrace.weakenImage`),
    using synthetic examples only (zero solution/BoundedVec references).
- **Verification (`~/deldir/riscfree-compiler-helpers/step6a-integration/`, cores 16–23):**
  - Root `check-step.sh`: proof sources OK (215 files), helper tables OK,
    full `lake build` OK (8,283 jobs), `ModelImports.lean` OK, `AxiomAudit`
    OK (12,598 declarations, 72 axioms), independent kernel replay OK
    (`Helpers.Resolve` 5.61 s, `Helpers.Memmove.Compose` 5.49 s,
    `Riscfree.RV32.WordCalls` 4.94 s, `MoveWords.Verified` 6.28 s).
  - Root `just closure-exclusion` OK (3 expected rejections; approved
    `popcount128` digest `5e4ba16a…09c6` unchanged) and `just helper-resolver`
    OK (6 expected rejections).
  - Scratch starter export (`~/.cache/riscfree-compiler-helpers/step6a-starter-export/`):
    wrote 151 files cleanly (deny-list passed; `proof/Memory/`,
    `proof/Helpers/`, `docs/compiler-helpers.md`, and
    `infrastructure/scripts/HelperBindings.lean` present;
    `proof/HelperExperiments/` excluded).
  - Exported starter `just verify verbose`: **PASS** (`1365.95 s` cold
    clean build of 75 starter Lean files on 8 cores at `nice -n 19`;
    statement approval 6.88 s, linked-byte verification 0.78 s, 18 checker
    self-test rejections, 3,527 declarations in 75 modules using 72 axioms,
    QEMU `popcount128 PASS`).
  - Exported starter `just helper-bindings move_words caller.elf`: **PASS**
    (verified 984-byte body + 8-byte shim, printed exact `0x1c`/`0x294`
    offsets, `hi := 0x0, lo := 0x278`, and mangled body symbol).
