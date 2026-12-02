<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Starter verification framework

Proposed for review. Fixed-address verification is the default. The guarantee
covers one linked executable under a stated loader and machine profile, for
every admissible call. The earlier constant-data prototype in
the separate `starter-export-constant-data` worktree explores PIC.
Its separation of constant bytes from caller memory remains useful. Its
relocation requirement is superseded by the fixed-address decision.

## Three layers

| Layer | Authority | Contents |
| --- | --- | --- |
| Function contract | Human review | The abstract argument and state domain, result and state transition, statuses and failure effects, memory roles, aliasing, and the maximum caller-provided stack and scratch resources. |
| Machine contract | Shared, reviewed infrastructure | ABI argument decoding and return, exact Sail steps, access permissions and ownership, entry and nested stack discipline, termination at the first call boundary, and register and memory preservation. The platform profile states the loader and hardware assumptions. |
| Executable image | Independently checked against one ELF | Target format and flags, absolute entry and helper addresses, exact instruction and constant bytes, symbol extents, load mappings, and resolved supported control transfers. A proof certificate is tied to precisely this image. |

The proof establishes that every admissible machine call to the checked entry
satisfies the shared obligations and implements the approved transition.
The contract interprets the arguments and pre-state independently of the
implementation. The machine contract turns the approved argument memory roles
into access permissions. The image contributes executable text and a
read-only constant footprint. The proof establishes each actual access,
including those within helpers, the stack requirement within the budget,
termination, the result and post-state on each outcome, and preservation.
A disassembly establishes no behavioral or resource bound.

## Fixed addresses

Keep the existing Sail instructions, `LinkedTrace`, `CallResult`,
`AccessPolicy`, and call-composition lemmas. They already operate on
concretely placed images. Specialize the exported correctness theorem to
the ELF's entry, helper and constant addresses. Remove the symbolic code
base from its caller quantifiers. Keep input values, call frame,
pointer addresses, return address and stack placement universally quantified
subject to the approved interface and shared platform conditions. A
physical machine or loader can supply a fixed stack to a particular call;
the routine's proof still covers all admissible stacks. In particular the
witness addresses and the QEMU harness addresses never become routine
preconditions. Existing proofs polymorphic in the code base can specialize
to the checked images without losing their internal reuse.

A manifest should record checked absolute addresses, exact bytes and
extents, and enough load mapping information to confirm that the verification
file bytes are the bytes the deployment loader uses. Use the same
file-to-memory check for code and constants. Cross-check symbols and
sections with the relevant `PT_LOAD` entries, file bounds, permissions,
and virtual or physical address conventions for the chosen loader. Reject
ambiguous mappings and unsupported runtime relocation. Bind checks and
testing to the same built executable. The ELF describes intended loading.
Actual machine permissions and the initial contents follow from the loader
and platform assumptions, and the proof checks their use.

Reserve one dedicated constant section in the first implementation. Select
the compiler's eligible constant pools from the verified object with
controlled linker rules. Check the whole section and its absolute range.
Keep ordinary read-only data, GOT, and writable globals outside the default
constant grant. Immutable data, code and other executable-owned allocations
cannot serve as stack. Read-only input may alias a pool if the interface
allows it and its bytes agree. Writable caller regions cannot overlap
the pool. The per-instruction policy preserves the pool for the modeled
call even on QEMU RAM. MMIO, DMA, concurrency, interrupts, dynamic loading
and arbitrary indirect control flow need separately reviewed models.

Static Rust code generation then works for the motivating constant load.
Absolute addressing by itself carries no permission. Even at the certified
base, the routine must prove that an absolute effective address is within
a legitimate memory grant. An ELF address change triggers new checking and
may require adapting the proof. A relocation theorem can remain a separate
claim for existing proofs that naturally quantify over code placement.

## Check the design against future examples

| Example | What the reviewer decides | What the proof establishes |
| --- | --- | --- |
| Preallocated vector | Header invariant, initialized prefix, usable capacity, valid indices, zero capacity, and required success or failure semantics. | Reads are initialized, stores fit permitted slots and metadata, failure has the specified frame, and operations can be repeated or composed. Space exhaustion follows the reviewed capacity condition. |
| Mutable buffer | The footprint and what must be initialized or preserved, including zero lengths, error outcomes and whether partial writes are allowed. | Bounds and permissions for each access, initialization where promised, and preservation beyond the authorized range. |
| Lookup table | A read-only table role and whether its mathematical meaning belongs to the interface or is an implementation detail. | Linked bytes and exact address come from the image. The proof connects those bytes and every lookup to the approved result, with the same result on all allowed inputs. |
| Compiler helper | The outer interface. A reusable helper contract is needed only for modular proof reuse. | Actual helper instructions, resolved entry, call-site ABI facts, memory delegation and combined stack depth. A helper name supplies no semantics. |
| Multiple arguments | Scalar and pointer types, buffer extents, argument relationships, ownership and the aliasing rules. | The shared ABI decodes registers and supported stack slots, and the proof covers every admissible combination, including joint boundary cases. Start with the register argument forms already modeled. |
| Overlapping regions | Which overlaps are allowed and which pre-state semantics apply, such as snapshot semantics for a move. | Range and alias relations use physical byte addresses. The proof accounts for writes through aliases and proves access and preservation for the full overlap domain. |
| Recursive calls | An admissible input domain and stack budget consistent with the maximum required recursion depth. | A well-founded termination argument and a depth or stack bound for every admissible input. Current nested-call stop conditions use a PC and do not distinguish repeated recursive return PCs. Start with whole-call traces when sufficient and defer a reusable recursive frame delimiter until needed. |

An ELF can identify linked machine resources for all these examples. It
cannot decide caller allocation ownership, source-level aliasing intent,
which capacity errors are allowed, which state is reusable after failure,
or what makes an input legitimate.

## Minimal changes after review

1. Add a checked concrete image and loader binding to the starter verifier.
   Check and consume the same named image in the statement bridge, decode
   proofs and ELF checks. Move constant loading and separation into shared
   call-entry infrastructure. Keep placement-relative lemmas where already
   useful internally.
2. Put one shared verification envelope around the reviewed function
   contract. Derive the memory policy from stack ownership, argument memory
   roles, and checked constants. Keep the existing Sail trace and boundary
   composition. Use explicit per-argument alias relations where needed.
3. Require an exact, kernel-checked coverage theorem for that contract,
   image and proven bound. For every approved abstract input, require a
   concrete call whose arguments decode to that input and satisfy the same
   entry predicate the correctness theorem uses. Require coverage of the
   approved boundary and alias classes and of the semantic success or
   failure outcomes meant to be reachable. A constructive witness and
   universal correctness serve different purposes.

The first follow-up should validate this shape on the original popcount,
a real compiler-generated constant load, and the existing negative
regressions. The RawVec proofs already supply a useful comparison for
memory roles, metadata preservation and witnesses on different outcomes.
A new specification language, generic Rust frontend and recursive call
proof API can wait until an actual use requires them.

## Vacuity and abuse cases to close

- **A witness that merely mentions the theorem.** The prototype checker
  tests dependency reachability and a reference to the program in the
  witness type. A theorem such as `False → Spec program` can satisfy those
  syntactic checks. The present popcount statement separately demands
  coverage, so this does not defeat that obligation. Require a concrete
  type for coverage and bind it to the exact correctness theorem and bound.
- **Premises that drop valid calls.** Review the abstract domain, validity
  and machine interpretation together. Coverage at one layout is valuable
  for all inputs but can miss a layout-sensitive restriction. Keep stack
  and caller placement predicates in shared infrastructure or explicitly
  review the intended layout classes. Empty, full, failure and overlapping
  cases need coverage when the interface permits them.
- **Memory ownership inferred from an address.** The stack-budget cap is
  useful, but its arithmetic theorem ranges over aligned addresses and
  does not prove that those addresses are available under a particular
  loader or PMA map. Use actual allocation ownership and separation from
  executable-owned bytes. Keep stack and scratch budgets under human
  review. Require per-instruction footprints so a store that writes back
  the same value or is undone remains visible.
- **The image chooses what success means.** The approved behavior may
  refer to specification constants or an explicit caller table. An
  implementation-controlled ELF field must not define the abstract domain,
  the correct result, or the acceptable failure status. Distinguish a
  mathematical table from the linked bytes implementing it.
- **File metadata diverges from loaded memory.** The current text check
  locates bytes using section headers and symbols. For fixed-address
  deployment, independently bind the same bytes to the program headers
  and the selected loader convention. Verify helper and data maps
  transitively and reject unsupported or ambiguous mappings.
- **Proof trust and audit scope.** Statement approval, infrastructure,
  model, loader assumptions, executable check and proof audit are distinct
  trust boundaries. Check the exact linked program in every registered
  theorem and all transitive proof dependencies. Keep a human-controlled
  approval record and report verified scope independently from test
  results. A correct finite trace proves functional termination. A time
  bound or constant-time behavior requires an additional reviewed property.

## Popcount review candidate

- The behavior admits every 128-bit input. The binding requires an aligned,
  readable four-word reference with a nonzero pointer and representable end.
  It leaves the callee stack and return location quantified.
- Both the original and constant-load implementations prove a requirement
  of zero stack bytes under the reviewed 64-byte budget. The constant
  fixture initializes the result from a compiler-emitted word in the
  16-byte pool at `0x80001c70`. The proof models the actual absolute load.
- Both implementations use the same proposed approval digest.
  `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a`
- The typed coverage field requires a witness for each value under the same
  entry predicate and stack bound. The popcount witnesses use a common
  input, return, and stack layout. The shared field permits layouts to vary
  for future interfaces. Coverage of meaningful layout classes remains
  part of the individual specification review.
- The four-222 binary linked correctly with its actual `memcmp` helper and
  all constant bytes. QEMU returned 0 for that input, against the required
  result of 24. Separate regression checks reject changed linked bytes,
  a changed entry and pool address, a changed load mapping, and missing
  reserved ranges. The kernel tests reject CANARY access, a stack over
  reserved CANARY bytes, and an empty abstract domain.
- The ordinary verifier rejects the candidate until the owner approves the
  new digest. The independent certificate, ELF, QEMU, and kernel checks
  are evidence for review.

## Repository evidence

- [Trace, access and linked image definitions](../proof/Riscfree/RV32/LinkedTrace.lean)
- [ABI, call frame and composition](../proof/Riscfree/RV32/ABI.lean)
- [Stack budget and the CANARY counterexample](../proof/Riscfree/RV32/StackBudget.lean)
- [Starter statement and coverage](../starter/proof/Routines/Popcount128/Spec.lean)
- [Starter statement and witness checks](../starter/infrastructure/scripts/RoutineChecks.lean)
- [ELF checks](../proof/Riscfree/Elf.lean)
- [RISC-V ELF psABI](https://riscv-non-isa.github.io/riscv-elf-psabi-doc/)
