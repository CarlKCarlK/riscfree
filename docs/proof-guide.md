# Proof guide

## Specification review

Review the routine's specification together with the shared machine contract.

- **Argument aliasing.** State the required disjointness or allowed overlap
  between arguments in the routine's binding. The shared entry checks
  separation from the stack and restricts writable caller regions against
  reserved image ranges. Argument regions can still overlap each other.
- **Object and allocation ownership.** Account for the full extents of
  objects and their backing allocations, including unused capacity and bytes
  with neither read nor write permission. Where ownership matters, express
  separation for those extents and grant access only to the bytes the routine
  may use. A caller region with both permissions clear still participates in
  the shared stack separation check.
- **Address arithmetic.** Bound scaled indexes and sums in natural numbers
  before using machine addresses. A mathematical range may end at
  `2 ^ 32`. A one-past-end pointer that the RV32 code constructs or returns
  must be representable, so its address must be strictly below `2 ^ 32`.
- **Permissions by input and outcome.** Derive caller permissions from the
  bound input and cover what each path accesses. A failure path needs
  permission for any reads and writes before it fails. An input that must
  return an error still belongs in the domain.
- **Implicit permissions.** The shared policy already permits reads and
  writes within the call's stack range and reads within the checked constant
  pool. Include those permissions when reviewing any access restriction.
  Prove initialization separately for each read that requires it.
- **Constructor postconditions.** Establish the representation invariants
  subsequent operations require, including valid metadata, backing
  storage, and the initialized portion of the object. Check that each
  successful constructor outcome satisfies the next operation's premises.
