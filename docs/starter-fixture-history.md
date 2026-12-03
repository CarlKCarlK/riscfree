# Historical starter fixtures

Each link points to the original files in Git history.

- [Optimization matrix and verification workflow at `ebafd02`](https://github.com/CarlKCarlK/riscfree/tree/ebafd02/scripts/fixtures).
  The workflow verified the `"z"`, level-2, and level-0 proofs. Levels 1
  and 3 ran under QEMU and matched the level-2 table. The level-0 proof
  linked two Rust iterator helpers and bounded cumulative stack use by
  48 bytes. The matrix also verified the seeded and 16-byte stack variants.
  [Workflow](https://github.com/CarlKCarlK/riscfree/blob/ebafd02/.github/workflows/verification.yml) · [Level-1 and level-3 runner](https://github.com/CarlKCarlK/riscfree/blob/ebafd02/scripts/check-starter-unrolled-levels.sh)
- [Original CANARY counterexample at `9e7be0f`](https://github.com/CarlKCarlK/riscfree/blob/9e7be0f/scripts/fixtures/starter-popcount128-canary-loophole.patch).
  A global store fit inside a claimed 2 GiB stack. The ported variant
  exercised rejection under the reviewed budget and the restricted store
  policy. [Ported patch](https://github.com/CarlKCarlK/riscfree/blob/ebafd02/scripts/fixtures/starter-popcount128-canary-ported.patch) · [Behavioral runner](https://github.com/CarlKCarlK/riscfree/blob/ebafd02/scripts/starter-behavioral-experiments.sh)
- [Fixed-address redesign at `867e9fe`](https://github.com/CarlKCarlK/riscfree/commit/867e9fe).
  The redesign replaced the matrix in CI with the read-only constant-pool
  proof and the four-222 counterexample. The canonical export uses
  `opt-level = "s"`.

## Current checks

The source verification workflow links a 10-instruction caller and helper.
The Sail trace checks both returns and a 32-byte maximum stack depth on a
concrete machine. Four more ELFs change only the caller's `jal ra` target, and
each has matching table bytes. The fixed-image checker must accept a recursive
call to the caller's own entry. It must reject a call four bytes into the
helper, a call four bytes into the caller itself, and a call to a linked
function that is neither a helper image nor a declared callee.

The source workflow and container acceptance share one approval regression.
It checks that the unedited digest is approved, changes the reviewed stack
budget from 64 to 128, and checks that the new digest is rejected.

The archive removes 8,678 lines of patches and runners. The linked-call
fixture takes about 270 lines, including its proof and runners. The net
reduction in the development tree is about 8,360 lines. The public
export drops 366 lines of development-only Lean tests and is 345 lines
smaller overall. Development CI still builds and replays those tests.
