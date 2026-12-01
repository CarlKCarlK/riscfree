#!/usr/bin/env bash
# Acceptance experiments for behavioral approval, run in a dev copy of the starter.
# Usage: scripts/starter-behavioral-experiments.sh <dev copy> <absolute path of the seeded patch>
# It commits a temporary test-only approval in the dev copy; never copy that commit anywhere.
set -uo pipefail
dev=${1:?dev copy}; patch=${2:?seeded patch}
cd "$dev" || exit 1
log() { echo "[$(date +%H:%M:%S)] $*"; }
pass() { log "PASS $*"; }
fail() { log "FAIL $*"; }
approvals=proof/Routines/approved-statements.txt
expect_reject() {  # reason, what
    if just prove > /tmp/exp.log 2>&1; then fail "$2 was accepted"; tail -5 /tmp/exp.log; return; fi
    if grep -qF "$1" /tmp/exp.log; then pass "$2 rejected ($1)"; else fail "$2 rejected for another reason"; grep -E "error" /tmp/exp.log | head -3; fi
}
record=$(just statement-digest popcount128 Routines.Popcount128.Spec 2>/dev/null | tail -1)
log "digest record: $record"
grep -v '^\(popcount128\|Routines.Popcount128.Spec\) ' "$approvals" > /tmp/approvals && echo "$record" >> /tmp/approvals && cp /tmp/approvals "$approvals"
git add -A && git -c user.name=dev -c user.email=dev@localhost commit -q -m "temporary test approval (dev copy only)"
cp "$approvals" /tmp/approvals.orig

log "1. original implementation"
s=$(date +%s); if just verify > /tmp/v1.log 2>&1; then pass "original verifies ($(( $(date +%s) - s )) s)"; else fail "original"; tail -15 /tmp/v1.log; fi

log "2. second implementation against the same approval"
git apply "$patch" || fail "patch did not apply"
just disasm popcount128 2>/dev/null | grep -cE "^[0-9a-f]+: [0-9a-f]{8} " | sed 's/^/   variant instructions: /'
s=$(date +%s); if just verify > /tmp/v2.log 2>&1; then pass "variant verifies ($(( $(date +%s) - s )) s)"; else fail "variant"; grep -E "error" /tmp/v2.log | head -8; fi
cmp -s "$approvals" /tmp/approvals.orig && pass "approval file unchanged" || fail "approval file changed"
[ "$(just statement-digest popcount128 Routines.Popcount128.Spec 2>/dev/null | tail -1)" = "$record" ] && pass "digest unchanged for the variant" || fail "digest changed"
grep -h "popcount128Steps\|ReturnsIn instructions" proof/Routines/Popcount128.lean | head -3
git checkout -q -- . && git clean -qfd proof src

log "3. wrong implementation"
sed -i 's|    total as u8|    (total + 1) as u8|' src/lib.rs
expect_reject "bytes differ from the Lean proof" "a wrong implementation with the old proof"
git checkout -q -- src

log "4. changed statement"
sed -i 's|^  image : CodeImage code base machine$|&\n  extra : True := trivial|' proof/Routines/Popcount128/Spec.lean
expect_reject "approved statement or digest differs" "an edited statement"
git checkout -q -- proof

log "5. decoy table in the registry"
sed -i 's|      instructions := Popcount128.instructions|      instructions := Popcount128.decoy|' proof/Routines.lean
printf '\nnamespace Routines.Popcount128\ndef decoy : Riscfree.RV32.Code := instructions.take 27\nend Routines.Popcount128\n' >> proof/Routines/Popcount128/Code.lean
expect_reject "must state exactly" "a registry entry naming a decoy table"
git checkout -q -- proof

log "6. approval guard without a terminal"
if just approve-statement popcount128 Routines.Popcount128.Spec < /dev/null > /tmp/a.log 2>&1; then fail "approved without a terminal"; else grep -qF "approvals are for people" /tmp/a.log && pass "approve-statement refuses without a terminal" || { fail "unexpected approve output"; cat /tmp/a.log | tail -3; }; fi
cmp -s "$approvals" /tmp/approvals.orig && pass "approval file still unchanged" || fail "approval file changed"

log "7. digest stability"
[ "$(just statement-digest popcount128 Routines.Popcount128.Spec 2>/dev/null | tail -1)" = "$record" ] && pass "digest stable" || fail "digest unstable"

log "8. kernel replay"
s=$(date +%s); if just kernel-check > /tmp/k.log 2>&1; then pass "kernel-check ($(( $(date +%s) - s )) s, $(grep -c '^replayed' /tmp/k.log) replays)"; else fail "kernel-check"; tail -5 /tmp/k.log; fi
log "done"
