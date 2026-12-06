"""Matched Lean goals and proof bodies for the symbolic automation follow-up."""

# The arithmetic variants share the same statement and contextual facts.
# The runner registers curated rules locally for the curated variant.
ARITHMETIC = {
    "rawVecHeader": (
        """(header : BitVec 32) (offset : Nat)
    (layout : header.toNat + 12 ≤ 2 ^ 32) (bound : offset ≤ 8) :
    (header + BitVec.ofNat 32 offset).toNat = header.toNat + offset""",
        """have fits : header.toNat + offset < 2 ^ 32 := by omega
rw [Address.addOffsetToNat fits]""",
        "Address.addOffsetToNat",
    ),
    "popcountFrame": (
        """(sp : BitVec 32) (room : 32 ≤ sp.toNat) :
    (sp + (0xfe0#12).signExtend 32).toNat ≤ sp.toNat - 16""",
        """rw [Address.subImmediateToNat (bytes := 32) (by decide) room]
omega""",
        "Address.subImmediateToNat",
    ),
    "popcountSpill": (
        """(range : StackRange) (sp : BitVec 32)
    (low : range.low ≤ sp.toNat) (room : sp.toNat + 32 ≤ range.high) :
    range.contains (sp + 23#32).toNat 1""",
        """have limit := range.fits
have fits : sp.toNat + 23 < 2 ^ 32 := by omega
rw [Address.addOffsetToNat fits]
simp only [StackRange.contains]
omega""",
        "Address.addOffsetToNat, StackRange.contains, !StackRange.fits",
    ),
    "sortedMapFrame": (
        """(sp offset : BitVec 32)
    (room : 32 ≤ sp.toNat) (within : offset.toNat ≤ 32) :
    (sp - 32#32 + offset).toNat ≤ sp.toNat""",
        """rw [Address.frameOffsetToNat room within]
omega""",
        "Address.frameOffsetToNat",
    ),
    "alignment": (
        """(sp : BitVec 32) (aligned : sp.toNat % 4 = 0)
    (_noWrap : sp.toNat + 28 < 2 ^ 32) :
    (sp + 28#32).toNat % 4 = 0""",
        """rw [Address.addOffsetToNat _noWrap]
omega""",
        "Address.addOffsetToNat",
    ),
    "registerChain": (
        """(state : Snapshot) (newValue : BitVec 32) :
    (((state.write 4 1 newValue).write 8 12 newValue).write 12 31 newValue).value 2 =
      state.value 2""",
        """simp (disch := decide) only [writeValueOther]""",
        "writeValueOther",
    ),
    "registerSymbolic": (
        """(state : Snapshot) (observed dest : Fin 32) (different : observed ≠ dest)
    (newValue : BitVec 32) :
    ((state.write 4 observed newValue).write 8 dest 0).value observed = newValue""",
        """rw [writeValueOther _ _ _ different, writeValueSame]""",
        "writeValueSame, writeValueOther",
    ),
}

BLOCKS = {
    "rangeDelete": (
        """{base stop : BitVec 32} {frame : Machine} {policy : AccessPolicy}
    {range : StackRange} (context : WordContext (rangeDeleteImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high) :
    LinkedTrace [rangeDeleteImage base] range policy stop 3
      (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base frame (rangeDeleteEnd ⟨0, registers⟩))""",
        """let state : Snapshot := ⟨0, registers⟩
let afterSub := state.write 4 14 (difference state)
let afterXor := afterSub.write 8 10 (complement state)
have sub : LinkedTrace [rangeDeleteImage base] range policy stop 1
    (sync base frame state) (sync base frame afterSub) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state ⟨0, by exact of_decide_eq_true rfl⟩ rfl
  exact context.pureOne ⟨0, by exact of_decide_eq_true rfl⟩ rfl (ordinary := rfl)
    (Step.sub fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide))
      (by decide) (writesNext _ _)) (spWithinSync low high) (spWithinSync low high)
have xor : LinkedTrace [rangeDeleteImage base] range policy stop 1
    (sync base frame afterSub) (sync base frame afterXor) := by
  obtain ⟨fetched, decoded⟩ := context.fetched afterSub ⟨1, by exact of_decide_eq_true rfl⟩ rfl
  exact context.pureOne ⟨1, by exact of_decide_eq_true rfl⟩ rfl (ordinary := rfl)
    (Step.xori fetched decoded (syncRead _ (by decide)) (by decide) (writesNext _ _))
    (spWithinSync low high) (spWithinSync low high)
have add : LinkedTrace [rangeDeleteImage base] range policy stop 1
    (sync base frame afterXor) (sync base frame (rangeDeleteEnd state)) := by
  obtain ⟨fetched, decoded⟩ := context.fetched afterXor ⟨2, by exact of_decide_eq_true rfl⟩ rfl
  exact context.pureOne ⟨2, by exact of_decide_eq_true rfl⟩ rfl (ordinary := rfl)
    (Step.add fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide))
      (by decide) (writesNext _ _)) (spWithinSync low high) (spWithinSync low high)
exact sub.append (xor.append add)""",
        """symbolic_run from 0 for 3 via index =>
  symbolic_pure context at index
  all_goals exact spWithinSync low high""",
    ),
    "rangeAnd": (
        """{base stop : BitVec 32} {frame : Machine} {policy : AccessPolicy}
    {range : StackRange} (context : WordContext (rangeAndImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high) :
    LinkedTrace [rangeAndImage base] range policy stop 1
      (sync base frame (⟨0, registers⟩ : Snapshot))
      (sync base frame ((⟨0, registers⟩ : Snapshot).write 4 20 (registers 10 &&& registers 13)))""",
        """let state : Snapshot := ⟨0, registers⟩
obtain ⟨fetched, decoded⟩ := context.fetched state ⟨0, by exact of_decide_eq_true rfl⟩ rfl
exact context.pureOne ⟨0, by exact of_decide_eq_true rfl⟩ rfl (ordinary := rfl)
  (Step.and fetched decoded (syncRead _ (by decide)) (syncRead _ (by decide))
    (by decide) (writesNext _ _)) (spWithinSync low high) (spWithinSync low high)""",
        """symbolic_pure context at 0
all_goals exact spWithinSync low high""",
    ),
    "mapAuipc": (
        """{base stop : BitVec 32} {frame : Machine} {policy : AccessPolicy}
    {range : StackRange} (context : WordContext (mapImage base) policy stop frame)
    (registers : Fin 32 → BitVec 32) (low : range.low ≤ (registers 2).toNat)
    (high : (registers 2).toNat ≤ range.high) :
    LinkedTrace [mapImage base] range policy stop 1
      (sync base frame (⟨4, registers⟩ : Snapshot))
      (sync base frame ((⟨4, registers⟩ : Snapshot).write 8 1 (base + 4 + (0#20 ++ 0#12))))""",
        """let state : Snapshot := ⟨4, registers⟩
obtain ⟨fetched, decoded⟩ := context.fetched state ⟨1, by exact of_decide_eq_true rfl⟩ rfl
exact context.pureOne ⟨1, by exact of_decide_eq_true rfl⟩ rfl (ordinary := rfl)
  (Step.auipc fetched decoded (by decide) (writesNext _ _))
  (spWithinSync low high) (spWithinSync low high)""",
        """symbolic_pure context at 1
all_goals exact spWithinSync low high""",
    ),
}
