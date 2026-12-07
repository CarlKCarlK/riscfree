import Helpers.Memmove.Call
import Memory.Move
import Memory.RV32Words
import Riscfree.RV32.DecodeClasses

/-!
# Version 1 certificate for the pinned `memmove`

Layer 3 of the compiler-helper design: a theorem about the pinned trampoline
and body (`Code.lean`) at arbitrary load addresses, for every input that
satisfies its named premises. Proof-only; no approved statement may depend on
it.

* **Code.** The trampoline `auipc t1, hi; jr lo(t1)` at `shimBase` and the
  body at `bodyBase = shimBase + shimTarget hi lo`, in a `CallEntry` for the
  two-image program (`program hi lo bodyOffset`).
* **Premises,** each a named definition so that version 2 can drop
  `Aligned` without touching any model or statement:
  `Aligned dst src count` (version 1 only), `DestinationFits dst count`
  (necessary: `Boundary.notMove`), `SourceFits src count`, present source
  bytes, readable source and writable destination at every naturally aligned
  width, the 32-byte frame below `sp` apart from both ranges, and the
  destination apart from the code.
* **Footprint.** The helper's own `policy`: reads of the frame and the
  source, writes of the frame and the destination, each naturally aligned.
  A caller proves `(policy sp dst src count).refines` of its own policy once. For `count = 0`
  both caller ranges are empty, so the only accesses are to the frame: the
  body saves and restores `s0` at `28(sp)` after `addi sp, sp, -32`.
* **Effect.** `a0 = dst`, and every byte outside the frame is the byte of
  `Mem.move` of the entry memory. The ABI register frame of `CallResult`
  keeps every callee-saved register and the stack pointer; the
  caller-saved registers other than `a0` (including `t1`) are unspecified.
* **Stack.** The literal 32 bytes below `sp`; a caller with frame `F`
  composes `F + 32`.
-/

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-! ## Named premises -/

/-- Version 1 only: source, destination and count are multiples of four.
Version 2 drops this premise. -/
def Aligned (dst src count : Word) : Prop :=
  dst.toNat % 4 = 0 ∧ src.toNat % 4 = 0 ∧ count.toNat % 4 = 0

/-- The destination's end pointer does not wrap. Necessary: see
`Boundary.notMove`. For a 32-bit `dst` it is the reviewed form
`count = 0 ∨ dst + count < 2^32` (`destinationFitsIff`). -/
def DestinationFits (dst count : Word) : Prop := dst.toNat + count.toNat < 2 ^ 32

/-- The source's end pointer does not wrap. This is the form the version 1
proof establishes; whether `src + count = 2^32` is also safe is not settled
here. -/
def SourceFits (src count : Word) : Prop := src.toNat + count.toNat < 2 ^ 32

theorem destinationFitsIff (dst count : Word) :
    DestinationFits dst count ↔ count.toNat = 0 ∨ dst.toNat + count.toNat < 2 ^ 32 := by
  have := dst.isLt
  unfold DestinationFits
  omega

def source (src count : Word) : ByteRange := ⟨src.toNat, count.toNat⟩
def destination (dst count : Word) : ByteRange := ⟨dst.toNat, count.toNat⟩

/-- The helper's 32-byte frame below the caller's stack pointer. -/
def frame (sp : Word) : StackRange := StackRange.below sp 32

/-- Every naturally aligned access of width 1, 2 or 4 within `range` is to a
PMA region with the given permission. -/
def RangePermission (machine : Machine) (range : ByteRange) (write : Bool) : Prop :=
  ∀ (address : BitVec 32) (width : Nat), width ∈ [1, 2, 4] → address.toNat % width = 0 →
    range.contains address.toNat width →
    ∃ regions region, Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) width = some region ∧
      (if write then region.attributes.writable else region.attributes.readable) = true

/-- The helper's own data accesses: naturally aligned reads of its frame
and the source, and writes of its frame and the destination. -/
def policy (sp dst src count : Word) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧ address % width = 0 ∧
      ((frame sp).contains address width ∨ (source src count).contains address width),
    fun address width => width ∈ [1, 2, 4] ∧ address % width = 0 ∧
      ((frame sp).contains address width ∨ (destination dst count).contains address width)⟩

/-! ## The trampoline for all immediates -/

private theorem appendNat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem upperFields (hi : BitVec 20) : (shimUpperWord hi).extractLsb' 0 7 = 23#7 ∧
    (shimUpperWord hi).extractLsb' 12 20 = hi ∧ (shimUpperWord hi).extractLsb' 7 5 = 6#5 := by
  have := hi.isLt
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [shimUpperWord, BitVec.extractLsb'_toNat, appendNat, Nat.shiftRight_eq_div_pow]
    simp
    omega

private theorem jumpFields (lo : BitVec 12) : (shimJumpWord lo).extractLsb' 0 7 = 103#7 ∧
    (shimJumpWord lo).extractLsb' 12 3 = 0#3 ∧ (shimJumpWord lo).extractLsb' 20 12 = lo ∧
    (shimJumpWord lo).extractLsb' 15 5 = 6#5 ∧ (shimJumpWord lo).extractLsb' 7 5 = 0#5 := by
  have := lo.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [shimJumpWord, BitVec.extractLsb'_toNat, appendNat, Nat.shiftRight_eq_div_pow]
    simp
    omega

/-- Sail decodes both trampoline words as listed, for every pair of immediates. -/
theorem shimDecodes (hi : BitVec 20) (lo : BitVec 12) : TableDecodes (shimAt hi lo) := by
  intro state privilege landingPad misa misaRead multiply entry member
  simp only [shimAt, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · obtain ⟨opcode, immediate, destination⟩ := upperFields hi
    dsimp only
    rw [DecodeClasses.decodeAUIPC _ state privilege landingPad opcode, immediate, destination]
    rfl
  · obtain ⟨opcode, funct3, immediate, base, destination⟩ := jumpFields lo
    dsimp only
    rw [DecodeClasses.decodeJALR _ state privilege landingPad opcode funct3, immediate, base, destination]
    rfl

private theorem notCompressed (word : BitVec 32) (low : word.toNat % 4 = 3) :
    isRVC (word.extractLsb' 0 16) = false := by
  have bits : Sail.BitVec.extractLsb (word.extractLsb' 0 16) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb'_toNat]
    omega
  unfold isRVC
  rw [bits]
  rfl

theorem shimUncompressed (hi : BitVec 20) (lo : BitVec 12) :
    ∀ entry ∈ shimAt hi lo, isRVC (entry.1.extractLsb' 0 16) = false := by
  intro entry member
  simp only [shimAt, List.mem_cons, List.not_mem_nil, or_false] at member
  have := hi.isLt
  have := lo.isLt
  rcases member with rfl | rfl <;> apply notCompressed <;>
    simp only [shimUpperWord, shimJumpWord, appendNat] <;> simp <;> omega

set_option maxRecDepth 32768 in
theorem bodyUncompressed : ∀ entry ∈ body, isRVC (entry.1.extractLsb' 0 16) = false := by
  decide +kernel

/-! ## Contexts and copy facts from the premises -/

private theorem permissionOf {machine : Machine} {address : BitVec 32} {width : Nat} {write : Bool}
    {regions : List PMA_Region} {region : PMA_Region}
    (read : Sail.readReg Register.pma_regions machine = .ok regions machine)
    (matched : matching_pma regions (.Physaddr (address.setWidth 34)) width = some region)
    (allowed : (if write then region.attributes.writable else region.attributes.readable) = true) :
    ∃ regions region, machine.regs.get? Register.pma_regions = some regions ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) width = some region ∧
      (if write then region.attributes.writable else region.attributes.readable) = true :=
  ⟨regions, region, readReg_succ.mp read, matched, allowed⟩

/-- Every allowed access of width `width` is to a PMA region with the
needed permission. -/
private theorem allowedPermission {program : Program} {base resume sp : Word} {machine : Machine}
    (entry : CallEntry program base resume sp 32 machine) {range : ByteRange} {write : Bool}
    (permitted : RangePermission machine range write) {address : BitVec 32} {width : Nat}
    (widths : width ∈ [1, 2, 4]) (aligned : address.toNat % width = 0)
    (inside : (frame sp).contains address.toNat width ∨ range.contains address.toNat width) :
    ∃ regions region, machine.regs.get? Register.pma_regions = some regions ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) width = some region ∧
      (if write then region.attributes.writable else region.attributes.readable) = true := by
  rcases inside with stack | data
  · obtain ⟨regions, region, read, matched, readable, writable⟩ :=
      entry.stackAccessible address width widths aligned stack
    exact permissionOf read matched (by cases write <;> simpa)
  · obtain ⟨regions, region, read, matched, allowed⟩ := permitted address width widths aligned data
    exact permissionOf read matched allowed

/-- A write the policy allows misses every byte of the program's text. -/
private theorem writeOutsideText {program : Program} {base resume sp dst src count : Word}
    {machine : Machine} (entry : CallEntry program base resume sp 32 machine)
    (codeApart : ∀ byte, program.text base byte → ¬ (destination dst count).contains byte 1)
    {address width : Nat} (allowed : (policy sp dst src count).write address width)
    {byte : Nat} (text : program.text base byte) : byte < address ∨ address + width ≤ byte := by
  obtain ⟨_, _, inside⟩ := allowed
  by_contra! overlap
  rcases inside with stack | data
  · apply entry.textOutsideStack byte text
    simp only [frame, StackRange.below, StackRange.contains] at stack ⊢
    omega
  · apply codeApart byte text
    simp only [destination, ByteRange.contains] at data ⊢
    omega

private theorem imageText {program : Program} {base : Word} {image : LinkedImage}
    (member : image ∈ program.images base) {byte : Nat}
    (low : image.base.toNat ≤ byte) (high : byte < image.base.toNat + 4 * image.code.length) :
    program.text base byte :=
  ⟨image, member, low, high⟩

private theorem context {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    {shimBase resume sp dst src count : Word} {machine : Machine}
    (entry : CallEntry (program hi lo bodyOffset) shimBase resume sp 32 machine)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (sourceReadable : RangePermission machine (source src count) false)
    (destinationWritable : RangePermission machine (destination dst count) true)
    (codeApart : ∀ byte, (program hi lo bodyOffset).text shimBase byte →
      ¬ (destination dst count).contains byte 1)
    {image : LinkedImage} (member : image ∈ (program hi lo bodyOffset).images shimBase)
    (decodes : TableDecodes image.code)
    (uncompressed : ∀ entry ∈ image.code, isRVC (entry.1.extractLsb' 0 16) = false) :
    WordContext image (policy sp dst src count) resume machine where
  mode := entry.mode
  multiply := multiply
  loaded := entry.loaded image member
  decodeWords := decodes
  uncompressed := uncompressed
  stopOutside := entry.beforeResume member
  readable := by
    intro address ⟨widths, aligned, inside⟩
    obtain ⟨regions, region, read, matched, allowed⟩ :=
      allowedPermission entry sourceReadable widths aligned inside
    exact ⟨regions, region, read, matched, allowed, aligned⟩
  writable := by
    intro address ⟨widths, aligned, inside⟩
    obtain ⟨regions, region, read, matched, allowed⟩ :=
      allowedPermission entry destinationWritable widths aligned inside
    exact ⟨regions, region, read, matched, allowed, aligned⟩
  immutable := fun _ allowed byte low high =>
    writeOutsideText entry codeApart allowed (imageText member low high)

private theorem spillNat {sp : Word} (fits : 32 ≤ sp.toNat) : spill sp = sp.toNat - 4 := by
  unfold spill
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by simpa using fits)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The certificate -/

set_option maxHeartbeats 1000000 in
/-- The pinned `memmove`, called through its trampoline, copies `count`
bytes from `src` to `dst` (overlap allowed in either direction) and returns
`dst`, within its own footprint and a 32-byte frame. -/
theorem call {shimBase bodyBase : Word} {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    (reaches : shimBase + shimTarget hi lo = bodyBase)
    (placed : shimBase + BitVec.ofInt 32 bodyOffset = bodyBase)
    {machine : Machine} {resume sp dst src count : Word}
    (entry : CallEntry (program hi lo bodyOffset) shimBase resume sp 32 machine)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (dstRead : machine.regs.get? Register.x10 = some dst)
    (srcRead : machine.regs.get? Register.x11 = some src)
    (countRead : machine.regs.get? Register.x12 = some count)
    (aligned : Aligned dst src count)
    (destinationFits : DestinationFits dst count)
    (sourceFits : SourceFits src count)
    (sourcePresent : ∀ offset < count.toNat, ∃ byte, machine.mem[src.toNat + offset]? = some byte)
    (sourceReadable : RangePermission machine (source src count) false)
    (destinationWritable : RangePermission machine (destination dst count) true)
    (frameApartSource : ∀ offset < count.toNat, ¬ (frame sp).contains (src.toNat + offset) 1)
    (frameApartDestination : ∀ offset < count.toNat, ¬ (frame sp).contains (dst.toNat + offset) 1)
    (codeApart : ∀ byte, (program hi lo bodyOffset).text shimBase byte →
      ¬ (destination dst count).contains byte 1) :
    ∃ (steps : Nat) (final : Machine),
      CallResult ((program hi lo bodyOffset).images shimBase) (frame sp) (policy sp dst src count)
        resume steps machine final ∧
      final.regs.get? Register.x10 = some dst ∧
      (∀ address, ¬ (frame sp).contains address 1 →
        final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?) ∧
      IntegerRegistersPresent final := by
  obtain ⟨dstAligned, srcAligned, countAligned⟩ := aligned
  have fits : 32 ≤ sp.toNat := entry.stackFits
  have spillAt := spillNat fits
  have spAligned := entry.stackAligned
  have shimMember : shimText shimBase hi lo ∈ (program hi lo bodyOffset).images shimBase := by
    rw [programImages]; exact List.mem_cons_self
  have bodyMember : text bodyBase ∈ (program hi lo bodyOffset).images shimBase := by
    rw [programImages, placed]; simp
  have bodyAligned : bodyBase.toNat % 4 = 0 := (entry.loaded _ bodyMember).aligned
  obtain ⟨bit0, bit1⟩ := alignedBits bodyBase bodyAligned
  have link : ShimLink shimBase bodyBase hi lo :=
    ⟨reaches, by simp [bit1], maskEven bodyBase bit0⟩
  have shimCtx := context entry multiply sourceReadable destinationWritable codeApart shimMember
    (shimDecodes hi lo) (shimUncompressed hi lo)
  have bodyCtx := context entry multiply sourceReadable destinationWritable codeApart bodyMember
    bodyDecodes bodyUncompressed
  have byteRead : ∀ pointer : Word, src.toNat ≤ pointer.toNat → pointer.toNat < src.toNat + count.toNat →
      BytePermission machine pointer false := by
    intro pointer low high
    obtain ⟨regions, region, read, matched, allowed⟩ :=
      sourceReadable pointer 1 (by simp) (Nat.mod_one _)
        (by simp only [source, ByteRange.contains]; omega)
    exact permissionOf read matched allowed
  have byteWrite : ∀ pointer : Word, dst.toNat ≤ pointer.toNat → pointer.toNat < dst.toNat + count.toNat →
      BytePermission machine pointer true := by
    intro pointer low high
    obtain ⟨regions, region, read, matched, allowed⟩ :=
      destinationWritable pointer 1 (by simp) (Nat.mod_one _)
        (by simp only [destination, ByteRange.contains]; omega)
    exact permissionOf read matched allowed
  have copy : AlignedCopy bodyBase (policy sp dst src count) machine src.toNat dst.toNat count.toNat :=
    { srcFits := sourceFits
      dstFits := destinationFits
      srcAligned := srcAligned
      dstAligned := dstAligned
      countAligned := countAligned
      byteData := sourcePresent
      wordData := by
        intro offset _ within
        obtain ⟨byte0, read0⟩ := sourcePresent offset (by omega)
        obtain ⟨byte1, read1⟩ := sourcePresent (offset + 1) (by omega)
        obtain ⟨byte2, read2⟩ := sourcePresent (offset + 2) (by omega)
        obtain ⟨byte3, read3⟩ := sourcePresent (offset + 3) (by omega)
        refine ⟨wordOfBytes ![byte0, byte1, byte2, byte3], fun index => ?_⟩
        rw [wordOfBytesByte]
        fin_cases index
        · simpa using read0
        · simpa [Nat.add_assoc] using read1
        · simpa [Nat.add_assoc] using read2
        · simpa [Nat.add_assoc] using read3
      byteAccess :=
        { read := fun offset inside => ⟨by simp, Nat.mod_one _,
            Or.inr (by simp only [source, ByteRange.contains]; omega)⟩
          write := fun offset inside => ⟨by simp, Nat.mod_one _,
            Or.inr (by simp only [destination, ByteRange.contains]; omega)⟩
          readable := byteRead
          writable := byteWrite
          outside := by
            intro offset inside
            by_contra! overlap
            apply codeApart (dst.toNat + offset)
              (imageText bodyMember (by simpa [text] using overlap.1) (by simpa [text] using overlap.2))
            simp only [destination, ByteRange.contains]
            omega }
      readWord := fun offset offsetAligned within =>
        ⟨by simp, by omega, Or.inr (by simp only [source, ByteRange.contains]; omega)⟩
      writeWord := fun offset offsetAligned within =>
        ⟨by simp, by omega, Or.inr (by simp only [destination, ByteRange.contains]; omega)⟩ }
  have spillInFrame : (frame sp).contains (spill sp) 4 := by
    simp only [frame, StackRange.below, StackRange.contains, spillAt]
    omega
  have readSpill : (policy sp dst src count).read (spill sp) 4 :=
    ⟨by simp, by rw [spillAt]; omega, Or.inl spillInFrame⟩
  have writeSpill : (policy sp dst src count).write (spill sp) 4 :=
    ⟨by simp, by rw [spillAt]; omega, Or.inl spillInFrame⟩
  have srcApart : ∀ offset < count.toNat,
      src.toNat + offset < spill sp ∨ spill sp + 4 ≤ src.toNat + offset := by
    intro offset inside
    have outside := frameApartSource offset inside
    simp only [frame, StackRange.below, StackRange.contains] at outside
    rw [spillAt]
    omega
  have dstSpillApart : ∀ byte, spill sp ≤ byte → byte < spill sp + 4 →
      byte < dst.toNat ∨ dst.toNat + count.toNat ≤ byte := by
    intro byte low high
    by_contra! inside
    apply frameApartDestination (byte - dst.toNat) (by omega)
    simp only [frame, StackRange.below, StackRange.contains]
    rw [spillAt] at low high
    omega
  obtain ⟨steps, final, result, copied, present⟩ :=
    linkedCall link placed entry shimCtx bodyCtx dstRead srcRead countRead copy readSpill writeSpill
      srcApart dstSpillApart
  refine ⟨steps, final, result, copied.returned, ?_, present⟩
  intro address outsideFrame
  rw [Mem.moveByte]
  split
  · next inside =>
    have := copied.copied (address - dst.toNat) (by omega)
    rwa [Nat.add_sub_cancel' inside.1] at this
  · next outside =>
    apply copied.untouched address (by omega)
    simp only [frame, StackRange.below, StackRange.contains] at outsideFrame
    rw [spillAt]
    omega

/-! ## Word views of the effect -/

/-- A word whose bytes avoid the helper's frame reads after the call as in
`Mem.move` of the entry memory. -/
theorem wordAfter {machine final : Machine} {sp dst src count : Word}
    (moved : ∀ address, ¬ (frame sp).contains address 1 →
      final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?)
    {address : Nat} (apart : address + 4 ≤ sp.toNat - 32 ∨ sp.toNat ≤ address) (value : BitVec 32) :
    WordAt final.mem address value ↔
      WordAt (Mem.move machine.mem dst.toNat src.toNat count.toNat) address value := by
  have same : ∀ byte : Fin 4, final.mem[address + byte.val]? =
      (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address + byte.val]? := by
    intro byte
    apply moved
    simp only [frame, StackRange.below, StackRange.contains]
    have := byte.isLt
    omega
  unfold WordAt
  simp only [same]

/-- A destination word after the call holds the source word from the entry
memory, when it avoids the helper's frame. -/
theorem copiedWord {machine final : Machine} {sp dst src count : Word}
    (moved : ∀ address, ¬ (frame sp).contains address 1 →
      final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?)
    {offset : Nat} (inside : offset + 4 ≤ count.toNat)
    (apart : dst.toNat + offset + 4 ≤ sp.toNat - 32 ∨ sp.toNat ≤ dst.toNat + offset) (value : BitVec 32) :
    WordAt final.mem (dst.toNat + offset) value ↔ WordAt machine.mem (src.toNat + offset) value :=
  (wordAfter moved apart value).trans (Mem.wordAtMoveInside machine.mem inside value)

/-- A word outside the destination and the helper's frame is unchanged. -/
theorem keptWord {machine final : Machine} {sp dst src count : Word}
    (moved : ∀ address, ¬ (frame sp).contains address 1 →
      final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?)
    {address : Nat} (outside : address + 4 ≤ dst.toNat ∨ dst.toNat + count.toNat ≤ address)
    (apart : address + 4 ≤ sp.toNat - 32 ∨ sp.toNat ≤ address) (value : BitVec 32) :
    WordAt final.mem address value ↔ WordAt machine.mem address value :=
  (wordAfter moved apart value).trans (Mem.wordAtMoveOutside machine.mem outside value)

end Riscfree.Helpers.Memmove
