import RangeInsert.Bounded.EntryPredecessor
import RangeInsert.Bounded.OuterLayout
import RangeInsert.Nonempty.Extension
import RangeInsert.Arithmetic

/-! The bounded routine's outer path that extends an existing predecessor
before calling the linked deletion helper. Adapted from the trapping
routine's `Nonempty/Extension.lean`. The routine loads the predecessor's key
during the cache arithmetic, stores the cache and the selected end, and
passes the caller's scratch storage to the helper, which builds the
deletion-key header in its own frame. -/

namespace Riscfree.RangeInsert.Bounded.EntryExtension

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32
open Riscfree.RawVec (Word Readable Writable CodeAgreesFor)
open Empty (Snapshot)
open EntryFrame (frameBase OutsideFrame pushed pushedWord frameAddress)
open InsertTable (instructions)
open Entry
open EntryEmpty (Frame)
open EntryPredecessor (Map inspectPredecessor)
open Nonempty (Call Arguments writeWords writeWordsOutside extendLow extendHigh)

set_option maxHeartbeats 2000000

/-- The predecessor touches or overlaps the input, so the strict-gap
branch at `0x8c` falls through to the coverage test. -/
theorem touchesStep {base : Word} {original : Machine} {memory : ByteMemory}
    (machine : MachineState original)
    (image : CodeImage instructions base { original with mem := memory })
    (state : Snapshot) (pc : state.pc = 0x8c#32) (touches : state.a4 = 0#32) :
    step (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory } { state with pc := 0x128 }) := by
  have taken := step8c machine image state pc
  rw [if_pos touches] at taken
  exact taken

/-- Through the predecessor inspection, the coverage test, the cache
arithmetic with the key load, the three stores, and the call. -/
def toHelperCount (call : Call) : Nat := 56 + call.search.count .upper

private def calculated (state : Snapshot) (low high key : Word) : Snapshot :=
  let resultLow := DeleteExtra.extendedLow low state.a3 state.s1
  { state with
    pc := 0x158#32
    a0 := resultLow
    a2 := key
    a3 := DeleteExtra.extendedHigh low high state.a3 state.s1
    a6 := Step.lessWord resultLow 0x1#32 }

/-- The branch to extension, the two-word cache arithmetic, and the load of
the predecessor's key cost twelve instructions. The stores follow this run. -/
theorem extensionArithmetic {base : Word} {original : Machine} {memory : ByteMemory}
    (machine : MachineState original)
    (image : CodeImage instructions base { original with mem := memory })
    (state : Snapshot) (atTest : state.pc = 0x128#32) (grows : state.a3.toNat < state.s1.toNat)
    (low high key : Word) (lowReadable : Readable original state.s0)
    (highReadable : Readable original (state.s0 + 4#32))
    (lowWord : WordAt memory state.s0.toNat low)
    (highWord : WordAt memory (state.s0 + 4#32).toNat high)
    (keyReadable : Readable original state.a2) (keyWord : WordAt memory state.a2.toNat key) :
    run 12 (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory } (calculated state low high key)) := by
  have test := step128 machine image _ atTest
  rw [if_neg (Nat.not_le.mpr grows)] at test
  refine runStep test ?_
  refine runStep (step12c machine image _ rfl low lowReadable lowWord) ?_
  refine runStep (step130 machine image _ rfl) ?_
  refine runStep (step134 machine image _ rfl high highReadable highWord) ?_
  refine runStep (step138 machine image _ rfl) ?_
  refine runStep (step13c machine image _ rfl) ?_
  refine runStep (step140 machine image _ rfl) ?_
  refine runStep (step144 machine image _ rfl) ?_
  refine runStep (step148 machine image _ rfl key keyReadable keyWord) ?_
  refine runStep (step14c machine image _ rfl) ?_
  refine runStep (step150 machine image _ rfl) ?_
  exact runStep (step154 machine image _ rfl) rfl

/-- The stores from the completed arithmetic to the helper call, in the
order of the instructions. -/
def extensionWrites (state : Snapshot) : List (Word × Word) :=
  [(state.s0, state.a0), (state.s0 + 4#32, state.a3), (state.a1, state.s1)]

/-- The memory after the extension's stores: the cache and the selected end. -/
def extensionStored (initial : Snapshot) (call : Call) (low high : Word)
    (memory : ByteMemory) : ByteMemory :=
  writeWords memory [
    (initial.a1, extendLow call low), (initial.a1 + 4#32, extendHigh call low high),
    (call.search.wordSlot (call.rank - 1) + 4#32, call.stop)]

structure ExtensionSetup (base : Word) (original : Machine) (state : Snapshot) : Prop where
  low : Writable original state.s0
  high : Writable original (state.s0 + 4#32)
  stop : Writable original state.a1
  codeApart : ∀ byte, base.toNat ≤ byte → byte < base.toNat + 4 * instructions.length →
    ∀ write ∈ extensionWrites state, byte < write.1.toNat ∨ write.1.toNat + 4 ≤ byte

def extensionCallState (base : Word) (state : Snapshot) : Snapshot :=
  { state with
    pc := OuterLayout.helperOffset, ra := base + 0x180#32,
    a0 := state.sp, a1 := state.s0, a3 := state.s1, a4 := state.s4, a5 := state.s3 }

/-- Ten instructions execute the three stores and call the helper at the
linked offset, with the map reference at the frame base and the caller's
scratch storage in `a4` and `a5`. -/
theorem extensionSetup {base : Word} {original : Machine} {memory : ByteMemory}
    (machine : MachineState original)
    (image : CodeImage instructions base { original with mem := memory })
    (state : Snapshot) (atStores : state.pc = 0x158#32)
    (setup : ExtensionSetup base original state) :
    run 10 (sync base { original with mem := memory } state) =
      some (sync base { original with mem := writeWords memory (extensionWrites state) }
        (extensionCallState base state)) := by
  let prefixMemory (count : Nat) : ByteMemory := writeWords memory ((extensionWrites state).take count)
  have sameCode (count : Nat) : CodeAgreesFor (4 * instructions.length) base memory (prefixMemory count) := by
    intro byte low high
    exact writeWordsOutside _ _ byte fun write member =>
      setup.codeApart byte low high write (List.mem_of_mem_take member)
  have atPartial (count : Nat) : CodeImage instructions base { original with mem := prefixMemory count } :=
    image.withMemory (prefixMemory count) (sameCode count)
  refine runStep (step158 machine image _ atStores setup.low) ?_
  refine runStep (step15c machine (atPartial 1) _ rfl setup.high) ?_
  refine runStep (step160 machine (atPartial 2) _ rfl setup.stop) ?_
  refine runStep (step164 machine (atPartial 3) _ rfl) ?_
  refine runStep (step168 machine (atPartial 3) _ rfl) ?_
  refine runStep (step16c machine (atPartial 3) _ rfl) ?_
  refine runStep (step170 machine (atPartial 3) _ rfl) ?_
  refine runStep (step174 machine (atPartial 3) _ rfl) ?_
  refine runStep (step178 machine (atPartial 3) _ rfl) ?_
  exact runStep (step17c machine (atPartial 3) _ rfl rfl) rfl


/-- Extension needs the cache and the selected end to be writable. -/
structure ExtensionPrefix (base returnAddress : Word) (original : Machine) (initial : Snapshot)
    (call : Call) (low high : Word) : Prop where
  frame : Frame base returnAddress original initial
  arguments : Arguments initial call
  map : Map base original initial.sp call
  nonempty : call.start.toNat ≤ call.stop.toNat
  found : 0 < call.rank
  touches : call.start.toNat ≤ call.predecessor.value.toNat + 1
  grows : call.predecessor.value.toNat < call.stop.toNat
  cacheFits : initial.a1.toNat + 8 ≤ 2 ^ 32
  cacheOutside : ∀ byte, initial.a1.toNat ≤ byte → byte < initial.a1.toNat + 8 →
    OutsideFrame initial.sp byte
  cacheLow : WordAt original.mem initial.a1.toNat low
  cacheHigh : WordAt original.mem (initial.a1.toNat + 4) high
  cacheLowReadable : Readable original initial.a1
  cacheHighReadable : Readable original (initial.a1 + 4#32)
  cacheLowWritable : Writable original initial.a1
  cacheHighWritable : Writable original (initial.a1 + 4#32)
  endWritable : Writable original (call.search.wordSlot (call.rank - 1) + 4#32)
  codeApart : ∀ byte, base.toNat ≤ byte → byte < base.toNat + 4 * instructions.length →
    (byte < initial.a1.toNat ∨ initial.a1.toNat + 8 ≤ byte) ∧
      (byte < call.search.slot (call.rank - 1) + 4 ∨ call.search.slot (call.rank - 1) + 8 ≤ byte)

private theorem touchFlag {start stop : Word} (touches : start.toNat ≤ stop.toNat + 1) :
    Step.lessWord stop 0xffffffff#32 &&& Step.lessWord (stop + 1#32) start = 0#32 := by
  unfold Step.lessWord
  by_cases increment : stop.toNat < (0xffffffff#32).toNat
  · have noGap : ¬ (stop + 1#32).toNat < start.toNat := by
      intro gap
      have strict := (Riscfree.RangeInsert.predecessorGap start stop).mp ⟨increment, gap⟩
      omega
    rw [if_neg noGap, if_pos increment]
    rfl
  · rw [if_neg increment]
    split <;> rfl

/-- Registers for the helper after the caller has installed the extended end
and updated the cache. -/
structure ExtensionCalling (base : Word) (initial : Snapshot) (call : Call) (state : Snapshot) :
    Prop where
  pc : state.pc = OuterLayout.helperOffset
  sp : state.sp = frameBase initial.sp
  ra : state.ra = base + 0x180#32
  mapRef : state.a0 = state.sp
  cache : state.a1 = initial.a1
  start : state.a2 = call.predecessor.key
  stop : state.a3 = call.stop
  scratchData : state.a4 = initial.a4
  scratchCapacity : state.a5 = initial.a5
  s0 : state.s0 = initial.a1
  s1 : state.s1 = call.stop
  s3 : state.s3 = initial.a5
  s4 : state.s4 = initial.a4
  s5 : state.s5 = initial.a0
  saved : state.s6 = initial.s6 ∧ state.s7 = initial.s7 ∧ state.s8 = initial.s8 ∧
    state.s9 = initial.s9 ∧ state.s10 = initial.s10

theorem ExtensionPrefix.toHelper {base returnAddress : Word} {original : Machine} {initial : Snapshot}
    {call : Call} {low high : Word}
    (premises : ExtensionPrefix base returnAddress original initial call low high) :
    ∃ state : Snapshot,
      run (toHelperCount call) (sync base original { initial with pc := 0 }) =
        some (sync base { original with mem := extensionStored initial call low high (pushed original.mem initial) } state) ∧
      ExtensionCalling base initial call state := by
  obtain ⟨state, inspected, regs⟩ := inspectPredecessor premises.frame premises.arguments premises.map
    premises.nonempty premises.found
  let memory := pushed original.mem initial
  let testing : Snapshot := { state with pc := 0x128#32 }
  let computed := calculated testing low high call.predecessor.key
  have frame := premises.frame
  let machine := frame.mode.toMachineState
  have cacheHighNat : (initial.a1 + 4#32).toNat = initial.a1.toNat + 4 := by
    rw [BitVec.toNat_add]
    change (initial.a1.toNat + 4) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by have := premises.cacheFits; omega)
  let index := call.rank - 1
  have inMap : index < call.length.toNat := by
    have bound := call.rank_le
    dsimp only [index]
    have positive := premises.found
    omega
  have keyMap := premises.map.keys (by omega)
  have keyNat : (call.search.wordSlot index).toNat = call.search.slot index :=
    SortedMap.Search.slotNat keyMap inMap
  have endNat : (call.search.wordSlot index + 4#32).toNat = call.search.slot index + 4 := by
    rw [BitVec.toNat_add, keyNat]
    change (call.search.slot index + 4) % 2 ^ 32 = _
    have fits := keyMap.fits
    change call.search.data.toNat + 8 * call.length.toNat ≤ 2 ^ 32 at fits
    change (call.search.data.toNat + 8 * index + 4) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have kept {address : Nat} {value : Word} (word : WordAt original.mem address value)
      (outside : ∀ byte, address ≤ byte → byte < address + 4 →
        OutsideFrame initial.sp byte) : WordAt memory address value :=
    pushedWord initial frame.frameFits word outside
  have atTest : step (sync base { original with mem := memory } state) =
      some (sync base { original with mem := memory } testing) :=
    touchesStep machine frame.pushedImage state regs.pc (by rw [regs.gap]; exact touchFlag premises.touches)
  have testingCache : testing.s0 = initial.a1 := regs.cached
  have testingKey : testing.a2 = call.search.wordSlot index := regs.predecessorKeyAddress
  have computedCache : computed.s0 = initial.a1 := regs.cached
  have computedEnd : computed.a1 = call.search.wordSlot index + 4#32 := regs.predecessorEndAddress
  have computedStop : computed.s1 = call.stop := regs.stop
  have computedLow : computed.a0 = extendLow call low := by
    change DeleteExtra.extendedLow low state.a3 state.s1 = _
    rw [regs.predecessorEnd, regs.stop]
    rfl
  have computedHigh : computed.a3 = extendHigh call low high := by
    change DeleteExtra.extendedHigh low high state.a3 state.s1 = _
    rw [regs.predecessorEnd, regs.stop]
    rfl
  have arithmetic : run 12 (sync base { original with mem := memory } testing) =
      some (sync base { original with mem := memory } computed) := by
    apply extensionArithmetic machine frame.pushedImage testing rfl
    · change state.a3.toNat < state.s1.toNat
      rw [regs.predecessorEnd, regs.stop]
      exact premises.grows
    · rw [testingCache]; exact premises.cacheLowReadable
    · rw [testingCache]; exact premises.cacheHighReadable
    · rw [testingCache]
      exact kept premises.cacheLow fun byte left right => premises.cacheOutside byte left (by omega)
    · rw [testingCache, cacheHighNat]
      exact kept premises.cacheHigh fun byte left right => premises.cacheOutside byte (by omega) (by omega)
    · rw [testingKey]; exact keyMap.readable index inMap
    · rw [testingKey, keyNat]
      exact kept (keyMap.keyWord index inMap) fun byte left right =>
        premises.map.entriesOutside index inMap byte left (by omega)
  have setup : ExtensionSetup base original computed := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [computedCache]; exact premises.cacheLowWritable
    · rw [computedCache]; exact premises.cacheHighWritable
    · rw [computedEnd]; exact premises.endWritable
    · intro byte left right write member
      obtain ⟨cacheApart, oldEndApart⟩ := premises.codeApart byte left right
      simp only [extensionWrites, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · simp only [computedCache]; omega
      · simp only [computedCache, cacheHighNat]; omega
      · simpa only [computedEnd, endNat, Nat.add_assoc] using oldEndApart
  have entered := extensionSetup machine frame.pushedImage computed rfl setup
  refine ⟨extensionCallState base computed, ?_, ?_⟩
  · have writes : writeWords memory (extensionWrites computed) = extensionStored initial call low high memory := by
      simp only [extensionWrites, extensionStored, computedCache, computedLow, computedHigh, computedEnd,
        computedStop, index]
    rw [show toHelperCount call = (33 + call.search.count .upper) + 23 by unfold toHelperCount; omega,
      runAdd, inspected, Option.bind_some]
    refine runStep atTest ?_
    rw [show 22 = 12 + 10 by decide, runAdd, arithmetic, Option.bind_some, ← writes]
    exact entered
  · obtain ⟨_, _, _, _, s6, s7, s8, s9, s10⟩ := regs.untouched
    exact ⟨rfl, regs.sp, rfl, rfl, regs.cached, rfl, regs.stop, regs.scratchData, regs.scratchCapacity,
      regs.cached, regs.stop, regs.scratchCapacity, regs.scratchData, regs.mapHeader, s6, s7, s8, s9, s10⟩

end Riscfree.RangeInsert.Bounded.EntryExtension
