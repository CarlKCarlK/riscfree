import Riscfree.BorrowedRawVec.Spec
import Riscfree.RV32.OutcomeCall

namespace BoundedVec

open Riscfree.RV32 BorrowedRawVec LeanRV32D LeanRV32D.Functions

structure InsertArgs extends BorrowedRawVec.InsertArgs where
  resultPointer : Word

/-- The backing slice's one-past-end address also fits in an RV32 word. -/
def backingEndFits (stride : Nat) (args : Storage) : Prop :=
  args.data.toNat + stride * args.capacity.toNat < 2 ^ 32

def representation (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (memory : ByteMemory) (args : Storage) (elements : List Element) : Prop :=
  BorrowedRawVec.represents stride elementAt memory args elements ∧ backingEndFits stride args

def newBehavior (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop) :
    Behavior Storage Word :=
  let base := BorrowedRawVec.newSpec stride elementAt
  { base with
    bind := fun m args capacity => base.bind m args capacity ∧ backingEndFits stride args
    post := fun args _ before after =>
      representation stride elementAt after.mem args [] ∧
      preservesOutside before after [headerRange args] }

def invalid (args : InsertArgs) : Prop := args.length.toNat < args.index.toNat

instance (args : InsertArgs) : Decidable (invalid args) :=
  inferInstanceAs (Decidable (_ < _))

def full (args : InsertArgs) : Bool := args.length == args.capacity

def resultRange (args : InsertArgs) : ByteRange := ⟨args.resultPointer.toNat, 12⟩

def pairResultLayout (args : InsertArgs) (stride : Nat) : Prop :=
  args.resultPointer ≠ 0 ∧ args.resultPointer.toNat % 4 = 0 ∧
  args.resultPointer.toNat + 12 ≤ 2 ^ 32 ∧
  (resultRange args).disjoint (headerRange args.toStorage) ∧
  (resultRange args).disjoint (backingRange stride args.toStorage)

def pairResultWrite (args : InsertArgs) : ByteRange :=
  ⟨args.resultPointer.toNat, if full args then 12 else 4⟩

def touched (stride : Nat) (args : InsertArgs) : ByteRange :=
  affected stride args.toInsertArgs

def regions (stride : Nat) (indirectResult : Bool) (args : InsertArgs) : List CallerRegion :=
  let length : CallerRegion := ⟨lengthRange args.toInsertArgs, true, false, false⟩
  let owned := [⟨backingRange stride args.toStorage, false, false, false⟩,
    ⟨headerRange args.toStorage, false, false, false⟩] ++
    (if indirectResult then [⟨resultRange args, false, false, false⟩] else [])
  if invalid args then length :: owned
  else
    let cap : CallerRegion := ⟨⟨args.header.toNat + 4, 4⟩, true, false, false⟩
    let resultWrites := if indirectResult then [⟨pairResultWrite args, false, true, false⟩] else []
    if full args then length :: cap :: (owned ++ resultWrites)
    else length :: cap :: (owned ++ resultWrites ++
      [⟨⟨args.header.toNat, 4⟩, true, false, false⟩,
       ⟨lengthRange args.toInsertArgs, false, true, false⟩,
       ⟨⟨args.data.toNat + stride * args.index.toNat,
         stride * (args.length.toNat - args.index.toNat)⟩, true, false, false⟩,
       ⟨touched stride args, false, true, false⟩])

def accessible (m : Machine) (region : CallerRegion) : Prop :=
  region.read = true ∨ region.write = true →
  ∀ address width, width ∈ [1, 4] → address % width = 0 →
    region.range.contains address width →
    ∃ map pma,
      Sail.readReg Register.pma_regions m = .ok map m ∧
      matching_pma map (.Physaddr (BitVec.ofNat 34 address)) width = some pma ∧
      (region.read = true → pma.attributes.readable = true) ∧
      (region.write = true → pma.attributes.writable = true)

def preservesCaller (stride : Nat) (indirectResult : Bool) (args : InsertArgs)
    (before after : Machine) (writes : List ByteRange) : Prop :=
  let caller := [headerRange args.toStorage, backingRange stride args.toStorage] ++
    (if indirectResult then [resultRange args] else [])
  ∀ address, (∃ range ∈ caller, range.contains address 1) →
    (∀ range ∈ writes, ¬ range.contains address 1) →
    after.mem[address]? = before.mem[address]?

def insertBehavior (stride trapAddress : Nat) (indirectResult : Bool)
    (elementAt : ByteMemory → Nat → Element → Prop)
    (abi : Machine → InsertArgs → Element → Prop)
    (resultValue : Machine → InsertArgs → Bool → Element → Prop) :
    OutcomeBehavior InsertArgs (InsertInput Element) where
  stackBudget := 128
  trapAddress := trapAddress
  domain input := input.elements.length ≤ input.capacity.toNat ∧ stride * input.capacity.toNat < 2 ^ 31
  regions := regions stride indirectResult
  bind m args input :=
    abi m args input.value ∧ args.index = input.index ∧ args.capacity = input.capacity ∧
    args.length.toNat = input.elements.length ∧
    representation stride elementAt m.mem args.toStorage input.elements ∧
    (indirectResult = true → pairResultLayout args stride) ∧
    ∀ region ∈ regions stride indirectResult args, accessible m region
  outcome _ input := if input.elements.length < input.index.toNat then .trapped else .returned
  post args input outcome before after :=
    match outcome with
    | .trapped => preservesCaller stride indirectResult args before after []
    | .returned =>
      let isFull := full args
      let resultWrites := if indirectResult then [pairResultWrite args] else []
      resultValue after args isFull input.value ∧
      if isFull then
        representation stride elementAt after.mem args.toStorage input.elements ∧
        preservesCaller stride indirectResult args before after resultWrites
      else
        representation stride elementAt after.mem args.toStorage
          (input.elements.take input.index.toNat ++ input.value :: input.elements.drop input.index.toNat) ∧
        preservesCaller stride indirectResult args before after
          (lengthRange args.toInsertArgs :: touched stride args :: resultWrites)

def u32Abi (m : Machine) (args : InsertArgs) (value : Word) : Prop :=
  m.regs.get? Register.x10 = some args.header ∧ m.regs.get? Register.x11 = some args.index ∧
  m.regs.get? Register.x12 = some value

def pairAbi (m : Machine) (args : InsertArgs) (value : Pair) : Prop :=
  m.regs.get? Register.x10 = some args.resultPointer ∧ m.regs.get? Register.x11 = some args.header ∧
  m.regs.get? Register.x12 = some args.index ∧ m.regs.get? Register.x13 = some value.key ∧
  m.regs.get? Register.x14 = some value.value

def u32Result (m : Machine) (_ : InsertArgs) (isFull : Bool) (value : Word) : Prop :=
  m.regs.get? Register.x10 = some (if isFull then 1 else 0) ∧
  (isFull = true → m.regs.get? Register.x11 = some value)

def pairResult (m : Machine) (args : InsertArgs) (isFull : Bool) (value : Pair) : Prop :=
  WordAt m.mem args.resultPointer.toNat (if isFull then 1 else 0) ∧
  (isFull = true → pairAt m.mem (args.resultPointer.toNat + 4) value)

end BoundedVec
