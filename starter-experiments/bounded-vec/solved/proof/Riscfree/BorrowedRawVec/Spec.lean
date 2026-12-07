import Riscfree.RV32.CallContract
import Riscfree.RV32.Store

namespace BorrowedRawVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

abbrev Word := BitVec 32

structure Pair where
  key : Word
  value : Word

def pairAt (memory : ByteMemory) (address : Nat) (pair : Pair) : Prop :=
  WordAt memory address pair.key ∧ WordAt memory (address + 4) pair.value

structure Storage where
  header : Word
  data : Word
  capacity : Word

structure InsertArgs extends Storage where
  length : Word
  index : Word

structure InsertInput (Element : Type) where
  capacity : Word
  elements : List Element
  index : Word
  value : Element

def headerRange (args : Storage) : ByteRange := ⟨args.header.toNat, 12⟩

def backingRange (stride : Nat) (args : Storage) : ByteRange :=
  ⟨args.data.toNat, stride * args.capacity.toNat⟩

def layout (stride : Nat) (args : Storage) : Prop :=
  args.header ≠ 0 ∧ args.header.toNat % 4 = 0 ∧ args.header.toNat + 12 ≤ 2 ^ 32 ∧
  args.data ≠ 0 ∧ args.data.toNat % 4 = 0 ∧ args.data.toNat + stride * args.capacity.toNat ≤ 2 ^ 32 ∧
  (headerRange args).disjoint (backingRange stride args)

def elementsAt (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (memory : ByteMemory) (args : Storage) (elements : List Element) : Prop :=
  ∀ slot value, elements[slot]? = some value →
    elementAt memory (args.data.toNat + stride * slot) value

def headerAt (memory : ByteMemory) (args : Storage) (length : Word) : Prop :=
  WordAt memory args.header.toNat args.data ∧
  WordAt memory (args.header.toNat + 4) args.capacity ∧
  WordAt memory (args.header.toNat + 8) length

/-- The handle and its initialized prefix represent an abstract sequence. -/
def represents (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (memory : ByteMemory) (args : Storage) (elements : List Element) : Prop :=
  layout stride args ∧ elements.length ≤ args.capacity.toNat ∧
  headerAt memory args (BitVec.ofNat 32 elements.length) ∧
  elementsAt stride elementAt memory args elements

def wordAccess (m : Machine) (address : Nat) (read write : Bool) : Prop :=
  ∃ map region,
    Sail.readReg Register.pma_regions m = .ok map m ∧
    matching_pma map (.Physaddr (BitVec.ofNat 34 address)) 4 = some region ∧
    (read = true → region.attributes.readable = true) ∧
    (write = true → region.attributes.writable = true)

def preservesOutside (before after : Machine) (ranges : List ByteRange) : Prop :=
  ∀ byte : Nat, (∀ range ∈ ranges, ¬ range.contains byte 1) →
    after.mem[byte]? = before.mem[byte]?

def newSpec (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop) :
    Behavior Storage Word where
  stackBudget := 64
  domain capacity := stride * capacity.toNat < 2 ^ 31
  regions args := [⟨headerRange args, false, true, false⟩, ⟨backingRange stride args, false, false, false⟩]
  bind m args capacity :=
    m.regs.get? Register.x10 = some args.header ∧
    m.regs.get? Register.x11 = some args.data ∧
    m.regs.get? Register.x12 = some capacity ∧
    args.capacity = capacity ∧ layout stride args ∧
    wordAccess m args.header.toNat false true ∧
    wordAccess m (args.header.toNat + 4) false true ∧
    wordAccess m (args.header.toNat + 8) false true
  post args _ before after :=
    represents stride elementAt after.mem args [] ∧
    preservesOutside before after [headerRange args]

def canInsert (length capacity index : Nat) : Prop :=
  index ≤ length ∧ length < capacity

instance (len cap idx : Nat) : Decidable (canInsert len cap idx) :=
  inferInstanceAs (Decidable (_ ∧ _))

def status (length capacity index : Nat) : Word :=
  if length < index then 2 else if length = capacity then 1 else 0

def lengthRange (args : InsertArgs) : ByteRange := ⟨args.header.toNat + 8, 4⟩

def affected (stride : Nat) (args : InsertArgs) : ByteRange :=
  ⟨args.data.toNat + stride * args.index.toNat,
    stride * (args.length.toNat + 1 - args.index.toNat)⟩

def insertRegions (stride : Nat) (args : InsertArgs) : List CallerRegion :=
  let len := ⟨lengthRange args, true, false, false⟩
  let cap := ⟨⟨args.header.toNat + 4, 4⟩, true, false, false⟩
  let storage := ⟨backingRange stride args.toStorage, false, false, false⟩
  if canInsert args.length.toNat args.capacity.toNat args.index.toNat then
    [len, cap, storage, ⟨⟨args.header.toNat, 4⟩, true, false, false⟩,
      ⟨lengthRange args, false, true, false⟩,
      ⟨⟨args.data.toNat + stride * args.index.toNat,
        stride * (args.length.toNat - args.index.toNat)⟩, true, false, false⟩,
      ⟨affected stride args, false, true, false⟩]
  else [len, cap, storage]

def insertSpec (stride : Nat) (readValue : Machine → Element → Prop)
    (elementAt : ByteMemory → Nat → Element → Prop) :
    Behavior InsertArgs (InsertInput Element) where
  stackBudget := 64
  domain input := input.elements.length ≤ input.capacity.toNat ∧ stride * input.capacity.toNat < 2 ^ 31
  regions := insertRegions stride
  bind m args input :=
    m.regs.get? Register.x10 = some args.header ∧
    m.regs.get? Register.x11 = some input.index ∧ readValue m input.value ∧
    args.index = input.index ∧ args.length.toNat = input.elements.length ∧ args.capacity = input.capacity ∧
    represents stride elementAt m.mem args.toStorage input.elements ∧
    wordAccess m (args.header.toNat + 8) true (decide
      (canInsert args.length.toNat args.capacity.toNat args.index.toNat)) ∧
    wordAccess m (args.header.toNat + 4) true false ∧
    (canInsert args.length.toNat args.capacity.toNat args.index.toNat →
      wordAccess m args.header.toNat true false ∧
      ∀ slot, args.index.toNat ≤ slot → slot ≤ args.length.toNat → ∀ word < stride / 4,
        wordAccess m (args.data.toNat + stride * slot + 4 * word)
          (decide (slot < args.length.toNat)) true)
  post args input before after :=
    let length := input.elements.length
    let capacity := input.capacity.toNat
    let index := input.index.toNat
    after.regs.get? Register.x10 = some (status length capacity index) ∧
    if canInsert length capacity index then
      represents stride elementAt after.mem args.toStorage
        (input.elements.take index ++ (input.value :: input.elements.drop index)) ∧
      preservesOutside before after [lengthRange args, affected stride args]
    else
      represents stride elementAt after.mem args.toStorage input.elements ∧
      preservesOutside before after []

end BorrowedRawVec
