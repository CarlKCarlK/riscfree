import Riscfree.BoundedVec.Spec

namespace BoundedVec

open Riscfree.RV32 BorrowedRawVec

def firstInsertArgs (storage : Storage) (index resultPointer : Word) : InsertArgs :=
  ⟨⟨storage, 0, index⟩, resultPointer⟩

/-- A constructor postcondition supplies the empty representation and the
constructor domain supplies the capacity bound. The caller may prepare the
next call's registers, stack, and result slot while preserving the header. -/
theorem newToInsert {Element : Type} {stride trapAddress : Nat} {indirectResult : Bool}
    {elementAt : ByteMemory → Nat → Element → Prop}
    {abi : Machine → InsertArgs → Element → Prop}
    {resultValue : Machine → InsertArgs → Bool → Element → Prop}
    {constructorImage insertImage : ExecutableImage} {constructorStack insertStack : Nat}
    {storage : Storage} {capacity index resultPointer : Word} {value : Element}
    {constructorResume constructorSP insertResume insertSP : Word}
    {before after entry : Machine}
    (constructor : Admissible (newBehavior stride elementAt) constructorImage constructorStack
      storage capacity constructorResume constructorSP before)
    (initialized : (newBehavior stride elementAt).post storage capacity before after)
    (headerPreserved : ∀ byte, (headerRange storage).contains byte 1 →
      entry.mem[byte]? = after.mem[byte]?)
    (abiReady : abi entry (firstInsertArgs storage index resultPointer) value)
    (resultReady : indirectResult = true → pairResultLayout (firstInsertArgs storage index resultPointer) stride)
    (mapped : ∀ region ∈ regions stride indirectResult (firstInsertArgs storage index resultPointer),
      accessible entry region)
    (machineReady : MachineEntry insertImage insertResume insertSP insertStack
      (regions stride indirectResult (firstInsertArgs storage index resultPointer)) entry) :
    OutcomeAdmissible (insertBehavior stride trapAddress indirectResult elementAt abi resultValue)
      insertImage insertStack (firstInsertArgs storage index resultPointer)
      ⟨storage.capacity, [], index, value⟩ insertResume insertSP entry := by
  rcases constructor with ⟨size, ⟨originalBind, _⟩, _⟩
  obtain ⟨_, _, _, sameCapacity, _, _, _, _⟩ := originalBind
  have capped : stride * storage.capacity.toNat < 2 ^ 31 := sameCapacity.symm ▸ size
  obtain ⟨⟨layout, length, header, _⟩, endFits⟩ := initialized.1
  have headerAgrees (byte : Nat) (low : storage.header.toNat ≤ byte)
      (high : byte < storage.header.toNat + 12) : entry.mem[byte]? = after.mem[byte]? := by
    apply headerPreserved
    change 0 < 1 ∧ storage.header.toNat ≤ byte ∧ byte + 1 ≤ storage.header.toNat + 12
    exact ⟨by decide, low, by omega⟩
  obtain ⟨data, cap, len⟩ := header
  have newHeader : headerAt entry.mem storage (BitVec.ofNat 32 0) :=
    ⟨data.congr (fun byte low high => headerAgrees byte low (by omega)),
      cap.congr (fun byte low high => headerAgrees byte (by omega) (by omega)),
      len.congr (fun byte low high => headerAgrees byte (by omega) (by omega))⟩
  have initializedEntry : representation stride elementAt entry.mem storage [] :=
    ⟨⟨layout, length, newHeader, by intro slot item h; simp at h⟩, endFits⟩
  exact ⟨⟨Nat.zero_le _, capped⟩,
    ⟨abiReady, rfl, rfl, rfl, initializedEntry, resultReady, mapped⟩, machineReady⟩

end BoundedVec
