import Riscfree.RV32.CallerContext
import Riscfree.RV32.Instructions
import Riscfree.RV32.Compare
import Riscfree.RV32.LinkedCalls

/-!
# Snapshot execution for the BoundedVec insertion routines

`Regs` tracks the return address, the stack pointer, the temporaries, the
arguments and the saved registers the insertion routines use. Each wrapper
retires one listed instruction of a `WordContext` image and names the next
snapshot.
-/

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

abbrev Word := BitVec 32

def regsTracked : List (Fin 32) :=
  [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

@[ext] structure Regs where
  pc : Word
  value : Fin 32 → Word

instance : RegisterView Regs where
  tracked := regsTracked
  pc := Regs.pc
  value := Regs.value
  distinct := by decide
  nonzero := by decide

namespace Regs

/-- The value an instruction reads: zero for `x0`. -/
def get (s : Regs) (r : Fin 32) : Word := if r = 0 then 0 else s.value r

def put (s : Regs) (r : Fin 32) (v : Word) : Regs :=
  ⟨s.pc + 4, fun index => if index = r then v else s.value index⟩

def go (s : Regs) (pc : Word) : Regs := { s with pc }

@[simp] theorem put_pc (s : Regs) (r : Fin 32) (v : Word) : (s.put r v).pc = s.pc + 4 := rfl
@[simp] theorem put_value (s : Regs) (r : Fin 32) (v : Word) (index : Fin 32) :
    (s.put r v).value index = if index = r then v else s.value index := rfl
@[simp] theorem go_pc (s : Regs) (pc : Word) : (s.go pc).pc = pc := rfl
@[simp] theorem go_value (s : Regs) (pc : Word) : (s.go pc).value = s.value := rfl

theorem putWrites (s : Regs) (r : Fin 32) (v : Word) : Writes s (s.put r v) r v :=
  ⟨rfl, fun _ _ => rfl⟩

theorem goJumps (s : Regs) (pc : Word) : Jumps s (s.go pc) pc := ⟨rfl, fun _ _ => rfl⟩

theorem read (s : Regs) {base : Word} {frame : Machine} (r : Fin 32)
    (listed : r = 0 ∨ r ∈ regsTracked := by decide) :
    read_xreg r (sync base frame s) = .ok (s.get r) (sync base frame s) := by
  rcases listed with zero | member
  · subst zero
    rfl
  · have nonzero : r ≠ 0 := by
      intro same
      subst same
      exact absurd member (by decide)
    rw [get, if_neg nonzero]
    exact syncRead s member

theorem readFin (s : Regs) {base : Word} {frame : Machine} (r : regidx)
    (listed : regidx_to_fin r = 0 ∨ regidx_to_fin r ∈ regsTracked := by decide) :
    read_xreg (regidx_to_fin r) (sync base frame s) =
      .ok (s.get (regidx_to_fin r)) (sync base frame s) :=
  read s _ listed

end Regs

/-- The stack pointer of a snapshot lies in a range. -/
def SpIn (range : StackRange) (s : Regs) : Prop :=
  range.low ≤ (s.value 2).toNat ∧ (s.value 2).toNat ≤ range.high

theorem SpIn.within {range : StackRange} {s : Regs} (inside : SpIn range s) (base : Word)
    (frame : Machine) : range.spWithin (sync base frame s) :=
  ⟨s.value 2, (readXReg_succ (reg := 2)).mp (syncRead s (index := 2) (by decide)), inside.1, inside.2⟩

theorem SpIn.put {range : StackRange} {s : Regs} (inside : SpIn range s) (r : Fin 32) (v : Word)
    (notSp : r ≠ 2 := by decide) : SpIn range (s.put r v) := by
  simpa [SpIn, Regs.put_value, Ne.symm notSp] using inside

theorem SpIn.go {range : StackRange} {s : Regs} (inside : SpIn range s) (pc : Word) :
    SpIn range (s.go pc) := inside

/-- A register file with one register replaced. -/
def setv (value : Fin 32 → Word) (r : Fin 32) (v : Word) : Fin 32 → Word :=
  fun index => if index = r then v else value index

/-! ## Register indices -/

@[simp] theorem fin0 : regidx_to_fin (reg 0) = 0 := rfl
@[simp] theorem fin1 : regidx_to_fin (reg 1) = 1 := rfl
@[simp] theorem fin2 : regidx_to_fin (reg 2) = 2 := rfl
@[simp] theorem fin5 : regidx_to_fin (reg 5) = 5 := rfl
@[simp] theorem fin6 : regidx_to_fin (reg 6) = 6 := rfl
@[simp] theorem fin7 : regidx_to_fin (reg 7) = 7 := rfl
@[simp] theorem fin8 : regidx_to_fin (reg 8) = 8 := rfl
@[simp] theorem fin9 : regidx_to_fin (reg 9) = 9 := rfl
@[simp] theorem fin10 : regidx_to_fin (reg 10) = 10 := rfl
@[simp] theorem fin11 : regidx_to_fin (reg 11) = 11 := rfl
@[simp] theorem fin12 : regidx_to_fin (reg 12) = 12 := rfl
@[simp] theorem fin13 : regidx_to_fin (reg 13) = 13 := rfl
@[simp] theorem fin14 : regidx_to_fin (reg 14) = 14 := rfl
@[simp] theorem fin15 : regidx_to_fin (reg 15) = 15 := rfl
@[simp] theorem fin16 : regidx_to_fin (reg 16) = 16 := rfl
@[simp] theorem fin17 : regidx_to_fin (reg 17) = 17 := rfl
@[simp] theorem fin18 : regidx_to_fin (reg 18) = 18 := rfl
@[simp] theorem fin19 : regidx_to_fin (reg 19) = 19 := rfl
@[simp] theorem fin20 : regidx_to_fin (reg 20) = 20 := rfl
@[simp] theorem fin21 : regidx_to_fin (reg 21) = 21 := rfl
@[simp] theorem fin22 : regidx_to_fin (reg 22) = 22 := rfl
@[simp] theorem fin23 : regidx_to_fin (reg 23) = 23 := rfl

/-! ## One-step traces -/

namespace Run

variable {image : LinkedImage} {policy : AccessPolicy} {stop : Word} {frame : Machine}
  {range : StackRange}
variable (ctx : Riscfree.RV32.WordContext image policy stop frame)
include ctx

abbrev T (image : LinkedImage) (range : StackRange) (policy : AccessPolicy) (stop : Word) :=
  LinkedTrace [image] range policy stop 1

theorem addi {s : Regs} {imm : BitVec 12} {src dst : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .ITYPE (imm, src, dst, .ADDI))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (srcListed : regidx_to_fin src = 0 ∨ regidx_to_fin src ∈ regsTracked := by decide)
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst)
      (s.get (regidx_to_fin src) + imm.signExtend 32))) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst) (s.get (regidx_to_fin src) + imm.signExtend 32))) :=
  ctx.addi index op pc (s.readFin src srcListed) dstListed (s.putWrites _ _)
    (sp.within _ _) (spNext.within _ _)

theorem lw {s : Regs} {imm : BitVec 12} {src dst : regidx} {address : Nat} {value : Word}
    (index : Fin image.code.length)
    (op : image.code[index.val].2 = .LOAD (imm, src, dst, false, 4))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (location : (s.get (regidx_to_fin src) + imm.signExtend 32).toNat = address)
    (allowed : policy.read address 4)
    (data : WordAt frame.mem address value)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst) value))
    (srcListed : regidx_to_fin src = 0 ∨ regidx_to_fin src ∈ regsTracked := by decide)
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst) value)) := by
  subst location
  exact ctx.lw index op pc (s.readFin src srcListed) allowed data dstListed (s.putWrites _ _)
    (sp.within _ _) (spNext.within _ _)

theorem sw {s : Regs} {imm : BitVec 12} {src addr : regidx} {address : Nat} {value : Word}
    (index : Fin image.code.length)
    (op : image.code[index.val].2 = .STORE (imm, src, addr, 4))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (location : (s.get (regidx_to_fin addr) + imm.signExtend 32).toNat = address)
    (stored : s.get (regidx_to_fin src) = value)
    (allowed : policy.write address 4)
    (sp : SpIn range s)
    (srcListed : regidx_to_fin src = 0 ∨ regidx_to_fin src ∈ regsTracked := by decide)
    (addrListed : regidx_to_fin addr = 0 ∨ regidx_to_fin addr ∈ regsTracked := by decide) :
    T image range policy stop (sync image.base frame s)
      (sync image.base (setWord frame address value) (s.go (s.pc + 4))) := by
  subst location stored
  exact ctx.sw index op pc (s.readFin addr addrListed) (s.readFin src srcListed) allowed (s.goJumps _)
    (sp.within _ _) ((sp.go _).within _ _)

theorem sh {s : Regs} {imm : BitVec 12} {src addr : regidx} {address : Nat} {origin : Machine}
    (index : Fin image.code.length)
    (op : image.code[index.val].2 = .STORE (imm, src, addr, 2))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (location : (s.get (regidx_to_fin addr) + imm.signExtend 32).toNat = address)
    (allowed : policy.write address 2)
    (permission : AccessPermission origin address 2 true)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions)
    (sp : SpIn range s)
    (srcListed : regidx_to_fin src = 0 ∨ regidx_to_fin src ∈ regsTracked := by decide)
    (addrListed : regidx_to_fin addr = 0 ∨ regidx_to_fin addr ∈ regsTracked := by decide) :
    T image range policy stop (sync image.base frame s)
      (sync image.base (setHalf frame address ((s.get (regidx_to_fin src)).setWidth 16))
        (s.go (s.pc + 4))) := by
  subst location
  obtain ⟨aligned, _, regions, region, read, matched, writable⟩ := permission
  have physical : (s.get (regidx_to_fin addr) + imm.signExtend 32).setWidth 34 =
      BitVec.ofNat 34 (s.get (regidx_to_fin addr) + imm.signExtend 32).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Riscfree.RV32.WordContext.sh ctx index op pc (s.readFin addr addrListed) (s.readFin src srcListed)
    allowed (samePma.trans read) (physical ▸ matched) writable aligned (s.goJumps _)
    (sp.within _ _) ((sp.go _).within _ _)

theorem slli {s : Regs} {shift : BitVec 6} {src dst : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .SHIFTIOP (shift, src, dst, .SLLI))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (srcListed : regidx_to_fin src = 0 ∨ regidx_to_fin src ∈ regsTracked := by decide)
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst)
      (s.get (regidx_to_fin src) <<< (shift % 32)))) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst) (s.get (regidx_to_fin src) <<< (shift % 32)))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (Step.slli fetched decoded (s.readFin src srcListed) dstListed
    (s.putWrites _ _)) (sp.within _ _) (spNext.within _ _) (by rw [op]; rfl)

theorem add {s : Regs} {left right dst : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .RTYPE (right, left, dst, .ADD))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (leftListed : regidx_to_fin left = 0 ∨ regidx_to_fin left ∈ regsTracked := by decide)
    (rightListed : regidx_to_fin right = 0 ∨ regidx_to_fin right ∈ regsTracked := by decide)
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst)
      (s.get (regidx_to_fin left) + s.get (regidx_to_fin right)))) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst)
        (s.get (regidx_to_fin left) + s.get (regidx_to_fin right)))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (Step.add fetched decoded (s.readFin left leftListed)
    (s.readFin right rightListed) dstListed (s.putWrites _ _)) (sp.within _ _) (spNext.within _ _)
    (by rw [op]; rfl)

theorem sub {s : Regs} {left right dst : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .RTYPE (right, left, dst, .SUB))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (leftListed : regidx_to_fin left = 0 ∨ regidx_to_fin left ∈ regsTracked := by decide)
    (rightListed : regidx_to_fin right = 0 ∨ regidx_to_fin right ∈ regsTracked := by decide)
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst)
      (s.get (regidx_to_fin left) - s.get (regidx_to_fin right)))) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst)
        (s.get (regidx_to_fin left) - s.get (regidx_to_fin right)))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (Step.sub fetched decoded (s.readFin left leftListed)
    (s.readFin right rightListed) dstListed (s.putWrites _ _)) (sp.within _ _) (spNext.within _ _)
    (by rw [op]; rfl)

theorem lui {s : Regs} {imm : BitVec 20} {dst : regidx} {value : Word} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .UTYPE (imm, dst, .LUI))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (result : @Eq Word (imm ++ 0#12) value)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst) value))
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst) value)) := by
  have writes : Writes s (s.put (regidx_to_fin dst) value) (regidx_to_fin dst) (imm ++ 0#12) := by
    subst result; exact s.putWrites _ _
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (Step.lui fetched decoded dstListed writes)
    (sp.within _ _) (spNext.within _ _) (by rw [op]; rfl)

/-- `auipc` with its computed value: `result` is decided from the table's
immediate and the snapshot's literal PC. -/
theorem auipc {s : Regs} {imm : BitVec 20} {dst : regidx} {value : Word} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .UTYPE (imm, dst, .AUIPC))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (result : @Eq Word (image.base + BitVec.ofNat 32 (index.val * 4) + (imm ++ 0#12)) value)
    (sp : SpIn range s) (spNext : SpIn range (s.put (regidx_to_fin dst) value))
    (dstListed : regidx_to_fin dst ∈ regsTracked := by decide) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.put (regidx_to_fin dst) value)) := by
  have writes : Writes s (s.put (regidx_to_fin dst) value) (regidx_to_fin dst)
      (image.base + s.pc + (imm ++ 0#12)) := by
    rw [pc]; subst result; exact s.putWrites _ _
  exact ctx.auipc index op pc dstListed writes (sp.within _ _) (spNext.within _ _)

theorem bltu {s : Regs} {offset : BitVec 13} {left right : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .BTYPE (offset, right, left, .BLTU))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (aligned : (s.pc + offset.signExtend 32).toNat % 4 = 0)
    (leftListed : regidx_to_fin left = 0 ∨ regidx_to_fin left ∈ regsTracked := by decide)
    (rightListed : regidx_to_fin right = 0 ∨ regidx_to_fin right ∈ regsTracked := by decide)
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.go (if (s.get (regidx_to_fin left)).toNat <
        (s.get (regidx_to_fin right)).toNat then s.pc + offset.signExtend 32 else s.pc + 4))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (ctx.platform.bltu fetched decoded (s.readFin left leftListed)
    (s.readFin right rightListed) aligned (s.goJumps _)) (sp.within _ _) ((sp.go _).within _ _)
    (by rw [op]; rfl)

theorem bgeu {s : Regs} {offset : BitVec 13} {left right : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .BTYPE (offset, right, left, .BGEU))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (aligned : (s.pc + offset.signExtend 32).toNat % 4 = 0)
    (leftListed : regidx_to_fin left = 0 ∨ regidx_to_fin left ∈ regsTracked := by decide)
    (rightListed : regidx_to_fin right = 0 ∨ regidx_to_fin right ∈ regsTracked := by decide)
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.go (if (s.get (regidx_to_fin right)).toNat ≤
        (s.get (regidx_to_fin left)).toNat then s.pc + offset.signExtend 32 else s.pc + 4))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (ctx.platform.bgeu fetched decoded (s.readFin left leftListed)
    (s.readFin right rightListed) aligned (s.goJumps _)) (sp.within _ _) ((sp.go _).within _ _)
    (by rw [op]; rfl)

theorem bne {s : Regs} {offset : BitVec 13} {left right : regidx} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .BTYPE (offset, right, left, .BNE))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (aligned : (s.pc + offset.signExtend 32).toNat % 4 = 0)
    (leftListed : regidx_to_fin left = 0 ∨ regidx_to_fin left ∈ regsTracked := by decide)
    (rightListed : regidx_to_fin right = 0 ∨ regidx_to_fin right ∈ regsTracked := by decide)
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.go (if s.get (regidx_to_fin left) = s.get (regidx_to_fin right)
        then s.pc + 4 else s.pc + offset.signExtend 32))) := by
  obtain ⟨fetched, decoded⟩ := ctx.fetched s index pc
  rw [op] at decoded
  exact ctx.pureOne index pc (ctx.platform.bne fetched decoded (s.readFin left leftListed)
    (s.readFin right rightListed) aligned (s.goJumps _)) (sp.within _ _) ((sp.go _).within _ _)
    (by rw [op]; rfl)

theorem jal {s : Regs} {imm : BitVec 21} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .JAL (imm, .Regidx 0))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (aligned : (s.pc + imm.signExtend 32).toNat % 4 = 0)
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame (s.go (s.pc + imm.signExtend 32))) :=
  ctx.jump index op pc aligned (s.goJumps _) (sp.within _ _) ((sp.go _).within _ _)

/-- A call `jalr ra, imm(ra)` to `image.base + target`. -/
theorem call {s : Regs} {imm : BitVec 12} {target : Word} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .JALR (imm, .Regidx 1, .Regidx 1))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (halfword : BitVec.ofBool (s.value 1 + imm.signExtend 32)[1] = 0#1)
    (destination : image.base + target = 0xfffffffe#32 &&& (s.value 1 + imm.signExtend 32))
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s)
      (sync image.base frame ((s.put 1 (image.base + s.pc + 4)).go target)) := by
  have read : read_xreg (regidx_to_fin (.Regidx 1)) (sync image.base frame s) =
      .ok (s.value 1) (sync image.base frame s) := syncRead s (index := 1) (by decide)
  exact ctx.jalrLink index op pc read halfword destination (by decide) rfl
    (fun _ _ => rfl)
    (sp.within _ _) ((sp.put 1 _ |>.go _).within _ _)

theorem ret {s : Regs} {target : Word} (index : Fin image.code.length)
    (op : image.code[index.val].2 = .JALR (0, .Regidx 1, .Regidx 0))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (link : s.value 1 = image.base + target)
    (low : (image.base + target) &&& 0xfffffffe = image.base + target)
    (half : (image.base + target)[1] = false)
    (sp : SpIn range s) :
    T image range policy stop (sync image.base frame s) (sync image.base frame (s.go target)) :=
  ctx.retTrackedLocal index op pc (by decide) link low half (s.goJumps _) (sp.within _ _)
    ((sp.go _).within _ _)

end Run

/-! ## Entry snapshots -/

/-- The snapshot of a machine's tracked registers at a relative PC. -/
def capture (machine : Machine) (pc : Word) : Regs :=
  ⟨pc, fun index => match read_xreg index machine with
    | .ok word _ => word
    | .error .. => 0⟩

theorem captureValue {machine : Machine} {index : Fin 32} {word : Word}
    (loaded : read_xreg index machine = .ok word machine) : (capture machine pc).value index = word := by
  change (match read_xreg index machine with | .ok result _ => result | .error .. => 0) = word
  rw [loaded]

theorem readPresent {machine : Machine} (present : IntegerRegistersPresent machine) {index : Fin 32}
    (member : index ∈ regsTracked) : ∃ word, read_xreg index machine = .ok word machine := by
  have nonzero : index ≠ 0 := fun same => by subst same; exact absurd member (by decide)
  obtain ⟨word, stored⟩ := present index nonzero
  simp only [regsTracked, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨word, readXReg_succ.mpr stored⟩

/-- A machine at `base + pc` with every integer register present is its own
synchronization with its captured snapshot. -/
theorem syncCapture {base pc : Word} {machine : Machine} (present : IntegerRegistersPresent machine)
    (atPC : machine.regs.get? Register.PC = some (base + pc))
    (atNext : machine.regs.get? Register.nextPC = some (base + pc)) :
    sync base machine (capture machine pc) = machine := by
  apply syncSelf _ _ _ _ atPC atNext
  intro index member
  obtain ⟨word, loaded⟩ := readPresent present member
  rw [show RegisterView.value (capture machine pc) index = word from captureValue loaded]
  exact loaded

end Routines.BoundedVec
