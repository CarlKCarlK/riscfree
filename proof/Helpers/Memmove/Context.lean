import Helpers.Memmove.Body
import Riscfree.RV32.Entry

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Context.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def callerFrame (frame : Machine) (sp saved : Word) : Machine :=
  writeX (writeX frame 8 saved) 2 sp

theorem callerFrameRead (frame : Machine) (sp saved : Word) (key : Register)
    (notSP : key ≠ .x2) (notSaved : key ≠ .x8) :
    (callerFrame frame sp saved).regs.get? key = frame.regs.get? key :=
  (readUnchanged (writeX frame 8 saved) (writeKey := .x2) sp notSP.symm).trans
    (readUnchanged frame (writeKey := .x8) saved notSaved.symm)

theorem callerFrameSP (frame : Machine) (sp saved : Word) :
    (callerFrame frame sp saved).regs.get? Register.x2 = some sp :=
  writeReg_get_same _

theorem callerFrameSaved (frame : Machine) (sp saved : Word) :
    (callerFrame frame sp saved).regs.get? Register.x8 = some saved :=
  (readUnchanged (writeX frame 8 saved) (writeKey := .x2) sp (by decide)).trans
    (writeReg_get_same _)

theorem callerFrameSame (frame : Machine) (sp saved : Word)
    (spRead : frame.regs.get? Register.x2 = some sp)
    (savedRead : frame.regs.get? Register.x8 = some saved) :
    callerFrame frame sp saved = frame := by
  change write_reg_state (write_reg_state frame Register.x8 saved) Register.x2 sp = frame
  rw [writeSame _ _ _ savedRead, writeSame _ _ _ spRead]

private theorem sameRead {first second : Machine} {key : Register} {value : RegisterType key}
    (same : second.regs.get? key = first.regs.get? key)
    (read : Sail.readReg key first = .ok value first) :
    Sail.readReg key second = .ok value second :=
  readReg_succ.mpr (same.trans (readReg_succ.mp read))

theorem contextWithFrame {image : LinkedImage} {policy : AccessPolicy} {stop : Word}
    {frame : Machine} (ctx : WordContext image policy stop frame) (sp saved : Word) :
    WordContext image policy stop (callerFrame frame sp saved) where
  mode :=
    { ctx.mode.toMachineState.transfer (fun key notX _ _ =>
        callerFrameRead frame sp saved key (Ne.symm (notX 2)) (Ne.symm (notX 8))) with
      returnLow := ctx.mode.returnLow
      returnNext := ctx.mode.returnNext
      ra := sameRead (callerFrameRead frame sp saved _ (by decide) (by decide)) ctx.mode.ra }
  multiply := by
    obtain ⟨misa, read, ext⟩ := ctx.multiply
    exact ⟨misa, sameRead (callerFrameRead frame sp saved _ (by decide) (by decide)) read, ext⟩
  loaded := ctx.loaded.transfer (callerFrameRead frame sp saved _ (by decide) (by decide)) rfl
  decodeWords := ctx.decodeWords
  uncompressed := ctx.uncompressed
  stopOutside := ctx.stopOutside
  readable := by
    intro address allowed
    unfold WordPermission
    rw [callerFrameRead frame sp saved _ (by decide) (by decide)]
    exact ctx.readable address allowed
  writable := by
    intro address allowed
    unfold WordPermission
    rw [callerFrameRead frame sp saved _ (by decide) (by decide)]
    exact ctx.writable address allowed
  immutable := ctx.immutable

theorem copyWithSpill {base : Word} {policy : AccessPolicy} {frame : Machine}
    {src dst count : Nat} (copy : AlignedCopy base policy frame src dst count)
    (area : Nat) (sp saved : Word)
    (apart : ∀ i < count, src + i < area ∨ area + 4 ≤ src + i) :
    AlignedCopy base policy (callerFrame (setWord frame area saved) sp saved) src dst count where
  srcFits := copy.srcFits
  dstFits := copy.dstFits
  srcAligned := copy.srcAligned
  dstAligned := copy.dstAligned
  countAligned := copy.countAligned
  byteData := by
    intro i inside
    change ∃ value, (storeWord frame.mem area saved)[src + i]? = some value
    rw [storeWordOutside _ _ _ _ (apart i inside)]
    exact copy.byteData i inside
  wordData := by
    intro i aligned inside
    obtain ⟨value, data⟩ := copy.wordData i aligned inside
    refine ⟨value, data.congr fun byte low high => ?_⟩
    have sourceByte := apart (byte - src) (by omega)
    rw [show src + (byte - src) = byte by omega] at sourceByte
    exact storeWordOutside _ _ _ _ sourceByte
  byteAccess :=
    { copy.byteAccess with
      readable := by
        intro ptr low high
        unfold BytePermission
        rw [callerFrameRead (setWord frame area saved) sp saved _ (by decide) (by decide)]
        exact copy.byteAccess.readable ptr low high
      writable := by
        intro ptr low high
        unfold BytePermission
        rw [callerFrameRead (setWord frame area saved) sp saved _ (by decide) (by decide)]
        exact copy.byteAccess.writable ptr low high }
  readWord := copy.readWord
  writeWord := copy.writeWord

end Riscfree.Helpers.Memmove
