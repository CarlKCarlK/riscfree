import Riscfree.RV32.Compose.Machine

/-!
# Preservation of integer register presence across verified calls

In Sail's sequential state model (`PreSail.SequentialState`), executing any
RV32IM instruction allowed by `StepAccess` only reads registers and writes
registers via `Sail.writeReg` (map insertion); it never erases a key from
`state.regs`.

This module proves once, without modifying `ABI.lean` or any specification,
that every `LinkedTrace` (whose data accesses have positive width, as for every
`callPolicy`) and therefore every `CallResult` of a `callPolicy` preserves
`IntegerRegistersPresent`. This lets a compiled caller chain two or more
separately verified `CorrectCall` certificates at `CallSite`s without reopening
any callee's machine-code proof.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- Every register key present in `first` remains present in `second`. -/
def RegsPresentSubset (first second : Machine) : Prop :=
  ∀ r, (first.regs.get? r).isSome → (second.regs.get? r).isSome

theorem RegsPresentSubset.refl (s : Machine) : RegsPresentSubset s s :=
  fun _ h => h

theorem RegsPresentSubset.trans {a b c : Machine}
    (ab : RegsPresentSubset a b) (bc : RegsPresentSubset b c) : RegsPresentSubset a c :=
  fun r h => bc r (ab r h)

theorem RegsPresentSubset.ofEqRegs {a b : Machine} (h : b.regs = a.regs) : RegsPresentSubset a b := by
  intro r hr
  rw [h]
  exact hr

theorem RegsPresentSubset.writeReg (s : Machine) (key : Register) (val : RegisterType key) :
    RegsPresentSubset s (write_reg_state s key val) := by
  intro r hr
  unfold write_reg_state
  by_cases eq : key = r
  · subst eq
    simp
  · simp [Std.ExtDHashMap.get?_insert, eq, hr]

theorem RegsPresentSubset.preservesIntegerRegisters {first second : Machine}
    (sub : RegsPresentSubset first second) (present : IntegerRegistersPresent first) :
    IntegerRegistersPresent second := by
  intro index nonzero
  obtain ⟨v, hv⟩ := present index nonzero
  have hs : (second.regs.get? (reg_of_fin index)).isSome := sub _ (by simp [hv])
  exact Option.isSome_iff_exists.mp hs

/-! ## Monadic closure helpers on `SailM` and `SailME` -/

private def PureSail {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s' = s

private def MonoRegs {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', m s = .ok a s' → RegsPresentSubset s s'

private def KeepsRegsMode {α : Type} (m : SailM α) : Prop :=
  ∀ s a s', MachineState s → m s = .ok a s' → s'.regs = s.regs

private theorem PureSail.monoRegs {α : Type} {m : SailM α} (h : PureSail m) : MonoRegs m := by
  intro s a s' ok
  rw [h s a s' ok]
  exact RegsPresentSubset.refl s

private theorem PureSail.keepsRegsMode {α : Type} {m : SailM α} (h : PureSail m) :
    KeepsRegsMode m := by
  intro s a s' _ ok
  rw [h s a s' ok]

private theorem pureSail_pure {α : Type} (a : α) : PureSail (pure a : SailM α) := by
  intro s a' s' h
  change EStateM.Result.ok a s = .ok a' s' at h
  injection h with _ hs
  exact hs.symm

private theorem pureSail_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : PureSail m) (hf : ∀ a, PureSail (f a)) : PureSail (m >>= f) := by
  intro s b s' h
  change EStateM.bind m f s = .ok b s' at h
  unfold EStateM.bind at h
  cases hm_res : m s with
  | error e s1 => rw [hm_res] at h; cases h
  | ok a s1 =>
    rw [hm_res] at h
    have h1 := hm s a s1 hm_res
    rw [h1] at h
    exact hf a s b s' h

private theorem monoRegs_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : MonoRegs m) (hf : ∀ a, MonoRegs (f a)) : MonoRegs (m >>= f) := by
  intro s b s' h
  change EStateM.bind m f s = .ok b s' at h
  unfold EStateM.bind at h
  cases hm_res : m s with
  | error e s1 => rw [hm_res] at h; cases h
  | ok a s1 =>
    rw [hm_res] at h
    exact (hm s a s1 hm_res).trans (hf a s1 b s' h)

private theorem keepsRegsMode_bind {α β : Type} {m : SailM α} {f : α → SailM β}
    (hm : KeepsRegsMode m) (hf : ∀ a, KeepsRegsMode (f a)) : KeepsRegsMode (m >>= f) := by
  intro s b s' mode h
  change EStateM.bind m f s = .ok b s' at h
  unfold EStateM.bind at h
  cases hm_res : m s with
  | error e s1 => rw [hm_res] at h; cases h
  | ok a s1 =>
    rw [hm_res] at h
    have hregs := hm s a s1 mode hm_res
    have mode1 : MachineState s1 := mode.transfer (fun key _ _ _ => by rw [hregs])
    exact (hf a s1 b s' mode1 h).trans hregs

private theorem pureSail_bind_pure {α β : Type} (a : α) {f : α → SailM β}
    (hf : PureSail (f a)) : PureSail ((pure a : SailM α) >>= f) :=
  fun s b s' h => hf s b s' h

private theorem monoRegs_sailMERun {α : Type} {m : SailME α α}
    (hm : MonoRegs (ExceptT.run m)) : MonoRegs (Sail.SailME.run m) := by
  intro s a s' h
  unfold Sail.SailME.run at h
  change EStateM.bind (ExceptT.run m) _ s = .ok a s' at h
  unfold EStateM.bind at h
  cases hr : ExceptT.run m s with
  | error e s1 => rw [hr] at h; cases h
  | ok r s1 =>
    rw [hr] at h
    cases r with
    | error e =>
      cases e with
      | inl e => simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
      | inr e =>
        dsimp only at h
        injection h with _ hs
        rw [← hs]
        exact hm s (Except.error (.inr e)) s1 hr
    | ok v =>
      dsimp only at h
      injection h with _ hs
      rw [← hs]
      exact hm s (Except.ok v) s1 hr

private theorem monoRegs_exceptPure {ε α : Type} (a : α) :
    MonoRegs (ExceptT.run (pure a : SailME ε α)) := by
  intro s r s' h
  injection h with _ hs; rw [← hs]
  exact RegsPresentSubset.refl s

private theorem monoRegs_exceptLift {ε α : Type} {m : SailM α} (hm : MonoRegs m) :
    MonoRegs (ExceptT.run (liftM m : SailME ε α)) := by
  intro s a s' h
  change EStateM.bind m (fun x => EStateM.pure (Except.ok x)) s = .ok a s' at h
  unfold EStateM.bind at h
  cases hr : m s with
  | error e s1 => rw [hr] at h; cases h
  | ok v s1 =>
    rw [hr] at h
    dsimp only [EStateM.pure] at h
    injection h with _ hs; rw [← hs]
    exact hm s v s1 hr

private theorem monoRegs_exceptBind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : MonoRegs (ExceptT.run m)) (hf : ∀ a, MonoRegs (ExceptT.run (f a))) :
    MonoRegs (ExceptT.run (m >>= f)) := by
  refine monoRegs_bind hm fun res => ?_
  cases res with
  | error e =>
    intro s r s' h
    injection h with _ hs; rw [← hs]
    exact RegsPresentSubset.refl s
  | ok a => exact hf a

private theorem keepsRegsMode_sailMERun {α : Type} {m : SailME α α}
    (hm : KeepsRegsMode (ExceptT.run m)) : KeepsRegsMode (Sail.SailME.run m) := by
  intro s a s' mode h
  unfold Sail.SailME.run at h
  change EStateM.bind (ExceptT.run m) _ s = .ok a s' at h
  unfold EStateM.bind at h
  cases hr : ExceptT.run m s with
  | error e s1 => rw [hr] at h; cases h
  | ok r s1 =>
    rw [hr] at h
    cases r with
    | error e =>
      cases e with
      | inl e => simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
      | inr e =>
        dsimp only at h
        injection h with _ hs
        rw [← hs]
        exact hm s (Except.error (.inr e)) s1 mode hr
    | ok v =>
      dsimp only at h
      injection h with _ hs
      rw [← hs]
      exact hm s (Except.ok v) s1 mode hr

private theorem keepsRegsMode_exceptPure {ε α : Type} (a : α) :
    KeepsRegsMode (ExceptT.run (pure a : SailME ε α)) := by
  intro s r s' _ h
  injection h with _ hs; rw [← hs]

private theorem keepsRegsMode_exceptThrow {ε α : Type} (e : ε) :
    KeepsRegsMode (ExceptT.run (Sail.SailME.throw e : SailME ε α)) := by
  intro s r s' _ h
  injection h with _ hs; rw [← hs]

private theorem keepsRegsMode_exceptLift {ε α : Type} {m : SailM α} (hm : KeepsRegsMode m) :
    KeepsRegsMode (ExceptT.run (liftM m : SailME ε α)) := by
  intro s a s' mode h
  change EStateM.bind m (fun x => EStateM.pure (Except.ok x)) s = .ok a s' at h
  unfold EStateM.bind at h
  cases hr : m s with
  | error e s1 => rw [hr] at h; cases h
  | ok v s1 =>
    rw [hr] at h
    dsimp only [EStateM.pure] at h
    injection h with _ hs; rw [← hs]
    exact hm s v s1 mode hr

private theorem keepsRegsMode_exceptBind {ε α β : Type} {m : SailME ε α} {f : α → SailME ε β}
    (hm : KeepsRegsMode (ExceptT.run m)) (hf : ∀ a, KeepsRegsMode (ExceptT.run (f a))) :
    KeepsRegsMode (ExceptT.run (m >>= f)) := by
  refine keepsRegsMode_bind hm fun res => ?_
  cases res with
  | error e =>
    intro s r s' _ h
    injection h with _ hs; rw [← hs]
  | ok a => exact hf a

private theorem keepsRegsMode_untilFuelM {ε σ : Type} (fuel : Nat)
    (cond : σ → SailME ε Bool) (init : σ) (body : σ → SailME ε σ)
    (hCond : ∀ x, KeepsRegsMode (ExceptT.run (cond x)))
    (hBody : ∀ x, KeepsRegsMode (ExceptT.run (body x))) :
    KeepsRegsMode (ExceptT.run (untilFuelM (fuel := fuel) cond init body)) := by
  induction fuel generalizing init with
  | zero =>
    change KeepsRegsMode (ExceptT.run (pure init : SailME ε σ))
    exact keepsRegsMode_exceptPure init
  | succ k ih =>
    unfold untilFuelM
    refine keepsRegsMode_exceptBind (hBody init) fun next => ?_
    refine keepsRegsMode_exceptBind (hCond next) fun done => ?_
    cases done
    · exact ih next
    · exact keepsRegsMode_exceptPure next

private theorem pureSail_readReg (r : Register) : PureSail (Sail.readReg r) := by
  intro s a s' h
  unfold Sail.readReg PreSail.readReg at h
  cases hget : s.regs.get? r with
  | none => simp [hget] at h
  | some v => simp [hget] at h; exact h.2.symm

private theorem monoRegs_writeReg (r : Register) (v : RegisterType r) :
    MonoRegs (Sail.writeReg r v) := by
  intro s a s' h
  unfold Sail.writeReg PreSail.writeReg at h
  simp [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  rcases h with ⟨_, rfl⟩
  exact RegsPresentSubset.writeReg s r v

private theorem pureSail_assert (p : Bool) (msg : String) : PureSail (Sail.assert p msg) := by
  intro s a s' h
  unfold Sail.assert PreSail.assert at h
  cases p
  · simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  · change EStateM.Result.ok () s = .ok a s' at h
    injection h with _ hs
    exact hs.symm

private theorem pureSail_rX (idx : regidx) : PureSail (rX_bits idx) := by
  cases idx with
  | Regidx b =>
    rcases b with ⟨⟨val, lt⟩⟩
    have hlt : val < 32 := lt
    unfold rX_bits rX
    interval_cases val
    · exact pureSail_bind (pureSail_pure _) fun _ => pureSail_pure _
    all_goals exact pureSail_bind (pureSail_readReg _) fun _ => pureSail_pure _

private theorem monoRegs_wX (idx : regidx) (v : BitVec 32) : MonoRegs (wX_bits idx v) := by
  cases idx with
  | Regidx b =>
    rcases b with ⟨⟨val, lt⟩⟩
    have hlt : val < 32 := lt
    unfold wX_bits wX
    interval_cases val
    · exact (pureSail_pure _).monoRegs
    all_goals exact monoRegs_writeReg _ _

private theorem pureSail_getArchPC : PureSail (get_arch_pc ()) :=
  pureSail_readReg Register.PC

private theorem pureSail_getNextPC : PureSail (get_next_pc ()) :=
  pureSail_readReg Register.nextPC

private theorem monoRegs_setNextPC (v : BitVec 32) : MonoRegs (set_next_pc v) :=
  monoRegs_writeReg Register.nextPC v

private theorem pureSail_currentlyEnabled_C : PureSail (currentlyEnabled .Ext_C) := by
  unfold currentlyEnabled
  exact pureSail_bind (pureSail_readReg Register.misa) fun _ => pureSail_pure _

private theorem pureSail_currentlyEnabled_Zca : PureSail (currentlyEnabled .Ext_Zca) := by
  unfold currentlyEnabled
  exact pureSail_bind pureSail_currentlyEnabled_C fun _ => pureSail_pure _

private theorem pureSail_currentlyEnabled_Zicfilp_mode :
    KeepsRegsMode (currentlyEnabled .Ext_Zicfilp) := by
  intro s a s' mode h
  unfold currentlyEnabled at h
  have priv := mode.privilege
  have lp := mode.landingPad
  simp only [pure, EStateM.pure, bind, EStateM.bind, currentlyEnabled, hartSupports,
    priv, lp] at h
  injection h with _ hs
  rw [hs]

private theorem monoRegs_updateElp_mode (rs1 : regidx) :
    ∀ s a s', MachineState s → update_elp_state rs1 s = .ok a s' → RegsPresentSubset s s' := by
  intro s a s' mode h
  unfold update_elp_state at h
  change EStateM.bind (currentlyEnabled .Ext_Zicfilp) _ s = .ok a s' at h
  unfold EStateM.bind at h
  cases hc : currentlyEnabled .Ext_Zicfilp s with
  | error e s1 => rw [hc] at h; cases h
  | ok b s1 =>
    rw [hc] at h
    have hregs := pureSail_currentlyEnabled_Zicfilp_mode s b s1 mode hc
    have hSub : RegsPresentSubset s s1 := RegsPresentSubset.ofEqRegs hregs
    cases b
    · exact hSub.trans ((pureSail_pure _).monoRegs s1 a s' h)
    · exact hSub.trans (monoRegs_writeReg Register.elp _ s1 a s' h)

private theorem keepsRegsMode_bind_pure {α β : Type} (a : α) {f : α → SailM β}
    (hf : KeepsRegsMode (f a)) : KeepsRegsMode ((pure a : SailM α) >>= f) :=
  fun s b s' mode h => hf s b s' mode h

private theorem monoRegs_jumpTo (target : BitVec 32) : MonoRegs (jump_to target) := by
  unfold jump_to
  apply monoRegs_sailMERun
  refine monoRegs_exceptBind ?_ fun _ => ?_
  · exact monoRegs_exceptPure ()
  · refine monoRegs_exceptBind (monoRegs_exceptLift (pureSail_assert _ _).monoRegs) fun _ => ?_
    refine monoRegs_exceptBind (monoRegs_exceptLift pureSail_currentlyEnabled_Zca.monoRegs) fun b => ?_
    split
    · exact monoRegs_exceptPure _
    · refine monoRegs_exceptBind (monoRegs_exceptLift (monoRegs_setNextPC target)) fun _ => ?_
      exact monoRegs_exceptPure _

/-! ## Pure/non-memory RV32IM instructions -/

private theorem monoRegs_UTYPE (imm : BitVec 20) (rd : regidx) (op : uop) :
    MonoRegs (execute_UTYPE imm rd op) := by
  unfold execute_UTYPE
  refine monoRegs_bind ?_ fun v => monoRegs_bind (monoRegs_wX rd v) fun _ => (pureSail_pure _).monoRegs
  cases op
  · exact (pureSail_pure _).monoRegs
  · exact (pureSail_bind pureSail_getArchPC fun _ => pureSail_pure _).monoRegs

private theorem monoRegs_ITYPE (imm : BitVec 12) (rs1 rd : regidx) (op : iop) :
    MonoRegs (execute_ITYPE imm rs1 rd op) := by
  unfold execute_ITYPE
  refine monoRegs_bind ?_ fun v => monoRegs_bind (monoRegs_wX rd v) fun _ => (pureSail_pure _).monoRegs
  cases op <;> exact (pureSail_bind (pureSail_rX rs1) fun _ => pureSail_pure _).monoRegs

private theorem monoRegs_RTYPE (rs2 rs1 rd : regidx) (op : rop) :
    MonoRegs (execute_RTYPE rs2 rs1 rd op) := by
  unfold execute_RTYPE
  refine monoRegs_bind ?_ fun v => monoRegs_bind (monoRegs_wX rd v) fun _ => (pureSail_pure _).monoRegs
  cases op <;>
    exact (pureSail_bind (pureSail_rX rs1) fun _ =>
      pureSail_bind (pureSail_rX rs2) fun _ => pureSail_pure _).monoRegs

private theorem monoRegs_SHIFTIOP (shamt : BitVec 6) (rs1 rd : regidx) (op : sop) :
    MonoRegs (execute_SHIFTIOP shamt rs1 rd op) := by
  unfold execute_SHIFTIOP
  refine monoRegs_bind ?_ fun v => monoRegs_bind (monoRegs_wX rd v) fun _ => (pureSail_pure _).monoRegs
  cases op <;> exact (pureSail_bind (pureSail_rX rs1) fun _ => pureSail_pure _).monoRegs

private theorem monoRegs_MUL (rs2 rs1 rd : regidx) (op : mul_op) :
    MonoRegs (execute_MUL rs2 rs1 rd op) := by
  unfold execute_MUL
  refine monoRegs_bind (pureSail_rX rs1).monoRegs fun _ => ?_
  refine monoRegs_bind (pureSail_rX rs2).monoRegs fun _ => ?_
  refine monoRegs_bind (monoRegs_wX rd _) fun _ => (pureSail_pure _).monoRegs

private theorem monoRegs_DIV (rs2 rs1 rd : regidx) (u : Bool) :
    MonoRegs (execute_DIV rs2 rs1 rd u) := by
  unfold execute_DIV
  refine monoRegs_bind (pureSail_rX rs1).monoRegs fun _ => ?_
  refine monoRegs_bind (pureSail_rX rs2).monoRegs fun _ => ?_
  refine monoRegs_bind (monoRegs_wX rd _) fun _ => (pureSail_pure _).monoRegs

private theorem monoRegs_REM (rs2 rs1 rd : regidx) (u : Bool) :
    MonoRegs (execute_REM rs2 rs1 rd u) := by
  unfold execute_REM
  refine monoRegs_bind (pureSail_rX rs1).monoRegs fun _ => ?_
  refine monoRegs_bind (pureSail_rX rs2).monoRegs fun _ => ?_
  refine monoRegs_bind (monoRegs_wX rd _) fun _ => (pureSail_pure _).monoRegs

private theorem monoRegs_BTYPE (imm : BitVec 13) (rs2 rs1 : regidx) (op : bop) :
    MonoRegs (execute_BTYPE imm rs2 rs1 op) := by
  unfold execute_BTYPE
  refine monoRegs_bind ?_ fun taken => ?_
  · cases op <;>
      exact (pureSail_bind (pureSail_rX rs1) fun _ =>
        pureSail_bind (pureSail_rX rs2) fun _ => pureSail_pure _).monoRegs
  · cases taken
    · exact (pureSail_pure _).monoRegs
    · exact monoRegs_bind (pureSail_readReg Register.PC).monoRegs fun _ => monoRegs_jumpTo _

private theorem monoRegs_JAL (imm : BitVec 21) (rd : regidx) :
    MonoRegs (execute_JAL imm rd) := by
  unfold execute_JAL
  refine monoRegs_bind pureSail_getNextPC.monoRegs fun link => ?_
  refine monoRegs_bind (pureSail_readReg Register.PC).monoRegs fun pc => ?_
  refine monoRegs_bind (monoRegs_jumpTo (pc + sign_extend (m := 32) imm)) fun res => ?_
  cases res with
  | Retire_Success _ =>
    exact monoRegs_bind (monoRegs_wX rd link) fun _ => (pureSail_pure _).monoRegs
  | _ => exact (pureSail_pure _).monoRegs

private theorem monoRegs_JALR_mode (imm : BitVec 12) (rs1 rd : regidx) :
    ∀ s a s', MachineState s → execute_JALR imm rs1 rd s = .ok a s' → RegsPresentSubset s s' := by
  intro s a s' mode h
  unfold execute_JALR at h
  change EStateM.bind (update_elp_state rs1) _ s = .ok a s' at h
  unfold EStateM.bind at h
  cases he : update_elp_state rs1 s with
  | error e s1 => rw [he] at h; cases h
  | ok u s1 =>
    rw [he] at h
    have h1 := monoRegs_updateElp_mode rs1 s u s1 mode he
    have hRest : MonoRegs (do
        let link_address ← do (get_next_pc ())
        let target ← do (pure ((← (rX_bits rs1)) + (sign_extend (m := 32) imm)))
        match (← (jump_to (Sail.BitVec.update target 0 0#1))) with
        | .Retire_Success () => do
          (wX_bits rd link_address)
          (pure (ExecutionResult.Retire_Success ()))
        | failure => (pure failure)) := by
      refine monoRegs_bind pureSail_getNextPC.monoRegs fun link => ?_
      refine monoRegs_bind (pureSail_rX rs1).monoRegs fun r1 => ?_
      refine monoRegs_bind (pureSail_pure _).monoRegs fun target => ?_
      refine monoRegs_bind (monoRegs_jumpTo (Sail.BitVec.update target 0 0#1)) fun res => ?_
      cases res with
      | Retire_Success _ =>
        exact monoRegs_bind (monoRegs_wX rd link) fun _ => (pureSail_pure _).monoRegs
      | _ => exact (pureSail_pure _).monoRegs
    exact h1.trans (hRest s1 a s' h)

/-! ## Memory instructions under `MachineState` -/

private theorem pureSail_pmaCheck_data (paddr : physaddr) (width : Nat)
    (access : MemoryAccessType mem_payload)
    (isData : (∃ p, access = .Load p) ∨ (∃ p, access = .Store p)) (res_or_con : Bool) :
    PureSail (pmaCheck paddr width access res_or_con) := by
  unfold pmaCheck
  refine pureSail_bind (pureSail_readReg Register.pma_regions) fun regions => ?_
  cases matching_pma regions paddr width with
  | none => exact pureSail_pure _
  | some reg =>
    rcases reg with ⟨base, size, attributes, inc⟩
    rcases isData with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      cases hmf : attributes.misaligned_fault <;> simp only [hmf]
    all_goals
      try (by_cases hMis : (LeanRV32D.Functions.not (is_aligned_paddr paddr width)) = true <;>
        simp only [hMis, Bool.false_eq_true, ↓reduceIte])
      all_goals
        first
        | exact pureSail_pure _
        | (refine pureSail_bind (pureSail_bind (pureSail_assert _ _) fun _ => pureSail_pure _) fun b => ?_
           cases b <;> exact pureSail_pure _)
        | (refine pureSail_bind (pureSail_pure _) fun b => ?_
           cases b <;> exact pureSail_pure _)

private theorem pureSail_physAccessCheck_data (access : MemoryAccessType mem_payload)
    (isData : (∃ p, access = .Load p) ∨ (∃ p, access = .Store p))
    (priv : Privilege) (paddr : physaddr) (width : Nat) (res_or_con : Bool) :
    PureSail (phys_access_check access priv paddr width res_or_con) := by
  unfold phys_access_check
  have hPmp : pmpCheck paddr width access priv = pure none := by
    simp [pmpCheck, sys_pmp_count]
    rfl
  rw [hPmp]
  refine pureSail_bind_pure none ?_
  refine pureSail_bind (pureSail_pmaCheck_data paddr width access isData res_or_con) fun pmaErr => ?_
  cases pmaErr <;> exact pureSail_pure _

private theorem pureSail_readByte (addr : Nat) : PureSail (PreSail.readByte addr) := by
  intro s a s' h
  unfold PreSail.readByte at h
  simp only [get, bind, EStateM.bind] at h
  cases hget : s.mem[addr]? with
  | none =>
    simp [hget, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h
  | some v =>
    simp [hget, pure, EStateM.pure] at h
    exact h.2.symm

private theorem pureSail_readBytes (size addr : Nat) : PureSail (PreSail.readBytes size addr) := by
  induction size generalizing addr with
  | zero => exact pureSail_pure _
  | succ n ih =>
    unfold PreSail.readBytes
    cases n with
    | zero => exact pureSail_bind (pureSail_readByte addr) fun _ => pureSail_pure _
    | succ k =>
      exact pureSail_bind (pureSail_readByte addr) fun _ =>
        pureSail_bind (ih (addr + 1)) fun _ => pureSail_pure _

private theorem pureSail_readRam (paddr : physaddr) (width : Nat) (rm : Bool) :
    PureSail (read_ram read_kind.Read_plain paddr width rm) := by
  cases paddr with
  | Physaddr addr =>
    unfold read_ram
    refine pureSail_bind ?_ fun req => ?_
    · refine pureSail_bind (pureSail_pure _) fun _ => pureSail_pure _
    · refine pureSail_bind ?_ fun res => ?_
      · unfold Sail.ConcurrencyInterfaceV1.sail_mem_read PreSail.ConcurrencyInterfaceV1.sail_mem_read
        exact pureSail_bind (pureSail_readBytes width req.pa.toNat) fun _ => pureSail_pure _
      · cases res with
        | Ok v => exact pureSail_pure _
        | Err _ =>
          intro s a s' h
          simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h

private theorem keepsRegsMode_writeByte (addr : Nat) (v : BitVec 8) :
    KeepsRegsMode (PreSail.writeByte addr v) := by
  intro s a s' _ h
  unfold PreSail.writeByte at h
  simp [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  rcases h with ⟨_, rfl⟩
  rfl

private theorem keepsRegsMode_forM_writeByte (l : List (Nat × BitVec 8)) :
    KeepsRegsMode (List.forM l fun (a, v) => PreSail.writeByte a v) := by
  induction l with
  | nil => exact (pureSail_pure ()).keepsRegsMode
  | cons hd tl ih =>
    exact keepsRegsMode_bind (keepsRegsMode_writeByte hd.1 hd.2) fun _ => ih

private theorem keepsRegsMode_writeBytes {n : Nat} (addr : Nat) (v : BitVec (8 * n)) :
    KeepsRegsMode (PreSail.writeBytes addr v) := by
  unfold PreSail.writeBytes
  exact keepsRegsMode_bind (keepsRegsMode_forM_writeByte _) fun _ => (pureSail_pure true).keepsRegsMode

private theorem keepsRegsMode_writeRam (paddr : physaddr) (width : Nat)
    (data : BitVec (8 * width)) (meta' : Unit) :
    KeepsRegsMode (write_ram write_kind.Write_plain paddr width data meta') := by
  cases paddr with
  | Physaddr addr =>
    unfold write_ram
    refine keepsRegsMode_bind ?_ fun req => ?_
    · refine keepsRegsMode_bind (pureSail_pure _).keepsRegsMode fun _ => (pureSail_pure _).keepsRegsMode
    · refine keepsRegsMode_bind ?_ fun res => ?_
      · unfold Sail.ConcurrencyInterfaceV1.sail_mem_write PreSail.ConcurrencyInterfaceV1.sail_mem_write
        cases req.value with
        | none => exact (pureSail_pure _).keepsRegsMode
        | some v => exact keepsRegsMode_bind (keepsRegsMode_writeBytes req.pa.toNat v) fun _ =>
            (pureSail_pure _).keepsRegsMode
      · cases res <;> exact (pureSail_pure _).keepsRegsMode

private theorem withinMmioReadable_false {paddr : physaddr} {width : Nat} {s : Machine}
    (pos : 0 < width) (mode : MachineState s) :
    within_mmio_readable paddr width s = .ok false s := by
  cases paddr with
  | Physaddr addr =>
    have hNonMmio : ¬ (addr.toNat : Int) + (width : Int) ≤ 0 := by omega
    have htif : Sail.readReg Register.htif_tohost_base s = .ok none s := mode.htif
    simp [within_mmio_readable, get_config_rvfi, within_clint, plat_clint_base, plat_clint_size,
      within_htif_readable, within_htif_writable, htif, hNonMmio, Sail.BitVec.toNatInt]

private theorem withinMmioWritable_false {paddr : physaddr} {width : Nat} {s : Machine}
    (pos : 0 < width) (mode : MachineState s) :
    within_mmio_writable paddr width s = .ok false s := by
  cases paddr with
  | Physaddr addr =>
    have hNonMmio : ¬ (addr.toNat : Int) + (width : Int) ≤ 0 := by omega
    have htif : Sail.readReg Register.htif_tohost_base s = .ok none s := mode.htif
    simp [within_mmio_writable, get_config_rvfi, within_clint, plat_clint_base, plat_clint_size,
      within_htif_writable, htif, hNonMmio, Sail.BitVec.toNatInt]

private theorem translateAddr_machine {vaddr : virtaddr} {access : MemoryAccessType mem_payload}
    {s : Machine} (mode : MachineState s) :
    translateAddr vaddr access s =
      .ok (.Ok (.Physaddr ((bits_of_virtaddr vaddr).setWidth 34), ())) s := by
  cases vaddr with
  | Virtaddr addr =>
    obtain ⟨status, mstatusRead, mprv⟩ := mode.status
    have priv := mode.privilege
    have machineEq : (Privilege.Machine == Privilege.Machine) = true := rfl
    cases access <;>
      simp [translateAddr, priv, mstatusRead, mprv, effectivePrivilege, translationMode,
        init_ext_ptw, machineEq, bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend]

private theorem keepsRegsMode_translateAddr (vaddr : virtaddr) (access : MemoryAccessType mem_payload) :
    KeepsRegsMode (translateAddr vaddr access) := by
  intro s a s' mode h
  rw [translateAddr_machine mode] at h
  injection h with _ hs
  rw [hs]

private theorem pureSail_effectivePrivilege (access : MemoryAccessType mem_payload)
    (m : BitVec 64) (priv : Privilege) : PureSail (effectivePrivilege access m priv) := by
  unfold effectivePrivilege
  split
  · rcases _get_Mstatus_MPP m with ⟨⟨val, lt⟩⟩
    have hlt : val < 4 := lt
    interval_cases val
    · exact pureSail_pure _
    · exact pureSail_pure _
    · intro s a s' h; simp [privLevel_bits_forwards, internal_error, throw, throwThe] at h
    · exact pureSail_pure _
  · exact pureSail_pure _

private theorem keepsRegsMode_checkedMemRead (priv : Privilege) (paddr : physaddr)
    {width : Nat} (pos : 0 < width) :
    KeepsRegsMode (checked_mem_read (.Load .Data) priv paddr width false false false false) := by
  unfold checked_mem_read
  refine keepsRegsMode_bind (pureSail_physAccessCheck_data (.Load .Data) (Or.inl ⟨.Data, rfl⟩)
    priv paddr width false).keepsRegsMode fun pRes => ?_
  cases pRes with
  | some e => exact (pureSail_pure _).keepsRegsMode
  | none =>
    intro s a s' mode h
    have hmm := withinMmioReadable_false (paddr := paddr) pos mode
    change EStateM.bind (within_mmio_readable paddr width) _ s = .ok a s' at h
    unfold EStateM.bind at h
    rw [hmm] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hRest : PureSail (do
        let rk ← do (read_kind_of_flags false false false)
        pure (Sail.Ok (← read_ram rk paddr width false) : Sail.Result _ ExceptionType)) := by
      have hRk : read_kind_of_flags false false false = pure read_kind.Read_plain := rfl
      rw [hRk]
      exact pureSail_bind_pure read_kind.Read_plain
        (pureSail_bind (pureSail_readRam paddr width false) fun _ => pureSail_pure _)
    rw [hRest s a s' h]

private theorem keepsRegsMode_memRead (paddr : physaddr) {width : Nat} (pos : 0 < width) :
    KeepsRegsMode (mem_read (.Load .Data) paddr width false false false) := by
  unfold mem_read mem_read_priv mem_read_priv_meta
  refine keepsRegsMode_bind (pureSail_readReg Register.mstatus).keepsRegsMode fun m => ?_
  refine keepsRegsMode_bind (pureSail_readReg Register.cur_privilege).keepsRegsMode fun priv => ?_
  refine keepsRegsMode_bind (pureSail_effectivePrivilege (.Load .Data) m priv).keepsRegsMode fun ep => ?_
  refine keepsRegsMode_bind ?_ fun _ => (pureSail_pure _).keepsRegsMode
  refine keepsRegsMode_bind ?_ fun _ => (pureSail_pure _).keepsRegsMode
  exact keepsRegsMode_checkedMemRead ep paddr pos

private theorem keepsRegsMode_memWriteEA (paddr : physaddr) (width : Nat) :
    KeepsRegsMode (mem_write_ea paddr width false false false) := by
  unfold mem_write_ea
  simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, write_kind_of_flags]
  exact (pureSail_pure _).keepsRegsMode

private theorem keepsRegsMode_checkedMemWrite (priv : Privilege) (paddr : physaddr)
    {width : Nat} (pos : 0 < width) (val : BitVec (8 * width)) :
    KeepsRegsMode (checked_mem_write paddr width val (.Store default_write_acc) priv default_meta false false false) := by
  unfold checked_mem_write
  refine keepsRegsMode_bind (pureSail_physAccessCheck_data (.Store default_write_acc)
    (Or.inr ⟨default_write_acc, rfl⟩) priv paddr width false).keepsRegsMode fun pRes => ?_
  cases pRes with
  | some e => exact (pureSail_pure _).keepsRegsMode
  | none =>
    intro s a s' mode h
    have hmm := withinMmioWritable_false (paddr := paddr) pos mode
    change EStateM.bind (within_mmio_writable paddr width) _ s = .ok a s' at h
    unfold EStateM.bind at h
    rw [hmm] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hRest : KeepsRegsMode (do
        let wk ← do (write_kind_of_flags false false false)
        pure (Sail.Ok (← write_ram wk paddr width val default_meta) : Sail.Result _ ExceptionType)) := by
      have hWk : write_kind_of_flags false false false = pure write_kind.Write_plain := rfl
      rw [hWk]
      exact keepsRegsMode_bind_pure write_kind.Write_plain
        (keepsRegsMode_bind (keepsRegsMode_writeRam paddr width val default_meta) fun _ =>
          (pureSail_pure _).keepsRegsMode)
    exact hRest s a s' mode h

private theorem keepsRegsMode_memWriteValue (paddr : physaddr) {width : Nat} (pos : 0 < width)
    (val : BitVec (8 * width)) :
    KeepsRegsMode (mem_write_value paddr width val false false false) := by
  unfold mem_write_value mem_write_value_meta mem_write_value_priv_meta
  refine keepsRegsMode_bind (pureSail_readReg Register.mstatus).keepsRegsMode fun m => ?_
  refine keepsRegsMode_bind (pureSail_readReg Register.cur_privilege).keepsRegsMode fun priv => ?_
  refine keepsRegsMode_bind (pureSail_effectivePrivilege (.Store default_write_acc) m priv).keepsRegsMode fun ep => ?_
  simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact keepsRegsMode_bind (keepsRegsMode_checkedMemWrite ep paddr pos val) fun _ =>
    (pureSail_pure _).keepsRegsMode

private theorem splitMisaligned_pos {vaddr : virtaddr} {width : Nat} (pos : 0 < width)
    {s s' : Machine} {n bytes : Int}
    (h : split_misaligned vaddr width s = .ok (n, bytes) s') :
    s' = s ∧ 0 < bytes.toNat := by
  unfold split_misaligned at h
  split at h
  · simp [pure, EStateM.pure] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, by omega⟩
  · split at h
    · simp [pure, EStateM.pure] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, by omega⟩
    · change EStateM.bind (Sail.assert _ _) _ s = .ok (n, bytes) s' at h
      unfold EStateM.bind at h
      cases ha : Sail.assert (width == (Int.tdiv width (2 ^i Sail.BitVec.countTrailingZeros (bits_of_virtaddr vaddr)) *i
          (2 ^i Sail.BitVec.countTrailingZeros (bits_of_virtaddr vaddr))).toNat) "sys/vmem_utils.sail:89.51-89.52" s with
      | error e s1 => rw [ha] at h; cases h
      | ok u s1 =>
        rw [ha] at h
        have hs1 := pureSail_assert _ _ s u s1 ha
        rw [hs1] at h
        simp [pure, EStateM.pure] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        have hpow : (0 : Int) < (2 : Int) ^ (Sail.BitVec.countTrailingZeros (bits_of_virtaddr vaddr)) :=
          Int.pow_pos (by decide)
        change 0 < ((2 : Int) ^ (Sail.BitVec.countTrailingZeros (bits_of_virtaddr vaddr))).toNat
        omega

private theorem keepsRegsMode_exceptBind_split {ε β : Type} (vaddr : virtaddr) {width : Nat}
    (pos : 0 < width) {f : Int × Int → SailME ε β}
    (hf : ∀ n bytes, 0 < bytes.toNat → KeepsRegsMode (ExceptT.run (f (n, bytes)))) :
    KeepsRegsMode (ExceptT.run ((liftM (split_misaligned vaddr width) : SailME ε (Int × Int)) >>= f)) := by
  intro s a s' mode h
  change EStateM.bind (ExceptT.run (liftM (split_misaligned vaddr width))) _ s = .ok a s' at h
  unfold EStateM.bind at h
  cases hSp : split_misaligned vaddr width s with
  | error e sx =>
    have hLift : ExceptT.run (liftM (split_misaligned vaddr width) : SailME ε (Int × Int)) s =
        .error e sx := by
      change EStateM.bind (split_misaligned vaddr width) _ s = .error e sx
      unfold EStateM.bind; rw [hSp]
    rw [hLift] at h; cases h
  | ok nb sx =>
    obtain ⟨n, bytes⟩ := nb
    obtain ⟨hsx, hBytesPos⟩ := splitMisaligned_pos pos hSp
    have hLift : ExceptT.run (liftM (split_misaligned vaddr width) : SailME ε (Int × Int)) s =
        .ok (Except.ok (n, bytes)) s := by
      change EStateM.bind (split_misaligned vaddr width) (fun x => EStateM.pure (Except.ok x)) s = _
      unfold EStateM.bind; rw [hSp, hsx]; rfl
    rw [hLift] at h
    exact hf n bytes hBytesPos s a s' mode h

private theorem keepsRegsMode_vmemReadAddr (vaddr : virtaddr) (offset : BitVec 32) {width : Nat}
    (pos : 0 < width) :
    KeepsRegsMode (vmem_read_addr vaddr offset width (.Load .Data) false false false) := by
  unfold vmem_read_addr
  apply keepsRegsMode_sailMERun
  refine keepsRegsMode_exceptBind ?_ fun _ => ?_
  · split
    · exact keepsRegsMode_exceptThrow _
    · exact keepsRegsMode_exceptPure ()
  · refine keepsRegsMode_exceptBind_split vaddr pos fun n bytes hBytesPos => ?_
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptBind
      (keepsRegsMode_untilFuelM n.toNat _ _ _
        (fun _ => keepsRegsMode_exceptPure _)
        (fun ⟨data, finished, i⟩ => ?_))
      (fun _ => keepsRegsMode_exceptPure _)) (fun _ => keepsRegsMode_exceptPure _)
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (pureSail_assert _ _).keepsRegsMode) fun _ => ?_
    refine keepsRegsMode_exceptBind ?_ fun _ => keepsRegsMode_exceptPure _
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (keepsRegsMode_translateAddr _ _)) fun tr => ?_
    cases tr with
    | Err e => exact keepsRegsMode_exceptThrow _
    | Ok p =>
      refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (keepsRegsMode_memRead p.1 hBytesPos)) fun mr => ?_
      cases mr with
      | Err e => exact keepsRegsMode_exceptThrow _
      | Ok v =>
        exact keepsRegsMode_exceptBind (keepsRegsMode_exceptPure ()) fun _ => keepsRegsMode_exceptPure _

private theorem keepsRegsMode_vmemRead (rs : regidx) (offset : BitVec 32) {width : Nat}
    (pos : 0 < width) :
    KeepsRegsMode (vmem_read rs offset width (.Load .Data) false false false) := by
  unfold vmem_read
  apply keepsRegsMode_sailMERun
  refine keepsRegsMode_exceptBind ?_ fun vaddr => keepsRegsMode_exceptLift (keepsRegsMode_vmemReadAddr vaddr offset pos)
  unfold ext_data_get_addr
  refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift
    (pureSail_bind (pureSail_rX rs) fun _ => pureSail_pure _).keepsRegsMode) fun res => ?_
  cases res with
  | Ext_DataAddr_OK vaddr => exact keepsRegsMode_exceptPure vaddr
  | Ext_DataAddr_Error e => exact keepsRegsMode_exceptThrow _

private theorem keepsRegsMode_vmemWriteAddr (vaddr : virtaddr) {width : Nat}
    (pos : 0 < width) (data : BitVec (8 * width)) :
    KeepsRegsMode (vmem_write_addr vaddr width data (.Store .Data) false false false) := by
  unfold vmem_write_addr
  apply keepsRegsMode_sailMERun
  split
  · exact keepsRegsMode_exceptPure _
  · refine keepsRegsMode_exceptBind_split vaddr pos fun n bytes hBytesPos => ?_
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptBind
      (keepsRegsMode_untilFuelM n.toNat _ _ _
        (fun _ => keepsRegsMode_exceptPure _)
        (fun ⟨finished, i, write_success⟩ => ?_))
      (fun _ => keepsRegsMode_exceptPure _)) (fun _ => keepsRegsMode_exceptPure _)
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (pureSail_assert _ _).keepsRegsMode) fun _ => ?_
    refine keepsRegsMode_exceptBind ?_ fun _ => keepsRegsMode_exceptPure _
    refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (keepsRegsMode_translateAddr _ _)) fun tr => ?_
    cases tr with
    | Err e => exact keepsRegsMode_exceptThrow _
    | Ok p =>
      refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (pureSail_assert _ _).keepsRegsMode) fun _ => ?_
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (keepsRegsMode_memWriteEA p.1 bytes.toNat)) fun ea => ?_
      cases ea with
      | Err e => exact keepsRegsMode_exceptThrow _
      | Ok u =>
        refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift (keepsRegsMode_memWriteValue p.1 hBytesPos _)) fun mw => ?_
        cases mw with
        | Err e => exact keepsRegsMode_exceptThrow _
        | Ok b => exact keepsRegsMode_exceptPure _

private theorem keepsRegsMode_vmemWrite (rs : regidx) (offset : BitVec 32) {width : Nat}
    (pos : 0 < width) (data : BitVec (8 * width)) :
    KeepsRegsMode (vmem_write rs offset width data (.Store .Data) false false false) := by
  unfold vmem_write
  apply keepsRegsMode_sailMERun
  refine keepsRegsMode_exceptBind ?_ fun vaddr => keepsRegsMode_exceptLift (keepsRegsMode_vmemWriteAddr vaddr pos data)
  unfold ext_data_get_addr
  refine keepsRegsMode_exceptBind (keepsRegsMode_exceptLift
    (pureSail_bind (pureSail_rX rs) fun _ => pureSail_pure _).keepsRegsMode) fun res => ?_
  cases res with
  | Ext_DataAddr_OK vaddr => exact keepsRegsMode_exceptPure vaddr
  | Ext_DataAddr_Error e => exact keepsRegsMode_exceptThrow _

/-! ## Step and `LinkedTrace` preservation -/

private theorem monoRegs_tickPC : MonoRegs (tick_pc ()) := by
  unfold tick_pc
  refine monoRegs_bind (pureSail_readReg Register.nextPC).monoRegs fun npc => ?_
  refine monoRegs_bind (monoRegs_writeReg Register.PC npc) fun _ => ?_
  exact (pureSail_bind (pureSail_readReg Register.PC) fun _ => pureSail_pure _).monoRegs

private theorem step_preserves_regs {policy : AccessPolicy} {op : instruction} {word : BitVec 32}
    {state nextState : Machine}
    (posWidth : ∀ addr width, (policy.read addr width ∨ policy.write addr width) → 0 < width)
    (mode : MachineState state)
    (fetched : fetch () state = .ok (.F_Base word) state)
    (decoded : ext_decode word state = .ok op state)
    (retired : step state = some nextState)
    (access : StepAccess policy op state nextState) :
    RegsPresentSubset state nextState := by
  unfold step at retired
  rw [fetched] at retired
  dsimp only at retired
  rw [decoded] at retired
  dsimp only at retired
  cases hexec : execute_instruction op state with
  | error e sx => rw [hexec] at retired; cases retired
  | ok res executed =>
    rw [hexec] at retired
    cases res with
    | Retire_Success _ =>
      dsimp only at retired
      have hTick : RegsPresentSubset executed nextState := by
        cases htk : tick_pc () executed with
        | error e sx => rw [htk] at retired; cases retired
        | ok u sy =>
          rw [htk] at retired
          injection retired with hs; subst hs
          exact monoRegs_tickPC executed u sy htk
      suffices hExec : RegsPresentSubset state executed from hExec.trans hTick
      unfold execute_instruction at hexec
      change EStateM.bind (Sail.readReg Register.PC) _ state = .ok (ExecutionResult.Retire_Success ()) executed at hexec
      unfold EStateM.bind at hexec
      cases hpc : Sail.readReg Register.PC state with
      | error e sx => rw [hpc] at hexec; cases hexec
      | ok pc sx =>
        rw [hpc] at hexec
        have hsx := pureSail_readReg Register.PC state pc sx hpc
        rw [hsx] at hexec
        change EStateM.bind (Sail.writeReg Register.nextPC (Sail.BitVec.addInt pc 4)) _ state = _ at hexec
        unfold EStateM.bind at hexec
        cases hwn : Sail.writeReg Register.nextPC (Sail.BitVec.addInt pc 4) state with
        | error e s1 => rw [hwn] at hexec; cases hexec
        | ok u s1 =>
          rw [hwn] at hexec
          have hSub1 : RegsPresentSubset state s1 :=
            monoRegs_writeReg Register.nextPC _ state u s1 hwn
          have hMode1 : MachineState s1 := by
            unfold Sail.writeReg PreSail.writeReg at hwn
            simp [modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hwn
            rcases hwn with ⟨_, rfl⟩
            exact mode.transfer fun key _ _ notNext => by
              simp [Std.ExtDHashMap.get?_insert, Ne.symm notNext]
          refine hSub1.trans ?_
          cases access with
          | pure known _ =>
            cases op with
            | UTYPE args => exact monoRegs_UTYPE args.1 args.2.1 args.2.2 s1 _ executed hexec
            | ITYPE args => exact monoRegs_ITYPE args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | RTYPE args => exact monoRegs_RTYPE args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | SHIFTIOP args => exact monoRegs_SHIFTIOP args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | MUL args => exact monoRegs_MUL args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | DIV args => exact monoRegs_DIV args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | REM args => exact monoRegs_REM args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | BTYPE args => exact monoRegs_BTYPE args.1 args.2.1 args.2.2.1 args.2.2.2 s1 _ executed hexec
            | JAL args => exact monoRegs_JAL args.1 args.2 s1 _ executed hexec
            | JALR args => exact monoRegs_JALR_mode args.1 args.2.1 args.2.2 s1 _ executed hMode1 hexec
            | _ => simp [NoMemoryAccess] at known
          | load pointerRead allowed unchanged =>
            rename_i imm src dst isUnsigned width pointer
            have wPos : 0 < width := posWidth _ width (Or.inl allowed)
            change execute_LOAD imm src dst isUnsigned width s1 = .ok (.Retire_Success ()) executed at hexec
            unfold execute_LOAD at hexec
            change EStateM.bind (Sail.assert _ _) _ s1 = _ at hexec
            unfold EStateM.bind at hexec
            cases ha : Sail.assert (width ≤b LeanRV32D.Functions.xlen_bytes) "extensions/I/base_insts.sail:289.28-289.29" s1 with
            | error e sx => rw [ha] at hexec; cases hexec
            | ok u sx =>
              rw [ha] at hexec
              have hsx := pureSail_assert _ _ s1 u sx ha
              rw [hsx] at hexec
              change EStateM.bind (vmem_read src (sign_extend (m := 32) imm) width (.Load .Data) false false false) _ s1 = _ at hexec
              unfold EStateM.bind at hexec
              cases hvm : vmem_read src (sign_extend (m := 32) imm) width (.Load .Data) false false false s1 with
              | error e sx => rw [hvm] at hexec; cases hexec
              | ok res sx =>
                rw [hvm] at hexec
                have hregs := keepsRegsMode_vmemRead src (sign_extend (m := 32) imm) wPos s1 res sx hMode1 hvm
                cases res with
                | Err e =>
                  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at hexec
                  rw [← hexec.2]
                  exact RegsPresentSubset.ofEqRegs hregs
                | Ok data =>
                  have hSub2 : RegsPresentSubset s1 sx := RegsPresentSubset.ofEqRegs hregs
                  exact hSub2.trans (monoRegs_bind (monoRegs_wX dst _) (fun _ => (pureSail_pure _).monoRegs) sx _ executed hexec)
          | store pointerRead allowed unchanged =>
            rename_i imm src dst width pointer
            have wPos : 0 < width := posWidth _ width (Or.inr allowed)
            change execute_STORE imm src dst width s1 = .ok (.Retire_Success ()) executed at hexec
            unfold execute_STORE at hexec
            change EStateM.bind (Sail.assert _ _) _ s1 = _ at hexec
            unfold EStateM.bind at hexec
            cases ha : Sail.assert (width ≤b LeanRV32D.Functions.xlen_bytes) "extensions/I/base_insts.sail:320.28-320.29" s1 with
            | error e sx => rw [ha] at hexec; cases hexec
            | ok u sx =>
              rw [ha] at hexec
              have hsx := pureSail_assert _ _ s1 u sx ha
              rw [hsx] at hexec
              change EStateM.bind (rX_bits src) _ s1 = _ at hexec
              unfold EStateM.bind at hexec
              cases hrx : rX_bits src s1 with
              | error e sx => rw [hrx] at hexec; cases hexec
              | ok v sx =>
                rw [hrx] at hexec
                have hsx := pureSail_rX src s1 v sx hrx
                rw [hsx] at hexec
                change EStateM.bind (pure _) _ s1 = _ at hexec
                dsimp only [EStateM.bind, pure, EStateM.pure] at hexec
                have hregs := keepsRegsMode_bind
                  (keepsRegsMode_vmemWrite dst (sign_extend (m := 32) imm) wPos _)
                  (fun res => by cases res <;> exact (pureSail_pure _).keepsRegsMode)
                  s1 _ executed hMode1 hexec
                exact RegsPresentSubset.ofEqRegs hregs
    | _ => simp at retired

/-- Every `LinkedTrace` whose policy restricts data accesses to positive widths
preserves the set of present registers. -/
theorem LinkedTrace.preservesRegsPresent {images : List LinkedImage} {range : StackRange}
    {policy : AccessPolicy} {stop : BitVec 32} {count : Nat} {start final : Machine}
    (posWidth : ∀ addr width, (policy.read addr width ∨ policy.write addr width) → 0 < width)
    (trace : LinkedTrace images range policy stop count start final) :
    RegsPresentSubset start final := by
  induction trace with
  | done state _ => exact RegsPresentSubset.refl state
  | next _ _ _ _ _ _ mode fetched decoded retired access _ ih =>
    exact (step_preserves_regs posWidth mode fetched decoded retired access).trans ih

/-- Every `CallResult` under `callPolicy` preserves `IntegerRegistersPresent`. -/
theorem CallResult.preservesIntegerRegisters {image : ExecutableImage} {stack : StackRange}
    {regions : List CallerRegion} {resume : BitVec 32} {count : Nat} {entry final : Machine}
    (result : CallResult (image.program.images image.entry) stack
      (callPolicy image stack regions) resume count entry final)
    (present : IntegerRegistersPresent entry) :
    IntegerRegistersPresent final := by
  have posWidth : ∀ addr width,
      ((callPolicy image stack regions).read addr width ∨
        (callPolicy image stack regions).write addr width) → 0 < width := by
    intro addr width h
    rcases h with ⟨wMem, _⟩ | ⟨wMem, _⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at wMem <;> omega
  exact (LinkedTrace.preservesRegsPresent posWidth result.trace).preservesIntegerRegisters present

end Riscfree.RV32.Compose
