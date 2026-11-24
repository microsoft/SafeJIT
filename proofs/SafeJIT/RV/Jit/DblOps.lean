import SafeJIT.RV.Jit.Intf.DblOps
import SafeJIT.RV.Jit.Intf.IntOps

set_option linter.unusedSectionVars false

/-!
# JIT code for binary operators with the `S_DOUBLE` strategy

Both operands are converted to doubles (`loadDouble`), combined with an FP instruction, and the result
is either stored as a canonicalized double, boxed as a boolean, or fused with a conditional jump.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

theorem scr_fx {X : Nat → Nat → Nat → JM Unit} {op : BitVec 64 → BitVec 64 → BitVec 64} {rd a b : Nat}
    (hR : FXRule (G := G) X op) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    {w : W} (he : X rd a b = put w) : ScrSeg (X rd a b) :=
  ScrSeg.gen (fun σ => by rw [he]; exact put_spec _ σ) (fun x f => (updX x rd (op (f a) (f b)), f))
    (fun hr => ⟨RegsK.upd hr hrd _, fun _ _ => rfl⟩) (fun hs hc => hR h1 h2 h3 hs hc)

spec_holds scr_FCVT_D_W :=
  ScrSeg.gen (fun σ => by rw [FCVT_D_W_eq h1 h2]; exact put_spec _ σ)
    (fun x f => (x, updF f rd (riscv_i32ToF64 0#3 ((x a).extractLsb' 0 32)).2))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FCVT_D_W (E := ⊤) h1 h2 hs hc)

theorem scr_FMV_D_X {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_D_X rd a) :=
  ScrSeg.gen (fun σ => by rw [FMV_D_X_eq h1 h2]; exact put_spec _ σ) (fun x f => (x, updF f rd (x a)))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FMV_D_X (E := ⊤) h1 h2 hs hc)

spec_holds scr_FMV_X_D :=
  ScrSeg.gen (fun σ => by rw [FMV_X_D_eq h1 h2]; exact put_spec _ σ) (fun x f => (updX x rd (f a), f))
    (fun hr => ⟨RegsK.upd hr hrd _, fun _ _ => rfl⟩) (fun hs hc => wp_FMV_X_D (E := ⊤) h1 h2 hs hc)

spec_holds scr_SRLI :=
  ScrSeg.instr hrd (fun σ => by rw [SRLI_eq h1 h2 h]; exact put_spec _ σ)
    (fun x => x a >>> BitVec.ofInt 6 sh) (fun hs hc => wp_SRLI (E := ⊤) h1 h2 h hs hc)

theorem scr_ldRest {fr t : Nat} (hfr : fr = FT0 ∨ fr = FT1) : ScrSeg (ldRest fr t) := by
  have h1 : fr < 32 := by rcases hfr with rfl | rfl <;> decide
  have hS : ScrSeg (SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1) :=
    (scr_SEXT_W (by decide) (by decide) (by decide)).bind (scr_FCVT_D_W hfr h1 (by decide))
  unfold ldRest
  split
  · exact hS
  split
  · exact scr_FMV_D_X hfr h1 (by decide)
  · exact (scr_SRLI (by decide) (by decide) (by decide) (by decide)).bind
      (ScrSeg.ite (by unfold BrF3; decide) (by decide) (by decide) hS
        ((ScrSeg.deoptIf (by unfold BrF3; decide) (by decide) (by decide)).bind (scr_FMV_D_X hfr h1 (by decide))))

end

open Std.Do in
theorem canonNan_body_spec (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (LUI A3 0x7ff8) (SLLI A3 A3 36)
    (fun σ => by rw [LUI_eq 0x7ff8 (show A3 < 32 by decide)]; exact put_spec _ σ)
    (fun σ => by rw [SLLI_eq (show A3 < 32 by decide) (show A3 < 32 by decide) (by decide)]; exact put_spec _ σ) σ

theorem canonNan_eq : canonNan A3 =
    (branchFwd BLTU A3 S2 >>= fun g => (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) >>= fun _ => patchHere g) := by
  simp only [canonNan, bind_assoc]

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

spec_holds wp_canonNan := by
  rw [canonNan_eq] at hc ⊢
  generalize hb : (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) = body at hc ⊢
  have hbs := hb ▸ canonNan_body_spec
  simp only [exec_bind, exec_branchFwd, exec_patchHere] at hc ⊢
  have w1 : StW { s with buf := s.buf ++ [encB 0 S2 A3 BLTU] } := StW.app hs (by simp) rfl rfl
  have hx := ext_exec hbs i w1
  have hF : BrF3 BLTU := by unfold BrF3; decide
  have hcf := CF.fwd hs hF (show A3 < 32 by decide) (show S2 < 32 by decide) hx hc
  iintro #Hc K
  iapply (wp_fwd (x := x) (f := f) hs hF (show A3 < 32 by decide) (show S2 < 32 by decide) hx hc) $$ Hc
  iintro !>
  split
  · rename_i hlt
    simp only [patchTo_len]
    have e : updX x A3 (x A3) = x := by funext j; simp only [updX]; split <;> simp_all
    have hv : IsNum (x A3) := by
      left; simp only [brCond, BLTU, decide_eq_true_eq] at hlt; rw [hS2] at hlt; exact hlt
    ispecialize K $$ %(x A3) %hv
    rw [e]
    iexact K
  · subst hb
    simp only [patchTo_len, exec_bind]
    obtain ⟨c1, c2⟩ := CF.bindK (fun σ => by rw [LUI_eq 0x7ff8 (show A3 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => by rw [SLLI_eq (show A3 < 32 by decide) (show A3 < 32 by decide) (show (0 : Int) ≤ 36 ∧ (36 : Int) < 64 by decide)]; exact put_spec _ σ) w1 hcf.1
    have w2 : StW (exec (LUI A3 0x7ff8) i { s with buf := s.buf ++ [encB 0 S2 A3 BLTU] }).2 := by
      rw [LUI_eq 0x7ff8 (show A3 < 32 by decide), exec_put]; exact StW.app w1 (by simp) rfl rfl
    rw [show s.buf.length + 1 = ({ s with buf := s.buf ++ [encB 0 S2 A3 BLTU] } : JS).buf.length by simp]
    iapply (wp_LUI (E := ⊤) (x := x) (f := f) (show A3 < 32 by decide) w1 c1) $$ Hc
    iintro !>
    iapply (wp_SLLI (E := ⊤) (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show (0 : Int) ≤ 36 ∧ (36 : Int) < 64 by decide) w2 c2) $$ Hc
    iintro !>
    rw [updX_updX_same, show updX x A3 ((BitVec.ofInt 20 0x7ff8 ++ 0#12).signExtend 64) A3 =
      (BitVec.ofInt 20 0x7ff8 ++ 0#12).signExtend 64 by simp [updX, A3]]
    iapply K $$ %_ %(Or.inl (by decide))

end

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

spec_holds scrF_ldD := by
  refine ⟨fun σ => loadDouble_spec _ _ σ, pk_loadDouble _ _, ?_⟩
  intro ε Φ q s x f hl hm hv hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, -, -, hnl, hmx⟩ := hp
  rw [exec_loadDouble fr k ε.i s (by omega)] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } := StW.app hs (by simp) rfl rfl
  have hR := scr_ldRest (t := s.stype.getD k 0) hfr
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hR.1 ε.i hs1) hc
  have hC := CF.app hs rfl c0
  iapply (wp_fetch (s := s) (st := st) (k := k) (show T1 < 32 by decide) (by decide) (by decide) hC hr hl hk
    (by omega) (.inr hv)) $$ Hj R
  iintro !> %x1 %⟨-, h2⟩ R #-
  have hr1 : RegsK ε x x1 ls := ⟨hr.fetch (by decide) h2,
    fun j hj => h2 j (fun e => absurd (e ▸ hj) (by decide)) (fun e => absurd (e ▸ hj) (by decide))⟩
  ihave R := jResP_agree (y := x1) (fun k _ _ => hr1.2 _ (preg_mem k)) $$ R
  rw [show s.buf.length + (lsW ε.i.fc.nlocals s T1 k).length =
    ({ s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } : JS).buf.length by simp]
  iapply (hR.2 (Φ := Φ) (f := f) hs1 c1 hr1.1) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr1.trans h.1, h.2⟩
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨hr1.trans h.1, h.2⟩
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R

end

/-! ## The arithmetic path -/

def dOp (op : Nat) : JM Unit :=
  if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1 else if op = Op.SUB then FSUB_D FT0 FT0 FT1
  else if op = Op.MUL then FMUL_D FT0 FT0 FT1 else FDIV_D FT0 FT0 FT1

def dblL (k : Nat) : JM Unit := loadDouble FT0 (k : Int) >>= fun _ => loadDouble FT1 ((k + 1 : Nat) : Int)

def dblX (op k : Nat) : JM Unit := dblL k >>= fun _ => (dOp op >>= fun _ => FMV_X_D A3 FT0)

def dblA (op k : Nat) : JM Unit := dblX op k >>= fun _ => dblT k

theorem exec_genBinopDA {pc op k : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (ha : isDArith op) (hd : d = (k : Int) + 2) :
    exec (genBinop pc op d br) i s = exec (dblA op k) i s := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  have ha' : (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV) = True := eq_true ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    ha', dblA, dblX, dblL, dblT, dOp]
  by_cases hA : op = Sep.Op.ADD
  · simp only [if_pos hA, exec_bind]
  by_cases hB : op = Op.SUB
  · simp only [if_neg hA, if_pos hB, exec_bind]
  by_cases hC : op = Op.MUL
  · simp only [if_neg hA, if_neg hB, if_pos hC, exec_bind]
  · simp only [if_neg hA, if_neg hB, if_neg hC, exec_bind]

theorem tyK_dblX (op k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k + 1 < 2 ^ 40) :
    (exec (dblX op k) i s).2.stype = s.stype ∧ (exec (dblX op k) i s).2.ssrc = s.ssrc ∧
      (exec (dblX op k) i s).2.ltype = s.ltype := by
  simp only [dblX, dblL, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s (by omega)
  obtain ⟨b1, b2, b3⟩ := tyK_loadDouble FT1 (k + 1) i (exec (loadDouble FT0 (k : Int)) i s).2 (by omega)
  have hc : TyK (dOp op >>= fun _ => FMV_X_D A3 FT0) := by
    refine TyK.bind ?_ (fun _ => tyK_put _)
    unfold dOp; repeat' split
    all_goals exact tyK_put _
  obtain ⟨c1, c2, c3⟩ := hc i (exec (loadDouble FT1 ((k + 1 : Nat) : Int)) i (exec (loadDouble FT0 (k : Int)) i s).2).2
  simp only [exec_bind] at c1 c2 c3
  exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3)⟩

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem scr_dOp (op : Nat) : ScrSeg (dOp op) := by
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  unfold dOp
  split
  · exact scr_fr h0 (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  split
  · exact scr_fr h0 (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  split
  · exact scr_fr h0 (fun σ => by rw [FMUL_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FMUL_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  · exact scr_fr h0 (fun σ => by rw [FDIV_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FDIV_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
end

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem scrF_dblL {k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrF ls st (dblL k) :=
  (scrF_ldD (Or.inl rfl) (by omega)).bind (scrF_ldD (Or.inr rfl) hk)

theorem scrF_dblX {op k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrF ls st (dblX op k) :=
  (scrF_dblL hk).bind (((scr_dOp op).bind (scr_FMV_X_D (by decide) (by decide) (by decide))).toF
    (by unfold dOp FADD_D FSUB_D FMUL_D FDIV_D FMV_X_D; pk_tac) ls st)

end

open Std.Do in
theorem dOp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dOp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dOp; repeat' split
  all_goals exact put_spec _ σ

open Std.Do in
theorem dblX_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblX op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dblX dblL
  exact @jm_bind_spec _ _ _ _
    (@jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int)) (@loadDouble_spec FT1 ((k + 1 : Nat) : Int)))
    (@jm_bind_spec _ _ _ _ (@dOp_spec op) (fun σ => put_spec _ σ)) σ

theorem isDArith_nc {op : Nat} (h : isDArith op) : isCompare op = false := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-! ## The comparison paths -/

def fcmp (op : Nat) : JM Unit :=
  if op = Op.LT then FLT_D A3 FT0 FT1
  else if op = Op.GT then FLT_D A3 FT1 FT0
  else if op = Op.LE then FLE_D A3 FT0 FT1
  else if op = Op.GE then FLE_D A3 FT1 FT0
  else FEQ_D A3 FT0 FT1

def fneg (op : Nat) : JM Unit := if op = Op.NE ∨ op = Op.SNE then XORI A3 A3 1 else pure ()

def dnT (op k : Nat) : JM Unit :=
  fneg op >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL

def dcT (op k : Nat) : JM Unit := fcmp op >>= fun _ => dnT op k

def dblCN (op k : Nat) : JM Unit := dblL k >>= fun _ => dcT op k

def dcF (op F t : Nat) : JM Unit := fcmp op >>= fun _ => jumpToPcUnless F A3 ZERO t

def dblCF (op k F t : Nat) : JM Unit := dblL k >>= fun _ => dcF op F t

theorem exec_genBinopDCN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (ha : ¬ isDArith op) (hd : d = (k : Int) + 2) :
    exec (genBinop pc op d none) i s = exec (dblCN op k) i s := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [isDArith] at ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    if_neg ha, dblCN, dcT, dblL, fcmp, dnT, fneg]
  by_cases hn : op = Op.NE ∨ op = Op.SNE <;>
  · simp only [hn, if_true, if_false, exec_bind, exec_pure]
    by_cases a1 : op = Op.LT
    · simp only [if_pos a1, exec_bind]
    by_cases a2 : op = Op.GT
    · simp only [if_neg a1, if_pos a2, exec_bind]
    by_cases a3 : op = Op.LE
    · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
    by_cases a4 : op = Op.GE
    · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
    · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind]

theorem exec_genBinopDCF {pc op k nop t : Nat} {d : Int} {i : JIn}
    (h1 : strategy i pc = S_DOUBLE) (ha : ¬ isDArith op) (hd : d = (k : Int) + 2) :
    ∃ F, BrF3 F ∧ ∀ s, exec (genBinop pc op d (some (nop, t))) i s = exec (dblCF op k F t) i s := by
  refine ⟨if (nop = Sep.Op.JMP_IF_TRUE) ≠ (op = Op.NE ∨ op = Op.SNE) then BEQ else BNE,
    by split <;> (unfold BrF3; decide), fun s => ?_⟩
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [isDArith] at ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    if_neg ha, dblCF, dcF, dblL, fcmp, Option.map_some, Option.some.injEq]
  by_cases a1 : op = Op.LT
  · simp only [if_pos a1, exec_bind]
  by_cases a2 : op = Op.GT
  · simp only [if_neg a1, if_pos a2, exec_bind]
  by_cases a3 : op = Op.LE
  · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
  by_cases a4 : op = Op.GE
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind]

open Std.Do in
theorem fcmp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ fcmp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold fcmp; repeat' split
  all_goals first
    | (rw [FLT_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
    | (rw [FLE_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
    | (rw [FEQ_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)

open Std.Do in
theorem fneg_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ fneg op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold fneg; split
  · rw [XORI_eq 1 (by decide) (by decide)]; exact put_spec _ σ
  · mvcgen

open Std.Do in
theorem dnT_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dnT op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dnT
  exact @jm_bind_spec _ _ _ _ (@fneg_spec op)
    (@jm_bind_spec _ _ _ _ (@boxBool_spec A3) (@storeStack_spec A3 (k : Int) AT_BOOL)) σ

open Std.Do in
theorem dcT_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dcT op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@fcmp_spec op) (@dnT_spec op k) σ

open Std.Do in
theorem dcF_spec (op F t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dcF op F t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@fcmp_spec op) (@jumpToPcUnless_spec F A3 ZERO t) σ

open Std.Do in
theorem dblL_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblL k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int)) (@loadDouble_spec FT1 ((k + 1 : Nat) : Int)) σ

theorem tyK_fcmp (op : Nat) : TyK (fcmp op) := by
  unfold fcmp; repeat' split
  all_goals exact tyK_put _

theorem tyK_fneg (op : Nat) : TyK (fneg op) := by
  unfold fneg; split
  · exact tyK_put _
  · exact tyK_pure

theorem tyK_dblL (k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k + 1 < 2 ^ 40) :
    (exec (dblL k) i s).2.stype = s.stype ∧ (exec (dblL k) i s).2.ssrc = s.ssrc ∧
      (exec (dblL k) i s).2.ltype = s.ltype := by
  simp only [dblL, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s (by omega)
  obtain ⟨b1, b2, b3⟩ := tyK_loadDouble FT1 (k + 1) i (exec (loadDouble FT0 (k : Int)) i s).2 (by omega)
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem wp_fcmp {op : Nat} {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hs : StW s) (hc : CF i q s (exec (fcmp op) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ v : BitVec 64, Iris.BI.BIBase.pure (v = 0#64 ∨ v = 1#64) -∗
        WP (AExpr.run ⟨ipc B (exec (fcmp op) i s).2.buf.length, updX x A3 v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold fcmp at hc ⊢
  by_cases a1 : op = Op.LT
  · rw [if_pos a1] at hc ⊢
    iintro #Hc K
    iapply (wp_FLT_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  rw [if_neg a1] at hc ⊢
  by_cases a2 : op = Op.GT
  · rw [if_pos a2] at hc ⊢
    iintro #Hc K
    iapply (wp_FLT_D (E := ⊤) (show A3 < 32 by decide) (show FT1 < 32 by decide) (show FT0 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  rw [if_neg a2] at hc ⊢
  by_cases a3 : op = Op.LE
  · rw [if_pos a3] at hc ⊢
    iintro #Hc K
    iapply (wp_FLE_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  rw [if_neg a3] at hc ⊢
  by_cases a4 : op = Op.GE
  · rw [if_pos a4] at hc ⊢
    iintro #Hc K
    iapply (wp_FLE_D (E := ⊤) (show A3 < 32 by decide) (show FT1 < 32 by decide) (show FT0 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  rw [if_neg a4] at hc ⊢
  iintro #Hc K
  iapply (wp_FEQ_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
    hs hc) $$ Hc
  iintro !>
  iapply K $$ %_ %(by (try dsimp only); split <;> simp)

theorem wp_fneg {op : Nat} {v : BitVec 64} (hv : v = 0#64 ∨ v = 1#64) {i : JIn} {q : Nat} {s : JS} {B : Addr}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} (hs : StW s) (hc : CF i q s (exec (fneg op) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ w : BitVec 64, Iris.BI.BIBase.pure (w = 0#64 ∨ w = 1#64) -∗
        WP (AExpr.run ⟨ipc B (exec (fneg op) i s).2.buf.length, updX x A3 w, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, updX x A3 v, f⟩) {{ Φ }} := by
  unfold fneg at hc ⊢
  by_cases hn : op = Op.NE ∨ op = Op.SNE
  · rw [if_pos hn] at hc ⊢
    iintro #Hc K
    iapply (wp_XORI (E := ⊤) (show A3 < 32 by decide) (show A3 < 32 by decide) hs hc) $$ Hc
    iintro !>
    rw [updX_updX_same]
    iapply K $$ %_ %(by rcases hv with rfl | rfl <;> simp [updX, A3] <;> decide)
  · rw [if_neg hn] at hc ⊢
    simp only [exec_pure]
    iintro #Hc K
    iapply K $$ %v %hv

end

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem pk_canonNan : PK (canonNan A3) := by unfold canonNan LUI SLLI; pk_tac
theorem pk_fcmp (op : Nat) : PK (fcmp op) := by unfold fcmp FLT_D FLE_D FEQ_D; pk_tac
theorem pk_fneg (op : Nat) : PK (fneg op) := by unfold fneg XORI; pk_tac

spec_holds wp_BinDA := by
  have hn : ¬ binFused ε.i pc op := fun h => by have := h.1; simp [isDArith_nc ha] at this
  rw [exec_BinN hb hfb hn] at hc ⊢
  simp only [exec_genBinopDA (k := st.length) (d := (st ++ [a, b]).length) (br := none) (i := ε.i) (s := s)
    h1 ha (by simp <;> omega)] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrF_dblX (op := op) (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblA at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblX_spec op st.length) (@dblT_spec st.length) hs hc
  have s1 := (ext_exec (@dblX_spec op st.length) ε.i hs).sw
  have eT := ext_exec (@dblT_spec st.length) ε.i s1
  have ty := tyK_dblX op st.length ε.i s (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := hX.2.1 ε.i s
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblX op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT p1 p2 p3 p4
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    replace hf := hf.trans hf'
    unfold dblT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@canonNan_spec A3) (@storeStack_spec A3 (st.length : Int) AT_DOUBLE) s1 c1
    have s3 := (ext_exec (@canonNan_spec A3) ε.i s1).sw
    have ty3 := tyK_canonNan ε.i s2
    obtain ⟨q1, q2, q3, q4⟩ := pk_canonNan ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (canonNan A3) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 q1 q2 q3 q4
    iapply (wp_canonNan (x := x') (f := f') hr'.1.2.2.2.1 s1 c2) $$ Hc
    iintro !> %v %hv
    rw [hs4]
    have hv4 : s4.virt = true := q4.trans (p4.trans hV.virt)
    rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c3 ⊢
    simp only [ssW, hv4, if_true, true_and, Int.toNat_natCast, ite_min, q1, q2, q3, p1, p2, p3] at c3 ⊢
    have hC := CF.app' s3 (ws := [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c3
    generalize hx1 : updX x' A3 v = x1
    have hv1 : x1 A3 = v := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide)
      hC (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv1]; iapply (isNum_valOk hv)
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s4) (t := AT_DOUBLE) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1)
        (ty3.2.2.trans ty.2.2))
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

spec_holds wp_BinDC := by
  rw [exec_BinN hb hfb hn] at hc ⊢
  simp only [exec_genBinopDCN (k := st.length) (d := (st ++ [a, b]).length) (i := ε.i) (s := s)
    h1 ha (by simp <;> omega)] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrF_dblL (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblCN at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblL_spec st.length) (@dcT_spec op st.length) hs hc
  have s1 := (ext_exec (@dblL_spec st.length) ε.i hs).sw
  have eT := ext_exec (@dcT_spec op st.length) ε.i s1
  have ty := tyK_dblL st.length ε.i s (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := hX.2.1 ε.i s
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblL st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT p1 p2 p3 p4
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    replace hf := hf.trans hf'
    unfold dcT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@fcmp_spec op) (@dnT_spec op st.length) s1 c1
    have s3 := (ext_exec (@fcmp_spec op) ε.i s1).sw
    have ty3 := tyK_fcmp op ε.i s2
    obtain ⟨q1, q2, q3, q4⟩ := pk_fcmp op ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (fcmp op) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 q1 q2 q3 q4
    iapply (wp_fcmp (x := x') (f := f') s1 c2) $$ Hc
    iintro %v %hv
    rw [hs4]
    unfold dnT at c3 ⊢
    obtain ⟨c4, c5⟩ := CF.bindK (@fneg_spec op)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 (st.length : Int) AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 (st.length : Int) AT_BOOL) σ) s3 c3
    have s5 := (ext_exec (@fneg_spec op) ε.i s3).sw
    have ty5 := tyK_fneg op ε.i s4
    obtain ⟨r1, r2, r3, r4⟩ := pk_fneg op ε.i s4
    simp only [exec_bind] at c5 ⊢
    obtain ⟨s6, hs6⟩ : ∃ s6, (exec (fneg op) ε.i s4).2 = s6 := ⟨_, rfl⟩
    rw [hs6] at c5 s5 ty5 r1 r2 r3 r4
    iapply (wp_fneg (x := x') (f := f') hv s3 c4) $$ Hc
    iintro %w %hw
    rw [hs6]
    have hv6 : s6.virt = true := r4.trans (q4.trans (p4.trans hV.virt))
    rw [exec_boxBool (show A3 < 32 by decide)] at c5 ⊢
    rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; simp; omega)] at c5 ⊢
    simp only [ssW, hv6, if_true, true_and, Int.toNat_natCast, ite_min, r1, r2, r3, q1, q2, q3, p1, p2, p3]
      at c5 ⊢
    have hC := CF.app' s5 (ws := [(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++ [wMV (preg st.length) A3])
      (by simp) (by rfl) (by rfl) c5
    obtain ⟨cb, cs⟩ := Seg.append.1 hC
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    have e : updX (updX x' A3 w) A3 (updX x' A3 w A3 ||| updX x' A3 w S3) = updX x' A3 (w ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 w S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.1.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    generalize hx1 : updX x' A3 (w ||| V_FALSE) = x1
    have hv' : x1 A3 = w ||| V_FALSE := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide)
      cs (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hw))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      by rw [hv']; exact isBool_of (boxBool_tf hw), rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s6) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty5.1.trans (ty3.1.trans ty.1)) (ty5.2.1.trans (ty3.2.1.trans ty.2.1))
        (ty5.2.2.trans (ty3.2.2.trans ty.2.2)))
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hw))

spec_holds wp_BinDF := by
  have hcp : isCompare op = true := hu.1
  have ha : ¬ isDArith op := fun h => by simp [isDArith_nc h] at hcp
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap, KDP_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  obtain ⟨F, hF3, e⟩ := exec_genBinopDCF (k := st.length) (d := (st ++ [a, b]).length) (i := ε.i) (pc := pc)
    (nop := ε.i.fc.byte (pc + 1)) (t := ε.i.fc.u16 (pc + 2)) h1 ha (by simp <;> omega)
  simp only [e] at hc ⊢
  iintro #Hj D K KJ #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrF_dblL (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblCF at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblL_spec st.length) (@dcF_spec op F (ε.i.fc.u16 (pc + 2))) hs hc
  have s1 := (ext_exec (@dblL_spec st.length) ε.i hs).sw
  have eT := ext_exec (@dcF_spec op F (ε.i.fc.u16 (pc + 2))) ε.i s1
  have ty := tyK_dblL st.length ε.i s (by omega)
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  have hh2 : (exec (dblL st.length) ε.i s).2.head = s.head := by
    simp only [dblL, exec_bind]
    rw [head_exec (fun hd => HK.loadDouble_spec hd _ _), head_exec (fun hd => HK.loadDouble_spec hd _ _)]
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblL st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT hh2
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    replace hf := hf.trans hf'
    unfold dcF at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@fcmp_spec op) (@jumpToPcUnless_spec F A3 ZERO (ε.i.fc.u16 (pc + 2))) s1 c1
    have s3 := (ext_exec (@fcmp_spec op) ε.i s1).sw
    have ty3 := tyK_fcmp op ε.i s2
    have hh4 : (exec (fcmp op) ε.i s2).2.head = s.head := by
      rw [← hh2]; unfold fcmp; repeat' split
      all_goals first
        | (rw [FLT_D_eq (by decide) (by decide) (by decide), exec_put])
        | (rw [FLE_D_eq (by decide) (by decide) (by decide), exec_put])
        | (rw [FEQ_D_eq (by decide) (by decide) (by decide), exec_put])
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (fcmp op) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 hh4
    iapply (wp_fcmp (x := x') (f := f') s1 c2) $$ Hc
    iintro %v %hv
    rw [hs4]
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := (jResP_pop (v := a)).trans (jResP_to hpb) $$ R
    iapply (wp_cjTail (show A3 < 32 by decide) (show ZERO < 32 by decide) hF3
      (hr'.1.upd (show A3 ∈ callerSaved by decide) _) hf hls hd s3 hh4 c3
      (fun _ => ⟨rfl, by simp⟩) (fun _ => ⟨rfl, by simp⟩)) $$ Hj K KJ [] R HV
    iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1) (ty3.2.2.trans ty.2.2))
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht

end

end SafeJIT.Jit
