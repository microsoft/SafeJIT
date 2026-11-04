import JuicySteak.Jit.IntOps

/-!
# JIT code for binary operators with the `S_DOUBLE` strategy

Both operands are converted to doubles (`loadDouble`), combined with an FP instruction, and the result
is either stored as a canonicalized double, boxed as a boolean, or fused with a conditional jump.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem fkeep_updF {f : Nat → BitVec 64} {r : Nat} (h : r = FT0 ∨ r = FT1) (v : BitVec 64) :
    FKeep f (updF f r v) := by
  intro j hj
  have : j ≠ r := by rcases h with rfl | rfl <;> simp only [FT0, FT1] <;> omega
  simp [updF, this]

/-- The part of `loadDouble fr k` after loading the slot into `T1`, given the static type `t` of the slot. -/
def ldRest (fr t : Nat) : JM Unit :=
  if t = AT_INT then SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1
  else if t = AT_DOUBLE then FMV_D_X fr T1
  else SRLI T0 T1 48 >>= fun _ => branchFwd BNE T0 S4 >>= fun g =>
    (SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1) >>= fun _ => jumpFwd >>= fun j => patchHere g >>= fun _ =>
    (deoptIf BGEU T0 S4 >>= fun _ => FMV_D_X fr T1) >>= fun _ => patchHere j

theorem exec_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    exec (loadDouble fr (k : Int)) i s =
      exec (ldRest fr (s.stype.getD k 0)) i
        { s with buf := s.buf ++ ldxCode T1 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  simp only [loadDouble, exec_bind, loadStack_exec,
    exec_LDX (show T1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega)
      (by omega), stypeAt, exec_get, Int.toNat_natCast, exec_pure]
  generalize s.stype.getD k 0 = t
  simp only [ldRest]
  by_cases hA : t = AT_INT
  · simp only [if_pos hA, exec_bind]
  by_cases hB : t = AT_DOUBLE
  · simp only [if_neg hA, if_pos hB, exec_bind]
  · simp only [if_neg hA, if_neg hB, exec_bind]

section
variable [G : JuicyGS]

open Std.Do in
/-- A single instruction with an arbitrary effect on the registers that keeps `RegsOk`/`FKeep`. -/
theorem ScrSeg.gen {m : JM Unit}
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (F : (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) × (Nat → BitVec 64))
    (hF : ∀ {ε : JEnv} {x f : Nat → BitVec 64}, RegsOk ε x → RegsOk ε (F x f).1 ∧ FKeep f (F x f).2)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, (F x f).1, (F x f).2⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m := by
  refine ⟨hsp, ?_⟩
  intro ε Φ q s x f hs hc hr
  iintro #Hc K
  iapply (hw hs hc) $$ Hc
  iintro !>
  icases K with ⟨-, K⟩
  iapply K $$ %_ %_ %(hF (f := f) hr)

open Std.Do in
theorem scr_fr {m : JM Unit} {rd : Nat} (hrd : rd = FT0 ∨ rd = FT1)
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (g : (Nat → BitVec 64) → BitVec 64)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, x, updF f rd (g f)⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m :=
  ScrSeg.gen hsp (fun x f => (x, updF f rd (g f))) (fun hr => ⟨hr, fkeep_updF hrd _⟩) hw

theorem scr_fx {X : Nat → Nat → Nat → JM Unit} {op : BitVec 64 → BitVec 64 → BitVec 64} {rd a b : Nat}
    (hR : FXRule (G := G) X op) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    {w : W} (he : X rd a b = put w) : ScrSeg (X rd a b) :=
  ScrSeg.gen (fun σ => by rw [he]; exact put_spec _ σ) (fun x f => (updX x rd (op (f a) (f b)), f))
    (fun hr => ⟨hr.upd hrd _, fun _ _ => rfl⟩) (fun hs hc => hR h1 h2 h3 hs hc)

theorem scr_FCVT_D_W {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FCVT_D_W rd a) :=
  ScrSeg.gen (fun σ => by rw [FCVT_D_W_eq h1 h2]; exact put_spec _ σ)
    (fun x f => (x, updF f rd (riscv_i32ToF64 0#3 ((x a).extractLsb' 0 32)).2))
    (fun hr => ⟨hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FCVT_D_W (E := ⊤) h1 h2 hs hc)

theorem scr_FMV_D_X {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_D_X rd a) :=
  ScrSeg.gen (fun σ => by rw [FMV_D_X_eq h1 h2]; exact put_spec _ σ) (fun x f => (x, updF f rd (x a)))
    (fun hr => ⟨hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FMV_D_X (E := ⊤) h1 h2 hs hc)

theorem scr_FMV_X_D {rd a : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_X_D rd a) :=
  ScrSeg.gen (fun σ => by rw [FMV_X_D_eq h1 h2]; exact put_spec _ σ) (fun x f => (updX x rd (f a), f))
    (fun hr => ⟨hr.upd hrd _, fun _ _ => rfl⟩) (fun hs hc => wp_FMV_X_D (E := ⊤) h1 h2 hs hc)

theorem scr_SRLI {rd a : Nat} {sh : Int} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32)
    (h : 0 ≤ sh ∧ sh < 64) : ScrSeg (SRLI rd a sh) :=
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
variable [G : JuicyGS]

/-- `canonNan A3` leaves a number (in the sense of `IsNum`) in `A3`. -/
theorem wp_canonNan {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hS2 : x S2 = INT_BOX) (hs : StW s) (hc : CF i q s (exec (canonNan A3) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (∀ v, Iris.BI.BIBase.pure (IsNum v) -∗
        WP (AExpr.run ⟨ipc B (exec (canonNan A3) i s).2.buf.length, updX x A3 v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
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
variable [G : JuicyGS] [HG : HeapGS]

open Std.Do in
/-- Like `ScrSeg`, but the code may also read the frame `ls ++ st`. -/
def ScrR (ls st : List (BitVec 64)) (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64},
    ls.length = ε.i.fc.nlocals → st.length ≤ ε.i.fc.maxStack →
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x →
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ∧ FKeep f f') -∗
          jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem ScrSeg.toR {m : JM Unit} (h : ScrSeg m) (ls st : List (BitVec 64)) : ScrR ls st m := by
  refine ⟨h.1, ?_⟩
  intro ε Φ q s x f _ _ hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (h.2 (Φ := Φ) (f := f) hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %h R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %h R

theorem ScrR.bind {ls st : List (BitVec 64)} {m1 m2 : JM Unit} (h1 : ScrR ls st m1) (h2 : ScrR ls st m2) :
    ScrR ls st (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ), ?_⟩
  intro ε Φ q s x f hl hm hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m2) h1.1 h2.1 hs hc
  have hs1 := (ext_exec h1.1 ε.i hs).sw
  simp only [exec_bind] at c1 ⊢
  iintro #Hj R K
  iapply (h1.2 hl hm hs c0 hr) $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr', hf', Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    iapply (h2.2 (f := f') hl hm hs1 c1 hr') $$ Hj R
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩ R
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b, c⟩ R
    · iintro %x'' %f'' %⟨a, b⟩ R
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b⟩ R

/-- `loadDouble fr k` for an operand-stack slot `k`. -/
theorem scrR_ldD {fr k : Nat} {ls st : List (BitVec 64)} (hfr : fr = FT0 ∨ fr = FT1) (hk : k < st.length) :
    ScrR ls st (loadDouble fr (k : Int)) := by
  refine ⟨fun σ => loadDouble_spec _ _ σ, ?_⟩
  intro ε Φ q s x f hl hm hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, -, -, hnl, hmx⟩ := hp
  rw [exec_loadDouble fr k ε.i s (by omega)] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ ldxCode T1 S1 (((ε.i.fc.nlocals : Int) + k) * 8) } :=
    StW.app hs (by simp) rfl rfl
  have hR := scr_ldRest (t := s.stype.getD k 0) hfr
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hR.1 ε.i hs1) hc
  have hC := CF.app hs rfl c0
  have hj : ε.i.fc.nlocals + k < (ls ++ st).length := by simp; omega
  iapply (wp_ldF (ls := ls) (st := st) (j := ε.i.fc.nlocals + k) (show T1 < 32 by decide) hC hr
    (by push_cast; rfl) hj (by omega)) $$ Hj R
  iintro !> R #-
  have hr1 := (hr.scr S1 (((ε.i.fc.nlocals : Int) + k) * 8)).upd (j := T1) (by decide) (ls ++ st)[ε.i.fc.nlocals + k]
  rw [show s.buf.length + (ldxCode T1 S1 (((ε.i.fc.nlocals : Int) + k) * 8)).length =
    ({ s with buf := s.buf ++ ldxCode T1 S1 (((ε.i.fc.nlocals : Int) + k) * 8) } : JS).buf.length by simp]
  iapply (hR.2 (Φ := Φ) (f := f) hs1 c1 hr1) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %h R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %h R

end

/-! ## The arithmetic path -/

def isDArith (op : Nat) : Prop := op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV

def dOp (op : Nat) : JM Unit :=
  if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1 else if op = Op.SUB then FSUB_D FT0 FT0 FT1
  else if op = Op.MUL then FMUL_D FT0 FT0 FT1 else FDIV_D FT0 FT0 FT1

def dblL (k : Nat) : JM Unit := loadDouble FT0 (k : Int) >>= fun _ => loadDouble FT1 ((k + 1 : Nat) : Int)

def dblX (op k : Nat) : JM Unit := dblL k >>= fun _ => (dOp op >>= fun _ => FMV_X_D A3 FT0)

def dblT (k : Nat) : JM Unit := canonNan A3 >>= fun _ => storeStack A3 (k : Int) AT_DOUBLE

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

theorem tyK_ldRest (fr t : Nat) : TyK (ldRest fr t) := by
  intro i s
  unfold ldRest
  repeat' split
  all_goals simp only [exec_bind, SEXT_W, ADDIW, FCVT_D_W, FMV_D_X, SRLI, exec_put, exec_branchFwd,
    exec_jumpFwd, exec_patchHere, exec_patchTo, deoptIf_stype, deoptIf_ssrc, deoptIf_ltype]
  all_goals simp

theorem tyK_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    (exec (loadDouble fr (k : Int)) i s).2.stype = s.stype ∧ (exec (loadDouble fr (k : Int)) i s).2.ssrc = s.ssrc ∧
      (exec (loadDouble fr (k : Int)) i s).2.ltype = s.ltype := by
  rw [exec_loadDouble fr k i s hn]
  exact tyK_ldRest _ _ _ _

theorem tyK_dblX (op k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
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

theorem tyK_canonNan (i : JIn) (s : JS) :
    (exec (canonNan A3) i s).2.stype = s.stype ∧ (exec (canonNan A3) i s).2.ssrc = s.ssrc ∧
      (exec (canonNan A3) i s).2.ltype = s.ltype := by
  simp [canonNan, exec_bind, LUI, SLLI, exec_branchFwd, exec_patchHere, exec_patchTo]

section
variable [G : JuicyGS]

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
variable [G : JuicyGS] [HG : HeapGS]

theorem scrR_dblL {k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrR ls st (dblL k) :=
  (scrR_ldD (Or.inl rfl) (by omega)).bind (scrR_ldD (Or.inr rfl) hk)

theorem scrR_dblX {op k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrR ls st (dblX op k) :=
  (scrR_dblL hk).bind (((scr_dOp op).bind (scr_FMV_X_D (by decide) (by decide) (by decide))).toR ls st)

end

open Std.Do in
theorem dblT_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (canonNan A3) (storeStack A3 (k : Int) AT_DOUBLE) (@canonNan_spec A3)
    (@storeStack_spec A3 (k : Int) AT_DOUBLE) σ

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

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- An arithmetic binary operator with the `S_DOUBLE` strategy. -/
theorem wp_BinDA {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (ha : isDArith op)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  have hn : ¬ binFused ε.i pc op := fun h => by have := h.1; simp [isDArith_nc ha] at this
  rw [exec_BinN hb hfb hn] at hc ⊢
  simp only [exec_genBinopDA (k := st.length) (d := (st ++ [a, b]).length) (br := none) (i := ε.i) (s := s)
    h1 ha (by simp <;> omega)] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrR_dblX (op := op) (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblA at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblX_spec op st.length) (@dblT_spec st.length) hs hc
  have s1 := (ext_exec (@dblX_spec op st.length) ε.i hs).sw
  have eT := ext_exec (@dblT_spec st.length) ε.i s1
  have ty := tyK_dblX op st.length ε.i s (by omega)
  have W := hX.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblX op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KD
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    replace hf := hf.trans hf'
    unfold dblT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@canonNan_spec A3) (@storeStack_spec A3 (st.length : Int) AT_DOUBLE) s1 c1
    have s3 := (ext_exec (@canonNan_spec A3) ε.i s1).sw
    have ty3 := tyK_canonNan ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (canonNan A3) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3
    iapply (wp_canonNan (x := x') (f := f') hr'.2.2.2.1 s1 c2) $$ Hc
    iintro !> %v %hv
    rw [hs4]
    rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c3 ⊢
    have hC := CF.app' s3 (ws := sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
      (by simp) (by rfl) (by rfl) c3
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jRes_pop $$ R
    have hv' : updX x' A3 v A3 = v := by simp [updX, A3]
    iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
      (by decide) hC (hr'.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
      (ls' := ls) (st' := st ++ [updX x' A3 v A3])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
    · imodintro; rw [hv']; iapply (isNum_valOk hv)
    iintro !> R
    unfold KF
    simp only [List.length_append]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨((hr'.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (s := s4) (t := AT_DOUBLE) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1)
        (ty3.2.2.trans ty.2.2))
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

end JuicySteak.Jit
