import SafeJIT.Jit.DblOps

/-!
# JIT code for unary operators with a feedback-based strategy

`genUnop` with the strategies `S_INT` (guarded inline integer code), `S_BOOL` (logical negation of a
guarded boolean) and `S_DOUBLE` (FP code, or a mere number check for `TONUM`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## `S_INT` -/

/-- The integer computation of the `S_INT` path (result in `A3`). -/
def unIArith (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then
    deoptIf BEQ A0 ZERO >>= fun _ => SUB A2 ZERO A0 >>= fun _ => SEXT_W A3 A2 >>= fun _ => deoptIf BNE A2 A3
  else if op = Op.INC ∨ op = Sep.Op.DEC then
    ADDI A2 A0 (if op = Op.INC then 1 else -1) >>= fun _ => ADDIW A3 A0 (if op = Op.INC then 1 else -1) >>=
      fun _ => deoptIf BNE A2 A3
  else if op = Op.BNOT then XORI A3 A0 (-1)
  else if op = Op.TONUM then ADDI A3 A0 0
  else pure ()

def unIG (op k : Nat) : JM Unit := guardInt A0 (k : Int) >>= fun _ => unIArith op

def unIA (op k : Nat) : JM Unit := unIG op k >>= fun _ => boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT

def unIN (k : Nat) : JM Unit :=
  guardInt A0 (k : Int) >>= fun _ => SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL

theorem exec_genUnopI {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hd : d = (k : Int) + 1) (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      exec (if op = Op.NOT then unIN k else unIA op k) i
        { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, if_true, e1, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)]
  by_cases hN : op = Op.NOT
  · simp only [if_pos hN, unIN, exec_bind]
  simp only [if_neg hN, unIA, unIG, unIArith, exec_bind]
  by_cases a1 : op = Sep.Op.NEG
  · simp only [if_pos a1, exec_bind]
  by_cases a2 : op = Op.INC ∨ op = Sep.Op.DEC
  · simp only [if_neg a1, if_pos a2, exec_bind]
  by_cases a3 : op = Op.BNOT
  · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
  by_cases a4 : op = Op.TONUM
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind, exec_pure]

theorem tyK_unIArith (op : Nat) : TyK (unIArith op) := by
  intro i s
  unfold unIArith
  repeat' split
  all_goals simp only [exec_bind, SafeJIT.Jit.SUB, SEXT_W, ADDIW, ADDI, XORI, exec_put,
    deoptIf_stype, deoptIf_ssrc, deoptIf_ltype, exec_pure]
  all_goals simp

theorem intRef_unIG (op k : Nat) (i : JIn) (s : JS) : IntRef s (exec (unIG op k) i s).2 := by
  simp only [unIG, exec_bind]
  obtain ⟨t1, t2, t3⟩ := tyK_unIArith op i (exec (guardInt A0 (k : Int)) i s).2
  exact (guardInt_int A0 k i s).trans (IntRef.ofEq t1 t2 t3)

section
variable [G : EngineGS]

theorem scr_ADDI {rd a : Nat} (imm : Int) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (ADDI rd a imm) :=
  ScrSeg.ir (op := fun u v => u + (BitVec.ofInt 12 v).signExtend 64) wp_ADDI hrd h1 h2 (ADDI_eq imm h1 h2)

theorem scr_ADDIW {rd a : Nat} (imm : Int) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (ADDIW rd a imm) :=
  ScrSeg.ir (op := fun u v => ((u + (BitVec.ofInt 12 v).signExtend 64).extractLsb' 0 32).signExtend 64)
    wp_ADDIW hrd h1 h2 (ADDIW_eq imm h1 h2)

theorem scr_XORI {rd a : Nat} (imm : Int) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (XORI rd a imm) :=
  ScrSeg.ir (op := fun u v => u ^^^ (BitVec.ofInt 12 v).signExtend 64) wp_XORI hrd h1 h2 (XORI_eq imm h1 h2)

theorem scr_SLTIU {rd a : Nat} (imm : Int) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (SLTIU rd a imm) :=
  ScrSeg.ir (op := fun u v => if u < (BitVec.ofInt 12 v).signExtend 64 then 1 else 0) wp_SLTIU hrd h1 h2
    (SLTIU_eq imm h1 h2)

theorem scr_unIArith (op : Nat) : ScrSeg (unIArith op) := by
  have bne : BrF3 BNE := by unfold BrF3; decide
  have beq : BrF3 BEQ := by unfold BrF3; decide
  have cA2 : A2 ∈ callerSaved := by decide
  have cA3 : A3 ∈ callerSaved := by decide
  unfold unIArith
  split
  · exact (ScrSeg.deoptIf beq (by decide) (by decide)).bind ((scr_SUB cA2 (by decide) (by decide) (by decide)).bind
      ((scr_SEXT_W cA3 (by decide) (by decide)).bind (ScrSeg.deoptIf bne (by decide) (by decide))))
  split
  · exact (scr_ADDI _ cA2 (by decide) (by decide)).bind ((scr_ADDIW _ cA3 (by decide) (by decide)).bind
      (ScrSeg.deoptIf bne (by decide) (by decide)))
  split
  · exact scr_XORI _ cA3 (by decide) (by decide)
  split
  · exact scr_ADDI _ cA3 (by decide) (by decide)
  · exact scr_pure

theorem scr_unIG (op k : Nat) : ScrSeg (unIG op k) :=
  (scr_guardInt (by decide) (by decide) (by decide)).bind (scr_unIArith op)

end

open Std.Do in
theorem unIG_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIG op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [unIG, unIArith] <;> simp_all

open Std.Do in
theorem unIA_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIA op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unIA
  exact @jm_bind_spec _ _ _ _ (@unIG_spec op k) (@intT_spec k) σ

open Std.Do in
theorem unIN_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIN k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unIN
  exact @jm_bind_spec _ _ _ _ (fun σ => guardInt_spec A0 (k : Int) σ)
    (fun σ => @jm_bind_spec _ _ (SLTIU A3 A0 1) _ (fun σ => by
      rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 k AT_BOOL) σ) σ) σ

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The `S_INT` arithmetic path after loading the operand. -/
theorem wp_unIA {op : Nat} {a : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (unIA op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (unIA op st.length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (unIA op st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold unIA at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (unIG_spec op st.length) (intT_spec k) hs hc
  subst hk
  have s1 := (ext_exec (unIG_spec op st.length) ε.i hs).sw
  have ir := intRef_unIG op st.length ε.i s
  have W := (scr_unIG op st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (unIG op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W
  rw [hs2]
  rw [exec_boxInt (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c1 ⊢
  have hC := CF.app' s1 (ws := boxWr A3 ++ sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    (by simp) (by rfl) (by rfl) c1
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  rw [show (boxWr A3).length = 3 from rfl] at cs
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KD
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩
    replace hf := hf.trans hf'
    iapply (wp_boxWr (show A3 < 32 by decide) (by decide) (by decide) cb) $$ Hc
    iintro !>
    have hv : IsNum (updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) A3) := by
      rw [show x' S2 = INT_BOX from hr'.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isNum _
    iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
      (by decide) cs (hr'.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
      (ls' := ls) (st' := st ++ [updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) A3])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
    · imodintro; iapply (isNum_valOk hv)
    iintro !> R
    unfold KF
    simp only [List.length_append, boxWr, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨((hr'.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_INT) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

/-- The `S_INT` logical negation after loading the operand. -/
theorem wp_unIN {a : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (unIN st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (unIN st.length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (unIN st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold unIN at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (fun σ => guardInt_spec A0 k σ)
    (fun σ => @jm_bind_spec _ _ (SLTIU A3 A0 1) _ (fun σ => by
      rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 k AT_BOOL) σ) σ) hs hc
  subst hk
  have s1 := (ext_exec (fun σ => guardInt_spec A0 (st.length : Int) σ) ε.i hs).sw
  have ir := guardInt_int A0 st.length ε.i s
  have W := (scr_guardInt (k := (st.length : Int)) (show A0 ∈ callerSaved by decide) (by decide) (by decide)).2
    (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (guardInt A0 (st.length : Int)) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W
  rw [hs2]
  rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put] at c1 ⊢
  rw [exec_boxBool (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by simp; omega) (by simp; omega)] at c1 ⊢
  have hC := CF.app' s1 (ws := [(Instr.sltiu (rg A3) (rg A0) (BitVec.ofInt 12 1)).encode] ++
    ([(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++
      sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))) (by simp) (by rfl) (by rfl) c1
  obtain ⟨ca, hC⟩ := Seg.append.1 hC
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KD
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩
    replace hf := hf.trans hf'
    iapply (wp_seg (fun s => by rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put])
      (fun s hs hc => wp_SLTIU (show A3 < 32 by decide) (show A0 < 32 by decide) hs hc)
      ca (Nat.le_of_lt (Seg.lt ca))) $$ Hc
    iintro !>
    simp only [List.length_cons, List.length_nil]
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    simp only []
    generalize hvd : (if x' A0 < BitVec.signExtend 64 (BitVec.ofInt 12 1) then (1 : BitVec 64) else 0) = v
    have hv : v = 0#64 ∨ v = 1#64 := by subst hvd; split <;> simp
    have e : updX (updX x' A3 v) A3 (updX x' A3 v A3 ||| updX x' A3 v S3) = updX x' A3 (v ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 v S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    have hv' : updX x' A3 (v ||| V_FALSE) A3 = v ||| V_FALSE := by simp [updX, A3]
    iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
      (by decide) cs (hr'.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
      (ls' := ls) (st' := st ++ [updX x' A3 (v ||| V_FALSE) A3])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hv))
    iintro !> R
    unfold KF
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨((hr'.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hv))

/-- Load the operand (stack slot `st.length`) into `A0`. -/
theorem wp_ld1 {n : Nat} {a : BitVec 64} (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 1 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = a⌝ -∗ jRes ε Φ ls (st ++ [a]) -∗ □ valOk a -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length), x', f⟩)
          {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a])).length := by simp; omega
  have hva : (ls ++ (st ++ [a]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    hC hr (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  iapply K $$ %_ %⟨(hr.scr _ _).upd (by decide) _, by simp [updX, A0]⟩ R Ha

/-- A unary operator with the `S_INT` strategy. -/
theorem wp_UnI {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genUnopI (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } :=
    StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length := by simp
  by_cases hN : op = Op.NOT
  · simp only [if_pos hN] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unIN_spec st.length σ) ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', -⟩ R #Ha
    rw [← hl]
    iapply (wp_unIN hr' hf hls hms hs1 c1) $$ Hj D K [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht
  · simp only [if_neg hN] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unIA_spec op st.length σ) ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', -⟩ R #Ha
    rw [← hl]
    iapply (wp_unIA hr' hf hls hms hs1 c1) $$ Hj D K [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht

end

/-! ## `S_BOOL` -/

def unBT (k : Nat) : JM Unit := XORI A3 A0 1 >>= fun _ => storeStack A3 (k : Int) AT_BOOL

def unB (k : Nat) : JM Unit := guardBool A0 (k : Int) >>= fun _ => unBT k

theorem exec_genUnopB {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_BOOL) (hd : d = (k : Int) + 1) (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      exec (unB k) i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_BOOL ≠ S_INT by decide, if_true, if_false, e1,
    loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    unB, unBT]

open Std.Do in
theorem xoriB_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ XORI A3 A0 1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rw [XORI_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ

open Std.Do in
theorem unBT_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unBT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unBT
  exact @jm_bind_spec _ _ _ _ (@xoriB_spec) (@storeStack_spec A3 k AT_BOOL) σ

open Std.Do in
theorem unB_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unB k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unB
  exact @jm_bind_spec _ _ _ _ (fun σ => guardBool_spec A0 (k : Int) σ) (@unBT_spec k) σ

theorem notB {v : BitVec 64} (h : v = V_TRUE ∨ v = V_FALSE) :
    (v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = V_TRUE ∨
      v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = V_FALSE) ∧
    IsSpecial (v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64) := by
  rcases h with rfl | rfl <;> (unfold IsSpecial V_TRUE V_FALSE ptrMask; decide)

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem tyV_bool {v : BitVec 64} : tyV (G := G) (HG := HG) AT_BOOL v ⊢ ⌜v = V_TRUE ∨ v = V_FALSE⌝ := by
  unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h rfl

/-- `XORI A3 A0 1; storeStack A3 k AT_BOOL` for a boolean in `A0`. -/
theorem wp_unBT {a : BitVec 64} (hr : RegsOk ε x ls) (hv : x A0 = a) (hb : a = V_TRUE ∨ a = V_FALSE)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (unBT st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (unBT st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold unBT at hc ⊢
  iintro #Hj K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => storeStack A3 (st.length : Int) AT_BOOL) (@xoriB_spec)
    (fun σ => storeStack_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (@xoriB_spec) ε.i hs).sw
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (XORI A3 A0 1) ε.i s).2 = s2 := ⟨_, rfl⟩
  have eT : s2.stype = s.stype ∧ s2.ssrc = s.ssrc ∧ s2.ltype = s.ltype := by
    subst hs2; rw [XORI_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put]; simp
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c1 ⊢
  rw [hs2] at c1 s1 ⊢
  have hC := CF.app' s1 (ws := sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl)
    (by rfl) c1
  iapply (wp_XORI (show A3 < 32 by decide) (show A0 < 32 by decide) hs c0) $$ Hc
  iintro !>
  rw [hs2, hv]
  simp only []
  obtain ⟨hb', hsp⟩ := notB hb
  generalize a ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = w at hb' hsp
  have hw : updX x A3 w A3 = w := by simp [updX, A3]
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
    (by decide) hC (hr.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
    (ls' := ls) (st' := st ++ [updX x A3 w A3])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
  · imodintro; rw [hw]; iapply (special_valOk hsp)
  iintro !> R
  unfold KF
  simp only [List.length_append, List.length_cons, List.length_nil]
  iapply K $$ %_ %f %ls %(st ++ [_]) %⟨((hr.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s) (t := AT_BOOL) (by simp [eT.1]) (by simp [eT.2.1]) (by simp [eT.2.2]))
  isplit
  · iexact Ht
  · rw [hw]; iapply (tyV_triv (by decide) (fun _ => hb'))

/-- The `S_BOOL` negation after loading the operand into `A0`. -/
theorem wp_unB {a : BitVec 64} (hr : RegsOk ε x ls) (hv : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (unB st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (unB st.length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (unB st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold unB at hc ⊢
  obtain ⟨cg, cj⟩ := CF.bind (f := fun _ => unBT st.length)
    (fun σ => guardBool_spec A0 (st.length : Int) σ) (fun σ => @unBT_spec st.length σ) hs hc
  have hsg := (ext_exec (fun σ => guardBool_spec A0 (st.length : Int) σ) ε.i hs).sw
  simp only [exec_bind] at cj ⊢
  iintro #Hj D K #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  by_cases hb : s.stype.getD st.length 0 = AT_BOOL
  · have e := exec_guardBool_triv (r := A0) (i := ε.i) (s := s) (k := (st.length : Int)) (by simpa using hb)
    simp only [e] at cj ⊢
    ihave #Ha := tyOk_getS (s := s) (ls := ls) (st := st ++ [a]) (k := st.length) (v := a) (by simp) $$ Ht
    rw [hb]
    ihave %hab := tyV_bool $$ Ha
    iapply (wp_unBT hr hv hab hf hls hms hs cj) $$ Hj K [] R HV
    iapply tyOk_pop $$ Ht
  · iapply (wp_guardBool (x := x) (f := f) (show A0 < 32 by decide) (by simpa using hb) hr.1
      hr.2.2.2.2.1 hs cg) $$ Hc
    iintro !>
    rw [hv]
    split
    · rename_i hbv
      iapply (wp_unBT (hr.upd (show T0 ∈ callerSaved by decide) 1) (by rw [updX_ne _ _ _ _ (by decide)]; exact hv) hbv hf hls hms
        hsg cj) $$ Hj K [] R HV
      iapply (tyOk_refined (guardBool_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun _ => hbv))
    · unfold KD
      iapply D $$ %(Ext.guards_ne (ext_exec (fun σ => @unBT_spec st.length σ) ε.i hsg)
        (guardBool_guards (by simpa using hb) cg)) %_ %f %⟨hr.upd (show T0 ∈ callerSaved by decide) 0, hf⟩ R

/-- A unary operator with the `S_BOOL` strategy. -/
theorem wp_UnB {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_BOOL)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genUnopB (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } :=
    StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length := by simp
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unB_spec st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', hv⟩ R #Ha
  rw [← hl]
  iapply (wp_unB hr' hv hf hls hms hs1 c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

end

/-! ## `S_DOUBLE` -/

def dUOp (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then FNEG_D FT0 FT0
  else ADDI T0 ZERO 1 >>= fun _ => FCVT_D_W FT1 T0 >>= fun _ =>
    if op = Op.INC then FADD_D FT0 FT0 FT1 else FSUB_D FT0 FT0 FT1

def dUX (op k : Nat) : JM Unit := loadDouble FT0 (k : Int) >>= fun _ => (dUOp op >>= fun _ => FMV_X_D A3 FT0)

def dUA (op k : Nat) : JM Unit := dUX op k >>= fun _ => dblT k

/-- The `TONUM` check for a value not statically known to be a number. -/
def dNC : JM Unit := SRLI T0 A0 48 >>= fun _ => deoptIf BLTU S4 T0

theorem exec_genUnopDA {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (hT : op ≠ Op.TONUM) (hd : d = (k : Int) + 1) :
    exec (genUnop pc op d) i s = exec (dUA op k) i s := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide,
    show S_DOUBLE ≠ S_BOOL by decide, if_true, if_false, e1, if_neg hT, dUA, dUX, dUOp, dblT]
  by_cases hN : op = Sep.Op.NEG
  · simp only [if_pos hN, exec_bind]
  by_cases hI : op = Op.INC
  · simp only [if_neg hN, if_pos hI, exec_bind]
  · simp only [if_neg hN, if_neg hI, exec_bind]

theorem exec_genUnopDN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (hT : op = Op.TONUM) (hd : d = (k : Int) + 1)
    (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      if s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE then ((), s)
      else exec dNC i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide,
    show S_DOUBLE ≠ S_BOOL by decide, if_true, if_false, e1, if_pos hT, stypeAt, exec_get, Int.toNat_natCast,
    exec_pure]
  by_cases hb : s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE
  · simp only [if_pos hb, exec_pure]
  · simp only [if_neg hb, exec_bind, loadStack_exec, dNC,
      exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega)
        (by omega)]

open Std.Do in
theorem dUOp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dUOp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dUOp; split
  · exact put_spec _ σ
  · refine @jm_bind_spec _ _ _ _ (fun σ => by
      rw [ADDI_eq 1 (show T0 < 32 by decide) (show ZERO < 32 by decide)]; exact put_spec _ σ)
      (@jm_bind_spec _ _ _ _ (fun σ => put_spec _ σ) (fun σ => ?_)) σ
    split <;> exact put_spec _ σ

open Std.Do in
theorem dUX_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dUX op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dUX
  exact @jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int))
    (@jm_bind_spec _ _ _ _ (@dUOp_spec op) (fun σ => put_spec _ σ)) σ

open Std.Do in
theorem dNC_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dNC ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dNC
  exact @jm_bind_spec _ _ _ _ (fun σ => by
    rw [SRLI_eq (show T0 < 32 by decide) (show A0 < 32 by decide) (by decide)]; exact put_spec _ σ)
    (fun σ => deoptIf_spec _ _ _ σ) σ

theorem tyK_dUX (op k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    (exec (dUX op k) i s).2.stype = s.stype ∧ (exec (dUX op k) i s).2.ssrc = s.ssrc ∧
      (exec (dUX op k) i s).2.ltype = s.ltype := by
  simp only [dUX, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s hn
  have hc : TyK (dUOp op >>= fun _ => FMV_X_D A3 FT0) := by
    refine TyK.bind ?_ (fun _ => tyK_put _)
    unfold dUOp; split
    · exact tyK_put _
    · refine TyK.bind (tyK_put _) (fun _ => TyK.bind (tyK_put _) (fun _ => ?_))
      split <;> exact tyK_put _
  obtain ⟨c1, c2, c3⟩ := hc i (exec (loadDouble FT0 (k : Int)) i s).2
  simp only [exec_bind] at c1 c2 c3
  exact ⟨c1.trans a1, c2.trans a2, c3.trans a3⟩

theorem tyK_dNC (i : JIn) (s : JS) :
    (exec dNC i s).2.stype = s.stype ∧ (exec dNC i s).2.ssrc = s.ssrc ∧ (exec dNC i s).2.ltype = s.ltype := by
  simp only [dNC, exec_bind, SRLI, exec_put, deoptIf_stype, deoptIf_ssrc, deoptIf_ltype]
  simp

section
variable [G : EngineGS]

theorem scr_dUOp (op : Nat) : ScrSeg (dUOp op) := by
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  unfold dUOp
  split
  · exact scr_fr h0 (fun σ => by rw [FNEG_D_eq (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FNEG_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide) hs hc)
  · refine (scr_ADDI 1 (show T0 ∈ callerSaved by decide) (by decide) (by decide)).bind
      ((scr_FCVT_D_W (Or.inr rfl) (by decide) (by decide)).bind ?_)
    split
    · exact scr_fr h0 (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
        (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)
    · exact scr_fr h0 (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
        (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)

theorem scr_dNC : ScrSeg dNC :=
  (scr_SRLI (show T0 ∈ callerSaved by decide) (by decide) (by decide) (by decide)).bind
    (ScrSeg.deoptIf (by unfold BrF3; decide) (by decide) (by decide))

end

section
variable [G : EngineGS] [HG : HeapGS]

theorem scrR_dUX {op k : Nat} {ls st : List (BitVec 64)} (hk : k < st.length) : ScrR ls st (dUX op k) :=
  (scrR_ldD (Or.inl rfl) hk).bind (((scr_dUOp op).bind (scr_FMV_X_D (by decide) (by decide) (by decide))).toR ls st)

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- A unary arithmetic operator (not `TONUM`) with the `S_DOUBLE` strategy. -/
theorem wp_UnDA {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (hT : op ≠ Op.TONUM)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [exec_Un ho1 ho2 hfb] at hc ⊢
  simp only [exec_genUnopDA (k := st.length) (d := (st ++ [a]).length) (i := ε.i) (s := s) h1 hT (by simp)]
    at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrR_dUX (op := op) (ls := ls) (st := st ++ [a]) (k := st.length) (by simp)
  unfold dUA at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dUX_spec op st.length) (@dblT_spec st.length) hs hc
  have s1 := (ext_exec (@dUX_spec op st.length) ε.i hs).sw
  have eT := ext_exec (@dblT_spec st.length) ε.i s1
  have ty := tyK_dUX op st.length ε.i s (by omega)
  have W := hX.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dUX op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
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
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

/-- `TONUM` with the `S_DOUBLE` strategy: at most a check that the operand is a number. -/
theorem wp_UnDN {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (hT : op = Op.TONUM)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genUnopDN (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 hT (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  by_cases hb : s.stype.getD st.length 0 = AT_INT ∨ s.stype.getD st.length 0 = AT_DOUBLE
  · simp only [if_pos hb]
    unfold KF
    iapply K $$ %x %f %ls %(st ++ [a]) %⟨hr, hf, hls, by simp⟩ Ht R HV
  simp only [if_neg hb] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } :=
    StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length := by simp
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @dNC_spec σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  have ty := tyK_dNC ε.i { s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) }
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', -⟩ R #-
  rw [← hl]
  iapply (scr_dNC.2 (Φ := Φ) (f := f) hs1 c1 hr') $$ Hc
  isplit
  · iintro %x'' %f'' %⟨hr'', hf'', hg⟩
    unfold KD
    iapply D $$ %hg %x'' %f'' %⟨hr'', hf.trans hf''⟩ R
  · iintro %x'' %f'' %⟨hr'', hf''⟩
    unfold KF
    iapply K $$ %x'' %f'' %ls %(st ++ [a]) %⟨hr'', hf.trans hf'', hls, by simp⟩ [] R HV
    iapply (tyOk_congr (s := s) ty.1 ty.2.1 ty.2.2)
    iexact Ht

/-- Any unary operator, whatever the strategy. -/
theorem wp_Un {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  by_cases h1 : strategy ε.i pc = S_INT
  · iapply (wp_UnI ho1 ho2 hfb h1 hr hf hls hms hs hc) $$ Hj D K Ht R HV
  by_cases h2 : strategy ε.i pc = S_BOOL
  · iapply (wp_UnB ho1 ho2 hfb h2 hr hf hls hms hs hc) $$ Hj D K Ht R HV
  by_cases h3 : strategy ε.i pc = S_DOUBLE
  · by_cases hT : op = Op.TONUM
    · iapply (wp_UnDN ho1 ho2 hfb h3 hT hr hf hls hms hs hc) $$ Hj D K Ht R HV
    · iapply (wp_UnDA ho1 ho2 hfb h3 hT hr hf hls hms hs hc) $$ Hj D K Ht R HV
  · iapply (wp_UnG ho1 ho2 hfb h1 h2 h3 hr hf hls hms hs hc) $$ Hj K Ht R HV

end

end SafeJIT.Jit
