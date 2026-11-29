import SafeJIT.RV.Jit.Intf.Dispatch
import SafeJIT.RV.Jit.StepSt
import SafeJIT.RV.Jit.Heads

set_option linter.unusedSectionVars false

/-!
# The dispatch: the code of every step of the main loop

The code of step `m` is the flush of the pending slots the op can't take (`St.fw1`), the op's code
(from `St.sP` to `St.S1`), the flush before a following merge point (`St.fw3`) and the deopt stub.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section VK
variable {i : JIn} {sty : List Nat} {pc op : Nat} {d : Int}

macro "vkcf" : tactic => `(tactic| (simp only [collectsFeedback, isBinop, Op.ADD, Op.SNE, Op.NEG, Op.DEC,
  Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH, Op.JMP, Op.CALL, Op.RETURN, Op.NEW_ARRAY, decide_eq_true_eq, Bool.or_eq_true,
  Bool.decide_or, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at *; omega))
macro "vkop" : tactic => `(tactic| (simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
  Op.GET_GLOBAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
  Op.JMP, Op.CALL, Op.RETURN, Op.NEW_ARRAY, isBinop, Op.ADD, Op.SNE, decide_eq_true_eq, Bool.and_eq_true] at *; omega))

instance (i : JIn) (pc op : Nat) : Decidable (binFused i pc op) := by unfold binFused; infer_instance

theorem vkF_nofb (h : collectsFeedback op ∧ fbAt i pc = 0) : vkF i sty pc op d = -1 := by
  unfold vkF; rw [if_pos h]
theorem vkF_simple (h : op ≤ 7) : vkF i sty pc op d = d := by
  unfold vkF; rw [if_neg (fun h' => by have := h'.1; revert this; vkcf), if_pos (by vkop)]
theorem vkF_cj (h : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE) (hfb : fbAt i pc ≠ 0) :
    vkF i sty pc op d = if strategy i pc = S_BOOL ∨ strategy i pc = S_INT ∨ sty.getD (d - 1).toNat 0 = AT_BOOL
      then 1 else -1 := by
  unfold vkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by vkop), if_pos h]
theorem vkF_arr (h : op = Op.GET_ELEM ∨ op = Op.SET_ELEM ∨ op = Op.GET_LENGTH) (hfb : fbAt i pc ≠ 0) :
    vkF i sty pc op d = if strategy i pc = S_ARRAY then d else -1 := by
  unfold vkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by vkop), if_neg (by vkop), if_pos h]
theorem vkF_m1 (h : op = Op.JMP ∨ op = Op.CALL ∨ op = Op.RETURN ∨ op = Op.NEW_ARRAY ∨ (42 ≤ op ∧ op ≤ 44)) :
    vkF i sty pc op d = -1 := by
  unfold vkF; rw [if_neg (fun h' => by have := h'.1; revert this; vkcf), if_neg (by vkop), if_neg (by vkop),
    if_neg (by vkop), if_pos h]
theorem vkF_bin (h1 : 8 ≤ op) (h2 : op ≤ 26) (hfb : fbAt i pc ≠ 0) :
    vkF i sty pc op d = if strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE then -1
      else if binFused i pc op then 2 else d := by
  have e : opSize op = 1 := by unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  unfold vkF binFused; rw [e, if_neg (fun h' => hfb h'.2), if_neg (by vkop), if_neg (by vkop), if_neg (by vkop),
    if_neg (by vkop), if_pos (by vkop)]
  rfl
theorem vkF_un (h1 : 27 ≤ op) (h2 : op ≤ 32) (hfb : fbAt i pc ≠ 0) :
    vkF i sty pc op d = if strategy i pc = S_INT ∨ strategy i pc = S_BOOL ∨ strategy i pc = S_DOUBLE then d
      else -1 := by
  unfold vkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by vkop), if_neg (by vkop), if_neg (by vkop),
    if_neg (by vkop), if_neg (by vkop)]
end VK

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_BinDA.Stmt]
variable [Holds SafeJIT.Jit.wp_BinDC.Stmt]
variable [Holds SafeJIT.Jit.wp_BinDF.Stmt]
variable [Holds SafeJIT.Jit.wp_BinGF.Stmt]
variable [Holds SafeJIT.Jit.wp_BinGN.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIA.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIC.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIF.Stmt]
variable [Holds SafeJIT.Jit.wp_CALL.Stmt]
variable [Holds SafeJIT.Jit.wp_CJ.Stmt]
variable [Holds SafeJIT.Jit.wp_CONST.Stmt]
variable [Holds SafeJIT.Jit.wp_DUP.Stmt]
variable [Holds SafeJIT.Jit.wp_DUP2.Stmt]
variable [Holds SafeJIT.Jit.wp_GE.Stmt]
variable [Holds SafeJIT.Jit.wp_GEG.Stmt]
variable [Holds SafeJIT.Jit.wp_GET_GLOBAL.Stmt]
variable [Holds SafeJIT.Jit.wp_GET_LOCAL.Stmt]
variable [Holds SafeJIT.Jit.wp_GL.Stmt]
variable [Holds SafeJIT.Jit.wp_GLG.Stmt]
variable [Holds SafeJIT.Jit.wp_GP.Stmt]
variable [Holds SafeJIT.Jit.wp_JMP.Stmt]
variable [Holds SafeJIT.Jit.wp_NA.Stmt]
variable [Holds SafeJIT.Jit.wp_NO.Stmt]
variable [Holds SafeJIT.Jit.wp_NOFB.Stmt]
variable [Holds SafeJIT.Jit.wp_RETURN.Stmt]
variable [Holds SafeJIT.Jit.wp_SE.Stmt]
variable [Holds SafeJIT.Jit.wp_SEG.Stmt]
variable [Holds SafeJIT.Jit.wp_SET_GLOBAL.Stmt]
variable [Holds SafeJIT.Jit.wp_SET_LOCAL.Stmt]
variable [Holds SafeJIT.Jit.wp_SP.Stmt]
variable [Holds SafeJIT.Jit.wp_Un.Stmt]
variable [Holds SafeJIT.Jit.wp_UnG.Stmt]
variable [Holds SafeJIT.Jit.wp_flushBelow.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stub.Stmt]
variable [Holds SafeJIT.Jit.wp_checkFacts.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

theorem jCtx_facts {ε : JEnv} {Φ : Byte → IP} :
    jCtx ε Φ ⊢ ⌜(compile ε.i).failed = false ∧ ε.i.fc.CodeWF ∧ ε.i.fc.TgtWF ε.i.tgts⌝ := by
  iintro #Hj
  ihave %hp := jCtx_pure $$ Hj
  obtain ⟨hok, hfc, hwf, htg, htg'⟩ := hp
  ipureintro; rw [hfc, htg']; exact ⟨hok, hwf, htg⟩

omit G HG in
theorem CodeWF.pc32 {m : FnCode} (h : m.CodeWF) {pc : Nat} (hpc : pc < m.len) : pc < 2 ^ 31 := by
  have := h.2.1; omega
omit G HG in
theorem cwf_nl {m : FnCode} (h : m.CodeWF) : m.nlocals < 2 ^ 20 := by
  have := h.2.2.1; omega
omit G HG in
theorem cwf_ms {m : FnCode} (h : m.CodeWF) {pc n : Nat} (hd : m.depthAt pc = n) : n ≤ m.maxStack := by
  have := (h.2.2.2.2.2 pc (by omega)).2.2.2.1
  rw [hd, Int.toNat_natCast] at this; exact this

/-- Change the pending base of `jResP` when nothing (else) is pending. -/
theorem jResP_re {pk pk' : List Nat} {pa pa' : List (BitVec 64)} {P P' : Nat} {x : Nat → BitVec 64}
    (hk : pk = pk') (ha : pa = pa') (h : P = P' ∨ (st.length ≤ P ∧ st.length ≤ P')) :
    jResP ε Φ pk pa P x ls st ⊢ jResP ε Φ pk' pa' P' x ls st := by
  subst hk ha
  rcases h with rfl | ⟨h1, h2⟩
  · iintro R; iexact R
  · exact (jResP_to h1).trans (jResP_of h2)

theorem KD_of_KDP {q : Nat} {s p : JS} (h : st.length ≤ p.pb) : KDP ε Φ q s p ls st ⊢ KD ε Φ q s ls st := by
  unfold KDP KD
  iintro K %hg %x %f %hr R
  ihave R := jResP_of (pk := p.pkind) (pa := p.parg) (x := x) h $$ R
  iapply K $$ %hg %x %f %hr R

/-- The deopt stub of step `m`: it materializes the slots pending at the op's start. -/
theorem KDP_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len)
    (hd : ε.i.fc.depthAt (traj ε.i m).1 = st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hR : ε.Reach ⟨(traj ε.i m).1, ls, st⟩) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ ((St.S3 ε.i m).buf.length + 1) (St.S1 ε.i m) (St.sP ε.i m) ls st := by
  iintro #Hj
  ihave %hp := jCtx_facts $$ Hj
  obtain ⟨hok, hwf, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, hG, -⟩ := step_code hok hwf m hpc hd'
  unfold KDP
  iintro %hg %x %f %⟨hr, hf⟩ R
  obtain ⟨hN, ho1, ho2, -, -, hseg⟩ := hG hg
  rw [St.stub_eq ε.i m (cwf_nl hwf)] at hN hseg
  generalize eF : flushW ε.i.fc.nlocals (St.sP ε.i m).pkind (St.sP ε.i m).parg (St.sP ε.i m).pb
    (min (ε.i.fc.depthAt (traj ε.i m).1 - (St.sP ε.i m).pb).toNat NPOOL) = FW at hN hseg
  have hC := (Seg.cons.1 hseg).2
  simp only [List.append_eq] at hC
  rw [List.append_assoc, List.append_assoc, Seg.append, ← List.append_assoc] at hC
  obtain ⟨hF, hC⟩ := hC
  simp only [List.length_append, List.length_cons, List.length_nil] at hN
  rw [show (traj ε.i (m + 1)).2.buf.length - 1 = (St.S3 ε.i m).buf.length + 1 + FW.length +
    (liCode T0 (traj ε.i m).1).length + (liCode T1 (ε.i.fc.depthAt (traj ε.i m).1)).length by omega]
    at ho1 ho2 hC
  subst eF
  iapply (wp_flushBelow hF hr hls (by omega) (cwf_ms hwf hd)) $$ Hj R
  iintro %x' %hx' R
  ihave R := jResP_to (by split <;> omega) $$ R
  have hr' : RegsOk ε x' ls := hr.agree (fun j hj => hx' j (by rintro rfl; exact hj (by decide))
    (by rintro rfl; exact hj (by decide)))
  iapply (wp_stub hr' hf hpc hd hls hC ho1 ho2 hR) $$ Hj R

/-- The code after the merge-point flush falls through to step `m + 1`. -/
theorem KS3_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = n) :
    ⊢ jCtx ε Φ -∗ SS ε Φ (m + 1) -∗ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
      ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n ∧
        ε.Reach ⟨(traj ε.i (m + 1)).1, ls, st⟩⌝ -∗
      tyOk (St.S1 ε.i m) ls st -∗
      jResP ε Φ (St.S1 ε.i m).pkind (St.S1 ε.i m).parg (St.S3 ε.i m).pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B (St.S3 ε.i m).buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #HS %x %f %ls %st %⟨hr, hf, hls, hst, hrc⟩ #Ht R HV
  ihave %hp := jCtx_facts $$ Hj
  obtain ⟨hok, hwf, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, hN0, hG, hs3⟩ := step_code hok hwf m hpc hd'
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := traj_succ_st hwf m hpc hd' hs3
  have hpc' : (traj ε.i (m + 1)).1 < ε.i.fc.len := depthAt_nonneg (by omega)
  ihave #Ht' : tyOk (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2) ls st $$ []
  · by_cases htg : ε.i.tgts.getD (traj ε.i (m + 1)).1 0 ≠ 0
    · iapply (tyOk_pre_tgt htg)
    · obtain ⟨e1, e2, e3⟩ := preInsn_ty _ ε.i _ htg
      iapply (tyOk_congr (by rw [e1, t5]) (by rw [e2, t6]) (by rw [e3, t7])) $$ Ht
  have hR : (St.S3 ε.i m).pb = (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2).pb ∨
      (st.length ≤ (St.S3 ε.i m).pb ∧
        st.length ≤ (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2).pb) := by
    rw [preInsn_pb, t4]
    by_cases htg : ε.i.tgts.getD (traj ε.i (m + 1)).1 0 ≠ 0
    · right; rw [if_pos htg]
      have hc : St.cnd ε.i m := ⟨t1 ▸ hpc', t1 ▸ htg⟩
      have hn' := hn; rw [t1] at hn'
      rw [St.S3_pb ε.i m (cwf_nl hwf), if_pos hc]
      refine ⟨?_, by omega⟩
      split <;> omega
    · rw [if_neg htg]; split
      · right; omega
      · left; rfl
  obtain ⟨p1, p2⟩ := preInsn_pk (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2
  ihave R := jResP_re (p1.trans t2).symm (p2.trans t3).symm hR $$ R
  unfold SS
  by_cases hg : (St.S1 ε.i m).guards = []
  · rw [hN0 hg]
    iapply HS $$ %x %f %ls %st %⟨hpc', by omega, hr, hf, hls, hrc⟩ Ht' R HV
  · obtain ⟨-, -, -, ho3, ho4, hseg⟩ := hG hg
    have h0 := (Seg.cons.1 hseg).1
    ihave #Hc := jCtx_code $$ Hj
    iapply (wp_encJ h0 (by rw [patchOk_encJ]; exact decide_eq_true ⟨ho3, ho4⟩)) $$ Hc
    iintro !>
    iapply HS $$ %x %f %ls %st %⟨hpc', by omega, hr, hf, hls, hrc⟩ Ht' R
    inext; iexact HV

/-- The code after the op falls through to step `m + 1`. -/
theorem KS_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = n) :
    ⊢ jCtx ε Φ -∗ SS ε Φ (m + 1) -∗ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
      ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n ∧
        ε.Reach ⟨(traj ε.i (m + 1)).1, ls, st⟩⌝ -∗
      tyOk (St.S1 ε.i m) ls st -∗
      jResP ε Φ (St.S1 ε.i m).pkind (St.S1 ε.i m).parg (St.S2 ε.i m).pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B (St.S1 ε.i m).buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #HS %x %f %ls %st %⟨hr, hf, hls, hst, hrc⟩ #Ht R HV
  ihave %hp := jCtx_facts $$ Hj
  obtain ⟨hok, hwf, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, -, h7, -, -, hs3⟩ := step_code hok hwf m hpc hd'
  have t1 := (traj_succ_st hwf m hpc hd' hs3).1
  obtain ⟨-, -, -, -, -, -, -, f8⟩ := St.S3_fields ε.i m (cwf_nl hwf)
  have hS3pb := St.S3_pb ε.i m (cwf_nl hwf)
  have hK := KS3_step (Φ := Φ) m hpc hd0 n hn
  by_cases hc : St.cnd ε.i m
  · have hF := h7 hc
    unfold St.fw3 at hF
    have e1 : (St.S3 ε.i m).buf.length = (St.S1 ε.i m).buf.length + (St.fw3 ε.i m).length := by
      rw [f8, if_pos hc, List.length_append]
    unfold St.fw3 at e1
    rw [e1, hS3pb, if_pos hc] at hK
    rw [t1] at hn
    iapply (wp_flushBelow hF hr hls (by omega) (hst ▸ cwf_ms hwf hn)) $$ Hj R
    iintro %x' %hx' R
    have hr' : RegsOk ε x' ls := hr.agree (fun j hj => hx' j (by rintro rfl; exact hj (by decide))
      (by rintro rfl; exact hj (by decide)))
    iapply hK $$ Hj HS %x' %f %ls %st %⟨hr', hf, hls, hst, hrc⟩ Ht R HV
  · rw [f8, if_neg hc, hS3pb, if_neg hc] at hK
    iapply hK $$ Hj HS %x %f %ls %st %⟨hr, hf, hls, hst, hrc⟩ Ht R HV

/-- Falling through to the next step `m + 1` from a non-virtual op (or one that keeps the pending
base). -/
theorem KF_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = n)
    (hv : (St.S1 ε.i m).virt = true → n ≤ (St.S1 ε.i m).pb) {R : List (BitVec 64) → List (BitVec 64) → Prop}
    (hRR : ∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩) :
    ⊢ jCtx ε Φ -∗ SS ε Φ (m + 1) -∗ KF ε Φ (St.S1 ε.i m) n R := by
  iintro #Hj #HS
  have hK := KS_step (Φ := Φ) m hpc hd0 n hn
  unfold KF
  iintro %x %f %ls %st %⟨hr, hf, hls, hst, hR⟩ #Ht R HV
  have hP : st.length ≤ (St.S2 ε.i m).pb := by
    rw [St.S2_pb]
    cases e : (St.S1 ε.i m).virt
    · have := depthAt_lt ε.i.fc (traj ε.i (m + 1)).1
      simp only [if_true]; unfold INT_MAX; omega
    · simp only [Bool.true_eq_false, if_false]; have := hv e; omega
  ihave R := jResP_of (pk := (St.S1 ε.i m).pkind) (pa := (St.S1 ε.i m).parg) (x := x) hP $$ R
  iapply hK $$ Hj HS %x %f %ls %st %⟨hr, hf, hls, hst, hRR _ _ hR⟩ Ht R HV

/-- Falling through to the next step `m + 1` from a virtual op. -/
theorem KFP_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = n) (hv : (St.S1 ε.i m).virt = true)
    {R : List (BitVec 64) → List (BitVec 64) → Prop}
    (hRR : ∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩) :
    ⊢ jCtx ε Φ -∗ SS ε Φ (m + 1) -∗ KFP ε Φ (St.S1 ε.i m) n R := by
  iintro #Hj #HS
  have hK := KS_step (Φ := Φ) m hpc hd0 n hn
  have e : (St.S2 ε.i m).pb = (St.S1 ε.i m).pb := by rw [St.S2_pb, hv]; rfl
  rw [e] at hK
  unfold KFP
  iintro %x %f %ls %st %⟨hr, hf, hls, hst, hR⟩ #Ht R HV
  iapply hK $$ Hj HS %x %f %ls %st %⟨hr, hf, hls, hst, hRR _ _ hR⟩ Ht R HV

/-- The specification of the body of step `m` (after the checks of the loop facts): its loop head. -/
def SH (ε : JEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜(traj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (traj ε.i m).1 = st.length ∧ RegsOk ε x ls ∧
      FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ ε.Reach ⟨(traj ε.i m).1, ls, st⟩⌝ -∗
    tyOk (St.s0 ε.i m) ls st -∗
    jResP ε Φ (St.s0 ε.i m).pkind (St.s0 ε.i m).parg (St.s0 ε.i m).pb x ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B (St.s0 ε.i m).buf.length, x, f⟩) {{ Φ }})

instance {ε Φ m} : Persistent (SH (G := G) (HG := HG) ε Φ m) := by unfold SH; infer_instance

omit G HG in
theorem s0_keep_tgt {m : Nat} (ht : ε.i.tgts.getD (traj ε.i m).1 0 ≠ 0) :
    (St.s0 ε.i m).stype = (St.sE ε.i m).stype ∧ (St.s0 ε.i m).ssrc = (St.sE ε.i m).ssrc ∧
    (St.s0 ε.i m).pb = (ε.i.fc.depthAt (traj ε.i m).1).toNat ∧
    (St.s0 ε.i m).pkind = (St.sE ε.i m).pkind ∧ (St.s0 ε.i m).parg = (St.sE ε.i m).parg := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := checkFacts_keep (ε.i.lf.getD (traj ε.i m).1 0) ε.i (St.sE ε.i m)
  rw [St.s0_tgt ht]
  exact ⟨k1, k2, k3.trans (preInsn_pb_tgt ht), k4, k5⟩

/-- At a target, the types of the body's start: those of the locals after the checks. -/
theorem tyOk_s0_tgt {m : Nat} (ht : ε.i.tgts.getD (traj ε.i m).1 0 ≠ 0) :
    ltV (St.s0 ε.i m).ltype ls ⊢ tyOk (St.s0 ε.i m) ls st := by
  obtain ⟨k1, k2, -⟩ := s0_keep_tgt ht
  unfold St.sE at k1 k2
  have hT := tyOk_pre_tgt (G := G) (HG := HG) (s := (traj ε.i m).2) (ls := ls) (st := st) ht
  unfold tyOk at hT
  unfold tyOk ltV
  rw [k1, k2]
  iintro #L
  ihave ⟨%h1, #h2, -⟩ := hT
  isplitr
  · ipureintro; exact h1
  isplitr
  · imodintro; iexact h2
  · iexact L

/-- The local types `lt` that imply the facts of a target give the types after its checks. -/
theorem ltV_s0 {m : Nat} {lt : List Nat} (ht : ε.i.tgts.getD (traj ε.i m).1 0 ≠ 0)
    (himp : impliesF lt (nfact ε.i) (ε.i.lf.getD (traj ε.i m).1 0) = true) :
    ltV lt ls ⊢ ltV (St.s0 ε.i m).ltype ls := by
  unfold ltV
  iintro #H !> %j %v %hv
  rcases St.s0_ltype_tgt ht himp j with h | h
  · rw [h]; iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))
  · rw [h]; iapply H $$ %j %v %hv

/-- The entry of step `m` (the checks of the loop facts at a target) leads to its body. -/
theorem SS_of_SH (m : Nat) : ⊢ jCtx ε Φ -∗ SH ε Φ m -∗ SS ε Φ m := by
  by_cases ht : ε.i.tgts.getD (traj ε.i m).1 0 ≠ 0
  · unfold SS
    rw [show preInsn (traj ε.i m).1 ε.i (traj ε.i m).2 = St.sE ε.i m from rfl]
    iintro #Hj #HS !> %x %f %ls %st %⟨hpc, hd, hr, hf, hls, hrc⟩ #Ht R HV
    ihave %⟨hok, hwf, -⟩ := jCtx_facts $$ Hj
    have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
    obtain ⟨-, ⟨hsE, hbl, -, hcf⟩, -, -, hPS, -⟩ := step_code hok hwf m hpc hd'
    have hc : CF ε.i ((St.S3 ε.i m).buf.length + 1) (St.sE ε.i m)
        (exec (checkFacts (ε.i.lf.getD (traj ε.i m).1 0)) ε.i (St.sE ε.i m)).2 := by
      rw [St.s0_tgt ht] at hcf; exact hcf
    have hpE : (St.sE ε.i m).pb = st.length := by
      show (preInsn _ _ _).pb = _; rw [preInsn_pb_tgt ht]; omega
    obtain ⟨-, -, k3, -, -⟩ := s0_keep_tgt ht
    have hp0 : (St.s0 ε.i m).pb = st.length := by rw [k3]; omega
    have hpP : st.length ≤ (St.sP ε.i m).pb := by
      rw [(St.sP_fields ε.i m (cwf_nl hwf)).2.1]; unfold St.pb1; split <;> omega
    have hgP : (St.sP ε.i m).guards =
        (exec (checkFacts (ε.i.lf.getD (traj ε.i m).1 0)) ε.i (St.sE ε.i m)).2.guards := by
      rw [St.sP_eq ε.i m (cwf_nl hwf), St.s0_tgt ht]
    rw [← hbl]
    ihave L := tyOk_ltV $$ Ht
    ihave R := jResP_to (show st.length ≤ (St.sE ε.i m).pb by omega) $$ R
    iapply (wp_checkFacts (fa := ε.i.lf.getD (traj ε.i m).1 0) hr hls hsE hc) $$ Hj L R
    isplit
    · iintro %x' %⟨hr', hg⟩ R
      ihave D := KDP_step (Φ := Φ) m hpc hd hls hrc $$ Hj
      ihave D := KD_of_KDP hpP $$ D
      unfold KD
      iapply D $$ %(hPS.guards_ne (hgP ▸ hg)) %x' %f %⟨hr', hf⟩ R
    · iintro %x' %hr' #L' R
      have eb : (exec (checkFacts (ε.i.lf.getD (traj ε.i m).1 0)) ε.i (St.sE ε.i m)).2.buf.length =
          (St.s0 ε.i m).buf.length := by rw [St.s0_tgt ht]
      have el : (exec (checkFacts (ε.i.lf.getD (traj ε.i m).1 0)) ε.i (St.sE ε.i m)).2.ltype =
          (St.s0 ε.i m).ltype := by rw [St.s0_tgt ht]
      rw [eb, el]
      ihave Ht' := tyOk_s0_tgt (st := st) ht $$ L'
      ihave R := jResP_of (pk := (St.s0 ε.i m).pkind) (pa := (St.s0 ε.i m).parg) (x := x')
        (show st.length ≤ (St.s0 ε.i m).pb by omega) $$ R
      unfold SH
      iapply HS $$ %x' %f %ls %st %⟨hpc, hd, hr', hf, hls, hrc⟩ Ht' R HV
  · unfold SS SH
    rw [show preInsn (traj ε.i m).1 ε.i (traj ε.i m).2 = St.sE ε.i m from rfl]
    simp only [St.s0_ntgt ht]
    iintro #Hj #HS !> %x %f %ls %st %⟨hpc, hd, hr, hf, hls, hrc⟩ #Ht R HV
    ihave %⟨hok, hwf, -⟩ := jCtx_facts $$ Hj
    have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
    obtain ⟨-, ⟨-, hbl, -, -⟩, -⟩ := step_code hok hwf m hpc hd'
    rw [← hbl]
    ihave Ht := tyOk_congr (s := St.sE ε.i m) (ls := ls) (st := st) (s' := { St.sE ε.i m with
      head := (St.sE ε.i m).head.set (traj ε.i m).1 (St.sE ε.i m).buf.length }) rfl rfl rfl $$ Ht
    iapply HS $$ %x %f %ls %st %⟨hpc, hd, hr, hf, hls, hrc⟩ Ht R HV

omit G HG in
theorem getElem?_of_getD {l : List Int} {t : Nat} (h : 0 ≤ l.getD t (-1)) : l[t]? = some (l.getD t (-1)) := by
  rw [List.getD_eq_getElem?_getD] at *
  cases e : l[t]? with
  | none => rw [e] at h; simp at h
  | some v => rfl

/-- A jump to a target (marked by `tgts`) from a state with the loop heads `hd`: to the body of a
step whose facts the local types imply, or to the entry of the target's step. -/
theorem KJ_of {t : Nat} {hd : List Int} (ht : ε.i.tgts.getD t 0 ≠ 0) (hh : HdOk ε.i hd)
    {R : List (BitVec 64) → List (BitVec 64) → Prop} (hRR : ∀ ls st, R ls st → ε.Reach ⟨t, ls, st⟩) :
    ⊢ jCtx ε Φ -∗ □ ▷ (∀ m, SH ε Φ m) -∗ ▷ KJ ε Φ t hd R := by
  iintro #Hj #IH !>
  unfold KJ
  iintro %s %x %f %ls %st %⟨hs, hr, hf, hls, hdp, hpm, hR⟩ #L R HV
  have htl : t < ε.i.fc.len := depthAt_nonneg (by omega)
  by_cases hj : jHead ε.i s t
  · have e : jdest ε.i s t = (s.head.getD t (-1)).toNat := if_pos hj
    obtain ⟨hv0, himp⟩ := hj
    obtain ⟨m, hmt, hv⟩ := hh t _ (hs ▸ getElem?_of_getD hv0) (hs ▸ hv0)
    rw [e, hs, hv, Int.toNat_natCast]
    rw [← hmt] at ht hdp himp
    ispecialize IH $$ %m
    unfold SH
    ihave L := ltV_s0 ht himp $$ L
    ihave Ht := tyOk_s0_tgt (st := st) ht $$ L
    obtain ⟨-, -, k3, -, -⟩ := s0_keep_tgt ht
    ihave R := jResP_of (pk := (St.s0 ε.i m).pkind) (pa := (St.s0 ε.i m).parg) (x := x)
      (show st.length ≤ (St.s0 ε.i m).pb by rw [k3]; omega) $$ R
    iapply IH $$ %x %f %ls %st %⟨by rw [hmt]; exact htl, hdp, hr, hf, hls, by rw [hmt]; exact hRR _ _ hR⟩ Ht R HV
  · have e : jdest ε.i s t = lab ε.i t := if_neg hj
    have hpm := hpm hj
    obtain ⟨v, hv, -, hm⟩ := loopEnd_pcMap ε.i htl
    have hgv : (loopEnd ε.i).pcMap.getD t (-1) = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
    obtain ⟨m, hmt, -, hvl⟩ := hm (hgv ▸ hpm)
    have hl : lab ε.i t = (traj ε.i m).2.buf.length := by
      show ((loopEnd ε.i).pcMap.getD t (-1)).toNat = _; rw [hgv, hvl]; simp
    rw [e, hl]
    rw [← hmt] at ht hdp
    ispecialize IH $$ %m
    ihave #HS := SS_of_SH m $$ Hj IH
    unfold SS
    ihave Ht := tyOk_pre_tgt (s := (traj ε.i m).2) (ls := ls) (st := st) ht
    ihave R := jResP_of (pk := (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).pkind)
      (pa := (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).parg) (x := x)
      (show st.length ≤ (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).pb by rw [preInsn_pb_tgt ht]; omega) $$ R
    iapply HS $$ %x %f %ls %st %⟨by rw [hmt]; exact htl, hdp, hr, hf, hls, by rw [hmt]; exact hRR _ _ hR⟩ Ht R HV

/-- What remains to be shown for step `m`, from the start of the op's code. -/
def SGoal (ε : JEnv) (Φ : Byte → IP) (m : Nat) (x f : Nat → BitVec 64) (ls st : List (BitVec 64)) : IP := iprop(
  jCtx ε Φ -∗ □ ▷ (∀ m', SH ε Φ m') -∗
  □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
    ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int) ∧
      ((St.S1 ε.i m).virt = true → n ≤ (St.S1 ε.i m).pb)⌝ -∗
    ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
    ∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ KF (HG := HG1) ε Φ (St.S1 ε.i m) n R) -∗
  □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
    ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int) ∧ (St.S1 ε.i m).virt = true⌝ -∗
    ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
    KFP ε Φ (St.S1 ε.i m) n R) -∗
  tyOk (St.sP ε.i m) ls st -∗ jResP ε Φ (St.sP ε.i m).pkind (St.sP ε.i m).parg (St.sP ε.i m).pb x ls st -∗
  ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B (St.sP ε.i m).buf.length, x, f⟩) {{ Φ }})

omit G HG in
theorem SPre.setup {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) :
    StW (St.sP ε.i m) ∧
    CF ε.i ((St.S3 ε.i m).buf.length + 1) (St.sP ε.i m)
      (exec (genInsn (traj ε.i m).1 c st.length) ε.i (St.sP ε.i m)).2 ∧
    St.S1 ε.i m = (exec (genInsn (traj ε.i m).1 c st.length) ε.i (St.sP ε.i m)).2 ∧
    (traj ε.i (m + 1)).1 = (traj ε.i m).1 + opSize c +
      (exec (genInsn (traj ε.i m).1 c st.length) ε.i (St.sP ε.i m)).1 ∧
    ε.i.fc.InstWF (traj ε.i m).1 st.length ∧
    ((St.sP ε.i m).virt = true → VOk ε.i (St.sP ε.i m) st.length) ∧
    (St.sP ε.i m).virt = decide (0 ≤ St.keep ε.i m) ∧
    (st.length : Int) - keepC (St.keep ε.i m) ≤ (St.sP ε.i m).pb ∧
    St.keep ε.i m = vkF ε.i (St.sP ε.i m).stype (traj ε.i m).1 c st.length ∧
    (St.S1 ε.i m).virt = (St.sP ε.i m).virt := by
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by have := P.d; omega
  have hnl := (cwf_nl P.wf)
  obtain ⟨-, -, -, hs, -, hc, -, -, -, hs3⟩ := step_code P.ok P.wf m P.pc hd'
  have hn := (traj_succ_st P.wf m P.pc hd' hs3).1
  have hw := P.wf.2.2.2.2.2 (traj ε.i m).1 (by have := P.d; omega)
  rw [P.d, Int.toNat_natCast] at hw
  have eS : St.S1 ε.i m = (exec (genInsn (traj ε.i m).1 c st.length) ε.i (St.sP ε.i m)).2 := by
    unfold St.S1 St.ins; rw [hop, P.d]
  obtain ⟨e1, e2, -, e4, e5, e6, -, -, -, -, -⟩ := St.sP_fields ε.i m hnl
  have hb := St.pb1_ge ε.i m
  have hkc := keepC_le (St.keep ε.i m)
  rw [P.d] at hb
  obtain ⟨-, -, -, tk, ta, -, -⟩ := St.TL_sP ε.i m hnl
  refine ⟨hs, eS ▸ hc, eS, ?_, hw, fun hv => ⟨hv, by rw [e2]; omega, by rw [tk]; omega, by rw [ta]; omega⟩,
    e1, by rw [e2]; exact hb, ?_, (St.S1_snap ε.i m).1⟩
  · rw [hn]; unfold St.nx St.ins; rw [hop, P.d]
  · rw [St.keep_eq, e6, hop, P.d]

omit G HG in
/-- The frames related by `R` to that of step `m` are reachable if the bytecode steps to them. -/
theorem SPre.reach {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    {R : List (BitVec 64) → List (BitVec 64) → Prop} {t : Nat}
    (h : ∀ ls' st', R ls' st' → Bc.Steps ε.i.fc ε.i.consts ⟨(traj ε.i m).1, ls, st⟩ ⟨t, ls', st'⟩) :
    ∀ ls' st', R ls' st' → ε.Reach ⟨t, ls', st'⟩ :=
  fun _ _ hr => P.rc.trans (h _ _ hr)

omit G HG in
theorem SPre.next {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    {R : List (BitVec 64) → List (BitVec 64) → Prop} {pc' : Nat} (he : (traj ε.i (m + 1)).1 = pc')
    (h : ∀ ls' st', R ls' st' → Bc.Steps ε.i.fc ε.i.consts ⟨(traj ε.i m).1, ls, st⟩ ⟨pc', ls', st'⟩) :
    ∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩ := by
  rw [he]; exact P.reach h

theorem SG_CONST {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.CONST) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, hu, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.CONST, Op.ADD])] at en
  opsimp [hop] at hms hu hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %(st.length + 1) %(RConst ls st (ε.i.consts.getD (ε.i.fc.u16 ((traj ε.i m).1 + 1)) 0)) %⟨by rw [en]; exact hnx, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, w, hw, rfl⟩; exact .single (.const hop hw)))
  iapply (wp_CONST P.r P.f P.ls hu (by omega) (hV hvt)) $$ Hj K Ht R HV

omit G HG in
theorem split_last {α} (l : List α) (n : Nat) (h : n ≤ l.length) :
    ∃ a b, l = a ++ b ∧ b.length = n :=
  ⟨l.take (l.length - n), l.drop (l.length - n), by simp, by simp; omega⟩

omit G HG in
theorem split1 {α} {l : List α} (h : 1 ≤ l.length) : ∃ a v, l = a ++ [v] := by
  obtain ⟨a, b, rfl, hb⟩ := split_last l 1 h
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hb
  exact ⟨a, v, rfl⟩

omit G HG in
theorem split2 {α} {l : List α} (h : 2 ≤ l.length) : ∃ r a b, l = r ++ [a, b] := by
  obtain ⟨r, t, rfl, ht⟩ := split_last l 2 h
  match t, ht with
  | [a, b], _ => exact ⟨r, a, b, rfl⟩

omit G HG in
theorem split3 {α} {l : List α} (h : 3 ≤ l.length) : ∃ r a b c, l = r ++ [a, b, c] := by
  obtain ⟨r, t, rfl, ht⟩ := split_last l 3 h
  match t, ht with
  | [a, b, c], _ => exact ⟨r, a, b, c, rfl⟩

theorem SG_POP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.POP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.POP, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  obtain ⟨st, v, rfl⟩ := split1 hp
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %st.length %(RPush ls st []) %⟨by rw [en, hnx]; try simp, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.pop hop)))
  iapply (wp_POP P.r P.f P.ls) $$ Hj K Ht R HV

theorem SG_DUP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.DUP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.DUP, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %(st.length + 1) %(RPush ls st (st.drop (st.length - 1))) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by obtain ⟨s0, v, rfl⟩ := split1 hp; rintro _ _ ⟨rfl, rfl⟩; simpa using Bc.Steps.single (Bc.Step.dup (fc := ε.i.fc) (cs := ε.i.consts) (st := s0) (v := v) hop)))
  iapply (wp_DUP (n := st.length - 1) P.r P.f P.ls (by omega) (by omega) hs (hV hvt) hc) $$ Hj K Ht R HV

theorem SG_DUP2 {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.DUP2) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.DUP2, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %(st.length + 2) %(RPush ls st (st.drop (st.length - 2))) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by obtain ⟨s0, u, v, rfl⟩ := split2 hp; rintro _ _ ⟨rfl, rfl⟩; simpa using Bc.Steps.single (Bc.Step.dup2 (fc := ε.i.fc) (cs := ε.i.consts) (st := s0) (u := u) (v := v) hop)))
  iapply (wp_DUP2 (n := st.length - 2) P.r P.f P.ls (by omega) (by omega) hs (hV hvt) hc) $$ Hj K Ht R HV

theorem SG_GET_LOCAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_LOCAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.GET_LOCAL, Op.ADD])] at en
  opsimp [hop] at hp hms hu hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %(st.length + 1) %(RPush ls st [ls.getD (ε.i.fc.u16 ((traj ε.i m).1 + 1)) 0]) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; exact .single (.getLocal hop (by rw [P.ls]; exact hu))))
  iapply (wp_GET_LOCAL P.r P.f P.ls (by rw [P.ls]; exact hu) (by omega) (hV hvt)) $$ Hj K Ht R HV

theorem SG_SET_LOCAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_LOCAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.SET_LOCAL, Op.ADD])] at en
  opsimp [hop] at hp hm0 hms hu hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %st.length %(RPush (ls.set (ε.i.fc.u16 ((traj ε.i m).1 + 1)) v) st []) %⟨by rw [en, hnx]; try simp, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.setLocal hop (by rw [P.ls]; exact hu))))
  iapply (wp_SET_LOCAL P.r P.f P.ls (by rw [P.ls]; exact hu) (by omega) hs (hV hvt) hc) $$ Hj K Ht R HV

theorem SG_GET_GLOBAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_GLOBAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.GET_GLOBAL, Op.ADD])] at en
  opsimp [hop] at hp hms hu hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getGlobal r hop)))
  iapply (wp_GET_GLOBAL P.r P.f P.ls hu (by omega) hs (hV hvt) hc) $$ Hj K Ht R HV

theorem SG_SET_GLOBAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_GLOBAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, -, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.SET_GLOBAL, Op.ADD])] at en
  opsimp [hop] at hp hm0 hms hu hnx en
  rw [vkF_simple (by decide)] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HKP $$ %st.length %(RPush ls st []) %⟨by rw [en, hnx]; try simp, hv1.trans hvt⟩
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.setGlobal hop)))
  iapply (wp_SET_GLOBAL P.r P.f P.ls hu (by omega) hs (hV hvt) hc) $$ Hj K Ht R HV

omit G HG in
theorem effect_un {m : FnCode} {pc : Nat} (h1 : 27 ≤ m.byte pc) (h2 : m.byte pc ≤ 32) :
    m.effect pc = (1, 1) := by
  unfold FnCode.effect
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY,
    Op.GET_ELEM, Op.SET_ELEM]
  repeat rw [if_neg (by omega)]

omit G HG in
theorem effect_bin {m : FnCode} {pc : Nat} (h1 : 8 ≤ m.byte pc) (h2 : m.byte pc ≤ 26) :
    m.effect pc = (2, 1) := by
  unfold FnCode.effect
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY,
    Op.GET_ELEM, Op.SET_ELEM]
  repeat rw [if_neg (by omega)]
  rw [if_pos (by omega)]

omit G HG in
theorem opSize_1 {c : Nat} (h1 : 8 ≤ c) (h2 : c ≤ 32) : opSize c = 1 := by
  unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]

/-- Facts at a non-virtual op (`virtKeep` is `-1`). -/
theorem m1_facts {m : Nat} (hk : St.keep ε.i m = -1) {d : Nat}
    (hvk : (St.sP ε.i m).virt = decide (0 ≤ St.keep ε.i m))
    (hpb : (d : Int) - keepC (St.keep ε.i m) ≤ (St.sP ε.i m).pb)
    (hv1 : (St.S1 ε.i m).virt = (St.sP ε.i m).virt) :
    (St.sP ε.i m).virt = false ∧ d ≤ (St.sP ε.i m).pb ∧ (St.S1 ε.i m).virt = false := by
  rw [hk] at hvk hpb
  rw [keepC_neg (by decide)] at hpb
  have : (St.sP ε.i m).virt = false := by rw [hvk]; decide
  exact ⟨this, by omega, hv1.trans this⟩

theorem SG_NOFB {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h : collectsFeedback c ∧ fbAt ε.i (traj ε.i m).1 = 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, -, -, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  rw [vkF_nofb h] at hk
  obtain ⟨-, hP, -⟩ := m1_facts hk hvk hpb hv1
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave D := hD $$ Hj
  ihave D := KD_of_KDP hP $$ D
  ihave R := jResP_to hP $$ R
  iapply (wp_NOFB h P.r P.f hs hc) $$ Hj D R

theorem SG_Un {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 27 ≤ c) (h2 : c ≤ 32) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE]; omega)] at en
  have he := effect_un (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) h2] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  rw [vkF_un h1 h2 hfb] at hk
  obtain ⟨st, a, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hS : strategy ε.i (traj ε.i m).1 = S_INT ∨ strategy ε.i (traj ε.i m).1 = S_BOOL ∨
      strategy ε.i (traj ε.i m).1 = S_DOUBLE
  · rw [if_pos hS] at hk
    have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
    unfold SGoal; rw [eS] at hv1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HKP $$ %(st.length + 1) %(RRes ls st (Bc.UnRes c a)) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
        rintro _ _ ⟨rfl, r, hr, rfl⟩
        exact .single (.unop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr))))
    iapply (wp_Un h1 h2 hfb hop hS P.r P.f P.ls hm0 hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  · rw [if_neg hS] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %(st.length + 1) %(RRes ls st (Bc.UnRes c a)) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
        rintro _ _ ⟨rfl, r, hr, rfl⟩
        exact .single (.unop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr)))) %HG Hj
    ihave R := jResP_to hP $$ R
    iapply (wp_UnG h1 h2 hfb (fun h => hS (.inl h)) (fun h => hS (.inr (.inl h))) (fun h => hS (.inr (.inr h)))
      P.r P.f P.ls hvf hm0 hs hc) $$ Hj K Ht R HV

theorem SG_GL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_LENGTH) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.GET_LENGTH])] at en
  opsimp [hop] at hp hnx en
  rw [vkF_arr (by simp) hfb] at hk
  obtain ⟨st, a, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hA : strategy ε.i (traj ε.i m).1 = S_ARRAY
  · rw [if_pos hA] at hk
    have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
    unfold SGoal; rw [eS] at hv1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HKP $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getLength r hop)))
    iapply (wp_GL hfb hA P.r P.f P.ls hm0 hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  · rw [if_neg hA] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getLength r hop))) %HG Hj
    ihave R := jResP_to hP $$ R
    iapply (wp_GLG hfb hA P.r P.f P.ls hvf hm0 hs hc) $$ Hj K Ht R HV

theorem SG_GE {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_ELEM) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.GET_ELEM])] at en
  opsimp [hop] at hp hnx en
  rw [vkF_arr (by simp) hfb] at hk
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hA : strategy ε.i (traj ε.i m).1 = S_ARRAY
  · rw [if_pos hA] at hk
    have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
    unfold SGoal; rw [eS] at hv1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HKP $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getElem r hop)))
    iapply (wp_GE hfb hA P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  · rw [if_neg hA] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getElem r hop))) %HG Hj
    ihave R := jResP_to hP $$ R
    iapply (wp_GEG hfb hA P.r P.f P.ls hvf (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_SE {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_ELEM) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.SET_ELEM])] at en
  opsimp [hop] at hp hnx en
  rw [vkF_arr (by simp) hfb] at hk
  obtain ⟨st, a, b, v, rfl⟩ := split3 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hA : strategy ε.i (traj ε.i m).1 = S_ARRAY
  · rw [if_pos hA] at hk
    have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
    unfold SGoal; rw [eS] at hv1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HKP $$ %(st.length + 1) %(RPush ls st [v]) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; exact .single (.setElem hop)))
    iapply (wp_SE hfb hA P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  · rw [if_neg hA] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %(st.length + 1) %(RPush ls st [v]) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; exact .single (.setElem hop))) %HG Hj
    ihave R := jResP_to hP $$ R
    iapply (wp_SEG hfb hA P.r P.f P.ls hvf (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_NA {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.NEW_ARRAY) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.NEW_ARRAY])] at en
  opsimp [hop] at hp hms hnx en
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
  obtain ⟨st, es, rfl, hes⟩ := split_last st _ hp
  simp only [List.length_append, hes] at hm0 hms hnx
  unfold SGoal; rw [eS] at hvf1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.newArray r hop (by omega)))) %HG Hj
  ihave R := jResP_to hP $$ R
  iapply (wp_NA hes.symm P.r P.f P.ls (by omega) (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem SG_NO {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 42) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [exec_OBJ (show 42 ≤ 42 by decide) (show 42 ≤ 44 by decide)] at en
  opsimp [hop] at hms hnx en
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
  unfold SGoal; rw [eS] at hvf1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.newObject r hop))) %HG Hj
  ihave R := jResP_to hP $$ R
  iapply (wp_NO hop P.r P.f P.ls (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem SG_GP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 43) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1 := by rw [P.d]; omega
  obtain ⟨-, hp, hnx, hms, -⟩ := gp_wf hop hw
  rw [exec_OBJ (show 42 ≤ 43 by decide) (show 43 ≤ 44 by decide)] at en
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hms hnx
  unfold SGoal; rw [eS] at hvf1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st)
    %⟨by rw [en]; simpa [opSize, opArgBytes] using hnx, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 3) (by simp only [opSize, opArgBytes] at en; simp at en; omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getProp r hop))) %HG Hj
  ihave R := jResP_to hP $$ R
  iapply (wp_GP hop hd P.r P.f P.ls hms hs hvf hc) $$ Hj K Ht R HV

theorem SG_SP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 44) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1 := by rw [P.d]; omega
  have hms : st.length ≤ ε.i.fc.maxStack := hw.2.2.2.1
  obtain ⟨-, hp, hnx, -⟩ := sp_wf hop hw
  rw [exec_OBJ (show 42 ≤ 44 by decide) (show 44 ≤ 44 by decide)] at en
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
  obtain ⟨st, o, w, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hms hnx
  unfold SGoal; rw [eS] at hvf1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st)
    %⟨by rw [en]; simpa [opSize, opArgBytes] using hnx, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 3) (by simp only [opSize, opArgBytes] at en; simp at en; omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.setProp r hop))) %HG Hj
  ihave R := jResP_to hP $$ R
  iapply (wp_SP hop hd P.r P.f P.ls hms hs hvf hc) $$ Hj K Ht R HV

theorem SG_CALL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.CALL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.CALL])] at en
  opsimp [hop] at hp hms hnx en
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
  obtain ⟨st, b, rfl, hb⟩ := split_last st _ hp
  obtain ⟨c, args, rfl⟩ : ∃ c args, b = c :: args := by
    cases b with
    | nil => simp at hb
    | cons c args => exact ⟨c, args, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
  simp only [List.length_append, List.length_cons, hb] at hm0 hms hnx
  unfold SGoal; rw [eS] at hvf1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 2) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.call r hop (by omega))))
  ihave R := jResP_to hP $$ R
  iapply (wp_CALL hb.symm P.r P.f P.ls (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem SG_JMP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.JMP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, -, -⟩ := hw
  opsimp [hop] at hj
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨-, hP, -⟩ := m1_facts hk hvk hpb hv1
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inl hop)
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave J := KJ_of ht (hdOk_sP ε.i m) (R := RPush ls st [])
    (P.reach (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.jmp hop))) $$ Hj IH
  ihave R := jResP_to hP $$ R
  ihave L := tyOk_ltV $$ Ht
  iapply (wp_JMP P.r P.f P.ls (by rw [hj]; try simp) hs hc) $$ Hj J L R HV

theorem effect_cj {m : FnCode} {pc : Nat}
    (h : m.byte pc = Op.JMP_IF_FALSE ∨ m.byte pc = Op.JMP_IF_TRUE) : m.effect pc = (1, 0) := by
  unfold FnCode.effect
  rcases h with h | h <;> simp [h, Op.CONST, Op.POP, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL,
    Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]

theorem SG_CJ {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (hc' : c = Op.JMP_IF_FALSE ∨ c = Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, hj, hnx, -⟩ := hw
  rw [genInsn_ret0 (by rcases hc' with rfl | rfl <;> simp [isBinop, Op.ADD, Op.SNE, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE])] at en
  have hop' : ε.i.fc.byte (traj ε.i m).1 = Op.JMP_IF_FALSE ∨ ε.i.fc.byte (traj ε.i m).1 = Op.JMP_IF_TRUE := by
    rw [hop]; exact hc'
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inr hop')
  have hj := hj (Or.inr hop')
  have hnx := hnx (by rw [hop]; rcases hc' with rfl | rfl <;> decide)
  have h3 : opSize c = 3 := by rcases hc' with rfl | rfl <;> decide
  rw [effect_cj hop'] at hp hj hnx
  simp only at hp hj hnx
  simp only [hop, h3] at hnx en
  rw [vkF_cj hc' hfb] at hk
  have hk1 : keepC (St.keep ε.i m) ≤ 1 := by
    rw [hk]; split
    · rw [keepC_of (by decide) (by decide)]; decide
    · rw [keepC_neg (by decide)]; decide
  have hS1 := St.S1_pb ε.i m (b := st.length - 1) (by omega) (Or.inr hop')
  rw [eS] at hS1 hv1
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx hj hpb hk
  have hl : (st ++ [v]).length = st.length + 1 := by simp
  have hvf : (St.sP ε.i m).virt = false → st.length + 1 ≤ (St.sP ε.i m).pb := by
    intro h; rw [hvk, hk] at h; split at h
    · simp at h
    · rw [hk, if_neg (by assumption), keepC_neg (by decide)] at hpb; omega
  have hvs : (St.sP ε.i m).virt = true → strategy ε.i (traj ε.i m).1 = S_BOOL ∨
      strategy ε.i (traj ε.i m).1 = S_INT ∨ (St.sP ε.i m).stype.getD st.length 0 = AT_BOOL := by
    intro h; rw [hvk, hk] at h; split at h
    · rename_i h'; rwa [show ((st.length + 1 : Nat) : Int) - 1 = (st.length : Int) by omega,
        Int.toNat_natCast] at h'
    · simp at h
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %st.length %(RCJ ls st v (!decide (c = Op.JMP_IF_TRUE))) %⟨by rw [en, hnx]; try omega, fun _ => by omega⟩
      %(P.next (pc' := (traj ε.i m).1 + 3) (by omega)
        (by rintro _ _ ⟨rfl, rfl, ht⟩; exact .single (Bc.cj_fall hop hc' ht))) %HG Hj
  ihave J := KJ_of ht (hdOk_sP ε.i m) (R := RCJ ls st v (decide (c = Op.JMP_IF_TRUE)))
    (P.reach (by rintro _ _ ⟨rfl, rfl, ht⟩; exact .single (Bc.cj_jump hop hc' ht))) $$ Hj IH
  iapply (wp_CJ hc' hfb P.r P.f P.ls (by rw [hj]; try omega) (by omega) hs (by omega) hvf hvs hc)
    $$ Hj D K J Ht R HV

omit G HG in
theorem preInsn_epilogue (i : JIn) (m : Nat) :
    (preInsn (traj i m).1 i (traj i m).2).epilogue = epiOff i := by
  have h := (traj_exits i m).2
  rw [startState_eq] at h
  simp only [preInsn]; repeat' split
  all_goals simpa [faState] using h

theorem SG_RETURN {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.RETURN) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw, -, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, -, -⟩ := hw
  opsimp [hop] at hp
  rw [vkF_m1 (by simp)] at hk
  obtain ⟨hvf, hP, -⟩ := m1_facts hk hvk hpb hv1
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  have hep : (St.sP ε.i m).epilogue = epiOff ε.i := by
    have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by have := P.d; omega
    obtain ⟨-, ⟨-, -, hE0, -⟩, -⟩ := step_code P.ok P.wf m P.pc hd'
    rw [← preInsn_epilogue ε.i m, St.sP_eq ε.i m (cwf_nl P.wf)]
    first | exact hE0.1.2.2.2.2.1 | exact hE0.1.2.2.2.2.1.symm
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #HKP #Ht R HV
  iclear HV
  ihave R := jResP_to hP $$ R
  iapply (wp_RETURN P.r P.f P.ls hvf (by omega) hs hep hc ⟨_, P.rc, hop, by simp⟩) $$ Hj R

theorem SG_BinN {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0)
    (hn : ¬ binFused ε.i (traj ε.i m).1 c) : ⊢ SGoal ε Φ m x f ls st := by
  have hb : isBinop c := by simp [isBinop, Op.ADD, Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (fun h => hn h.2.2)] at en
  have he := effect_bin (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  rw [vkF_bin h1 h2 hfb, if_neg hn] at hk
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hG : strategy ε.i (traj ε.i m).1 ≠ S_INT ∧ strategy ε.i (traj ε.i m).1 ≠ S_DOUBLE
  · rw [if_pos hG] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %(st.length + 1) %(RRes ls st (Bc.BinRes c a b)) %⟨by rw [en, hnx]; try omega, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
        rintro _ _ ⟨rfl, r, hr, rfl⟩
        exact .single (.binop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr)))) %HG Hj
    ihave R := jResP_to hP $$ R
    iapply (wp_BinGN hb hfb hn hG.1 hG.2 P.r P.f P.ls hvf (by omega) hs hc) $$ Hj K Ht R HV
  rw [if_neg hG] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  unfold SGoal; rw [eS] at hv1 ⊢
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %(st.length + 1) %(RRes ls st (Bc.BinRes c a b)) %⟨by rw [en, hnx]; try omega, hv1.trans hvt⟩
      %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
        rintro _ _ ⟨rfl, r, hr, rfl⟩
        exact .single (.binop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr))))
  by_cases hI : strategy ε.i (traj ε.i m).1 = S_INT
  · cases hcp : isCompare c
    · have hlt : c < 19 := by simp [isCompare, Op.LT, Sep.Op.SNE] at hcp; omega
      ihave K := KFP_res (P := IntQ c a b) (Q := Bc.BinRes c a b) (fun r hr => ⟨fun (h : 19 ≤ c) => absurd h (by omega), hr.1,
        fun _ m n ha hb _ v hv _ => .inl (hr.2 m n ha hb v hv),
        fun _ _ _ _ _ _ hc => absurd (Bc.cmpZ_range hc).1 (by omega)⟩) $$ K
      iapply (wp_BinIA hb hfb hI hcp P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
    · have hge : 19 ≤ c := by simp [isCompare, Op.LT, Sep.Op.SNE] at hcp; omega
      ihave K := KFP_res (P := fun r => Bc.IsBool r ∧ Bc.CmpRes c a b r) (Q := Bc.BinRes c a b)
        (fun r hr => ⟨fun _ => hr.1, fun _ _ w hw => absurd (Bc.bitOp_range hw).2 (by omega),
          fun _ _ _ _ _ _ _ hv _ => absurd (Bc.arith_range hv).2 (by omega), hr.2⟩) $$ K
      iapply (wp_BinIC hb hfb hI hcp hn P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  have hD2 : strategy ε.i (traj ε.i m).1 = S_DOUBLE := by
    apply Classical.byContradiction; intro h; exact hG ⟨hI, h⟩
  by_cases hA : isDArith c
  · have hlt : c < 19 := by
      simp only [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega
    have hlt' : c < 13 := by
      simp only [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega
    ihave K := KFP_res (P := DQ c a b) (Q := Bc.BinRes c a b) (fun r hr => ⟨fun (h : 19 ≤ c) => absurd h (by omega),
      fun _ _ w hw => absurd (Bc.bitOp_range hw).1 (by omega),
      fun hF m n ha hb _ v hv hi => hr hF m n ha hb v hv hi,
      fun _ _ _ _ _ _ hc => absurd (Bc.cmpZ_range hc).1 (by omega)⟩) $$ K
    iapply (wp_BinDA hb hfb hD2 hA P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV
  · have hdb : ¬ (13 ≤ c ∧ c ≤ 18) := by
      rintro ⟨h13, h17⟩
      have hd : doubleOk c = false := by
        simp only [doubleOk, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ,
          Op.NE, Op.SEQ, Sep.Op.SNE, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.TONUM, decide_eq_false_iff_not]
        omega
      have hn : ¬ (c = Sep.Op.GET_ELEM ∨ c = Sep.Op.SET_ELEM ∨ c = Sep.Op.GET_LENGTH) := by
        simp only [Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]; omega
      have hn' : ¬ (c = Sep.Op.JMP_IF_FALSE ∨ c = Sep.Op.JMP_IF_TRUE ∨ c = Op.NOT) := by
        simp only [Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Op.NOT]; omega
      simp only [strategy, hop, hd, if_neg hn, if_neg hn'] at hD2
      repeat' split at hD2
      all_goals simp_all [S_DOUBLE, S_INT, S_GENERIC, S_NO_FEEDBACK]
    ihave K := KFP_res (P := fun r => Bc.IsBool r ∧ Bc.CmpRes c a b r) (Q := Bc.BinRes c a b)
      (fun r hr => ⟨fun _ => hr.1, fun _ _ w hw => absurd (Bc.bitOp_range hw) (by omega),
        fun _ _ _ _ _ _ _ hv _ => by
          have := Bc.arith_range hv
          simp only [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega, hr.2⟩) $$ K
    iapply (wp_BinDC hb hfb hD2 hA hn P.r P.f P.ls (by omega) hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hc) $$ Hj D K Ht R HV

theorem SG_BinF {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0)
    (hu : binFused ε.i (traj ε.i m).1 c) : ⊢ SGoal ε Φ m x f ls st := by
  have hb : isBinop c := by simp [isBinop, Op.ADD, Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw, hV, hvk, hpb, hk, hv1⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [exec_BinF hb hfb hu] at en
  have he := effect_bin (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  rw [vkF_bin h1 h2 hfb, if_pos hu] at hk
  obtain ⟨-, hl1, hj1, -⟩ := id hu
  have hw1 := P.wf.2.2.2.2.2 ((traj ε.i m).1 + 1) (by rw [hnx]; omega)
  rw [hnx] at hw1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, hnx1, -⟩ := hw1
  have ht := P.tg ((traj ε.i m).1 + 1) (by rw [hnx]; omega) (Or.inr hj1)
  have hS1 := St.S1_pb ε.i m (b := st.length - 2) (by
      have : keepC 2 = 2 := keepC_of (by decide) (by decide)
      by_cases hG : strategy ε.i (traj ε.i m).1 ≠ S_INT ∧ strategy ε.i (traj ε.i m).1 ≠ S_DOUBLE
      · rw [if_pos hG] at hk; rw [hk, keepC_neg (by decide)] at hpb; omega
      · rw [if_neg hG] at hk; rw [hk, this] at hpb; omega)
    (Or.inl ⟨hop ▸ hb, by rw [P.d]; omega⟩)
  rw [eS] at hS1
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx hj hnx1
  have hl : (st ++ [a, b]).length = st.length + 2 := by simp
  have hk' : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (st.length : Int) ∧
      ε.i.fc.depthAt (ε.i.fc.u16 ((traj ε.i m).1 + 2)) = (st.length : Int) := by
    have e1 : ((↑(st.length + 2 - 2 + 1) : Int).toNat - 1) = st.length := by omega
    rcases hj1 with h | h <;> opsimp [h] at hj hnx1 en <;> rw [e1] at hj hnx1 <;>
      exact ⟨by rw [en]; exact hnx1, hj⟩
  have hpn : (traj ε.i (m + 1)).1 = (traj ε.i m).1 + 4 := by
    rcases hj1 with h | h <;> opsimp [h] at en <;> omega
  have hb1 : 19 ≤ ε.i.fc.byte (traj ε.i m).1 := by
    rw [hop]; have := hu.1; simp [isCompare, Op.LT] at this; omega
  have hb2 : ε.i.fc.byte (traj ε.i m).1 ≤ Op.SNE := by rw [hop]; exact h2
  have hD := KDP_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  by_cases hG : strategy ε.i (traj ε.i m).1 ≠ S_INT ∧ strategy ε.i (traj ε.i m).1 ≠ S_DOUBLE
  · rw [if_pos hG] at hk
    obtain ⟨hvf, hP, hvf1⟩ := m1_facts hk hvk hpb hv1
    unfold SGoal; rw [eS] at hvf1 ⊢
    iintro #Hj #IH #HK #HKP #Ht R HV
    ihave K := HK $$ %st.length %(RCmp c a b (!decide (ε.i.fc.byte ((traj ε.i m).1 + 1) = Sep.Op.JMP_IF_TRUE)) ls st) %⟨hk'.1, fun h => by rw [hvf1] at h; cases h⟩
      %(P.next hpn (by
        rintro _ _ ⟨⟨rfl, rfl⟩, hd⟩; rw [List.append_nil]; exact Bc.fused_fall hb1 hb2 hj1 (by rw [hop]; exact hd))) %HG Hj
    ihave J := KJ_of ht (hdOk_sP ε.i m) (R := (RCmp c a b (decide (ε.i.fc.byte ((traj ε.i m).1 + 1) = Sep.Op.JMP_IF_TRUE)) ls st))
      (P.reach (by
        rintro _ _ ⟨⟨rfl, rfl⟩, hd⟩; rw [List.append_nil]; exact Bc.fused_jump hb1 hb2 hj1 (by rw [hop]; exact hd))) $$ Hj IH
    ihave R := jResP_to hP $$ R
    iapply (wp_BinGF hb hfb hu hG.1 hG.2 P.r P.f P.ls hvf (by omega) hk'.2 hs hc) $$ Hj K J Ht R HV
  rw [if_neg hG] at hk
  have hvt : (St.sP ε.i m).virt = true := by rw [hvk, hk]; simp only [decide_eq_true_eq]; omega
  have hpb2 : st.length ≤ (St.sP ε.i m).pb := by
    rw [hk, keepC_of (by decide) (by decide)] at hpb
    simp only [List.length_append, List.length_cons, List.length_nil] at hpb; omega
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #HKP #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %st.length %(RCmp c a b (!decide (ε.i.fc.byte ((traj ε.i m).1 + 1) = Sep.Op.JMP_IF_TRUE)) ls st) %⟨hk'.1, fun _ => by omega⟩
      %(P.next hpn (by
        rintro _ _ ⟨⟨rfl, rfl⟩, hd⟩; rw [List.append_nil]; exact Bc.fused_fall hb1 hb2 hj1 (by rw [hop]; exact hd))) %HG Hj
  ihave J := KJ_of ht (hdOk_sP ε.i m) (R := (RCmp c a b (decide (ε.i.fc.byte ((traj ε.i m).1 + 1) = Sep.Op.JMP_IF_TRUE)) ls st))
      (P.reach (by
        rintro _ _ ⟨⟨rfl, rfl⟩, hd⟩; rw [List.append_nil]; exact Bc.fused_jump hb1 hb2 hj1 (by rw [hop]; exact hd))) $$ Hj IH
  by_cases hI : strategy ε.i (traj ε.i m).1 = S_INT
  · iapply (wp_BinIF hb hfb hu hI P.r P.f P.ls (by omega) hk'.2 hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hpb2 hc) $$ Hj D K J Ht R HV
  have hD2 : strategy ε.i (traj ε.i m).1 = S_DOUBLE := by
    apply Classical.byContradiction; intro h; exact hG ⟨hI, h⟩
  iapply (wp_BinDF hb hfb hu hD2 P.r P.f P.ls (by omega) hk'.2 hs (by simpa only [List.length_append, List.length_cons, List.length_nil, List.length_singleton] using hV hvt) hpb2 hc) $$ Hj D K J Ht R HV

/-- The dispatch over the opcode. -/
theorem SG_all {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨c, hop⟩ : ∃ c, ε.i.fc.byte (traj ε.i m).1 = c := ⟨_, rfl⟩
  have hlt : c < 45 := by
    have := (P.wf.2.2.2.2.2 (traj ε.i m).1 (by rw [P.d]; omega)).1
    rw [hop] at this; exact this
  by_cases hP : 42 ≤ c
  · obtain rfl | rfl | rfl : c = 42 ∨ c = 43 ∨ c = 44 := by omega
    · exact SG_NO P hop
    · exact SG_GP P hop
    · exact SG_SP P hop
  have hlt : c < 42 := by omega
  by_cases hB : 8 ≤ c ∧ c ≤ 26
  · by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
    · exact SG_NOFB P hop ⟨by simp [collectsFeedback, isBinop, Op.ADD, Op.SNE]; omega, h0⟩
    by_cases hu : binFused ε.i (traj ε.i m).1 c
    · exact SG_BinF P hop hB.1 hB.2 h0 hu
    · exact SG_BinN P hop hB.1 hB.2 h0 hu
  by_cases hU : 27 ≤ c ∧ c ≤ 32
  · by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
    · exact SG_NOFB P hop ⟨by simp [collectsFeedback, Op.NEG, Op.DEC]; omega, h0⟩
    · exact SG_Un P hop hU.1 hU.2 h0
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 33 ∨ c = 34 ∨ c = 35 ∨
    c = 36 ∨ c = 37 ∨ c = 38 ∨ c = 39 ∨ c = 40 ∨ c = 41 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SG_CONST P hop
  · exact SG_POP P hop
  · exact SG_DUP P hop
  · exact SG_DUP2 P hop
  · exact SG_GET_LOCAL P hop
  · exact SG_SET_LOCAL P hop
  · exact SG_GET_GLOBAL P hop
  · exact SG_SET_GLOBAL P hop
  · exact SG_JMP P hop
  all_goals first
    | exact SG_CALL P hop
    | exact SG_RETURN P hop
    | exact SG_NA P hop
    | skip
  all_goals by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
  all_goals first
    | exact SG_NOFB P hop ⟨by decide, h0⟩
    | exact SG_CJ P hop (by decide) h0
    | exact SG_GE P hop h0
    | exact SG_SE P hop h0
    | exact SG_GL P hop h0

theorem HK_of {m : Nat} (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1) :
    ⊢ □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
        ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int) ∧
          ((St.S1 ε.i m).virt = true → n ≤ (St.S1 ε.i m).pb)⌝ -∗
        ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
        ∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ KF (HG := HG1) ε Φ (St.S1 ε.i m) n R) := by
  iintro #HS !> %n %R %⟨hn, hv⟩ %hRR %HG1 #Hj1
  ihave #HS1 := HS $$ %HG1 Hj1
  iapply (KF_step (HG := HG1) m hpc hd0 n hn hv hRR) $$ Hj1 HS1

theorem HKP_of {m : Nat} (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1) :
    ⊢ jCtx ε Φ -∗ □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
        ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int) ∧ (St.S1 ε.i m).virt = true⌝ -∗
        ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
        KFP ε Φ (St.S1 ε.i m) n R) := by
  iintro #Hj #HS !> %n %R %⟨hn, hv⟩ %hRR
  ihave #HS1 := HS $$ %HG Hj
  iapply (KFP_step m hpc hd0 n hn hv hRR) $$ Hj HS1

/-- One step of the main loop, given the next in any heap epoch. -/
theorem SH_step (m : Nat) : ⊢ jCtx ε Φ -∗ □ ▷ (∀ m', SH ε Φ m') -∗
    □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) -∗ SH ε Φ m := by
  iintro #Hj #IH #HS
  ihave %⟨hok, hwf, htg⟩ := jCtx_facts $$ Hj
  by_cases hp : (traj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (traj ε.i m).1
  rotate_left
  · unfold SH
    iintro !> %x %f %ls %st %⟨hpc, hd, -⟩
    exact absurd ⟨hpc, by omega⟩ hp
  ihave #HK := HK_of (Φ := Φ) hp.1 hp.2 $$ HS
  ihave #HKP := HKP_of (Φ := Φ) hp.1 hp.2 $$ Hj HS
  unfold SH
  iintro !> %x %f %ls %st %⟨hpc, hd, hr, hf, hls, hrc⟩ #Ht R HV
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, hF1, -⟩ := step_code hok hwf m hpc hd'
  obtain ⟨-, e2, -, e4, e5, e6, e7, e8, e9, -, -⟩ := St.sP_fields ε.i m (cwf_nl hwf)
  have hpos : (St.s0 ε.i m).buf.length + (St.fw1 ε.i m).length = (St.sP ε.i m).buf.length := by
    rw [e9, List.length_append]
  have hpb : St.pb1 ε.i m = (St.sP ε.i m).pb := e2.symm
  unfold St.fw1 at hF1 hpos
  unfold St.pb1 at hpb
  have := St.keepC_nonneg (St.keep ε.i m)
  iapply (wp_flushBelow hF1 hr hls (by omega) (cwf_ms hwf hd)) $$ Hj R
  iintro %x' %hx' R
  rw [hpos, hpb, ← e4, ← e5]
  have hr' : RegsOk ε x' ls := hr.agree (fun j hj => hx' j (by rintro rfl; exact hj (by decide))
    (by rintro rfl; exact hj (by decide)))
  have P : SPre ε m x' f ls st := ⟨hpc, hd, hr', hf, hrc, hls, hok, hwf, htg⟩
  ihave #Ht2 := tyOk_congr e6 e7 e8 $$ Ht
  have hG := SG_all (Φ := Φ) P
  unfold SGoal SH at hG
  iapply hG $$ Hj IH HK HKP Ht2 R HV

omit HG in
theorem SS_ind (k : Nat) : ∀ m, ε.i.fc.len - (traj ε.i m).1 ≤ k → ∀ HG0 : HeapGS,
    ⊢ jCtx (HG := HG0) ε Φ -∗ □ ▷ (∀ (HG1 : HeapGS) m', jCtx (HG := HG1) ε Φ -∗ SH (HG := HG1) ε Φ m') -∗
      SH (HG := HG0) ε Φ m := by
  induction k with
  | zero =>
    intro m hk HG0
    iintro #Hj #IH
    unfold SH
    iintro !> %x %f %ls %st %⟨hpc, -⟩
    exact absurd hpc (by omega)
  | succ k ih =>
    intro m hk HG0
    by_cases hp : (traj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (traj ε.i m).1
    · have hn := (traj_succ_eq ε.i m hp.1 (by omega)).2.2.2
      have : 1 ≤ opSize (ε.i.fc.byte (traj ε.i m).1) := by unfold opSize; omega
      iintro #Hj #IH
      ihave #HS : □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) $$ []
      · iintro !> %HG1 #Hj1
        ihave #H1 := (ih (m + 1) (by omega) HG1) $$ Hj1 IH
        iapply (SS_of_SH (HG := HG1) (m + 1)) $$ Hj1 H1
      ihave #IH0 : ▷ (∀ m', SH (HG := HG0) ε Φ m') $$ []
      · inext; iintro %m'; iapply IH $$ %HG0 %m' Hj
      iapply (SH_step (HG := HG0) m) $$ Hj IH0 HS
    · iintro #Hj #IH
      unfold SH
      iintro !> %x %f %ls %st %⟨hpc, hd, -⟩
      exact absurd ⟨hpc, by omega⟩ hp

omit HG in
/-- **Every step of the main loop meets its specification**, in every heap epoch. -/
theorem SS_allG : ⊢ ∀ (HG1 : HeapGS) m, jCtx (HG := HG1) ε Φ -∗ SH (HG := HG1) ε Φ m := by
  iloeb as IH
  iintro %HG1 %m #Hj
  iapply (SS_ind _ m (Nat.le_refl _) HG1) $$ Hj IH

spec_holds SS_all := by
  iintro #Hj %m
  ihave #H := (SS_allG (ε := ε) (Φ := Φ)) $$ %HG %m Hj
  iapply (SS_of_SH m) $$ Hj H

end
end SafeJIT.Jit
