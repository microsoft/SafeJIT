import SafeJIT.X86.Jit.XBinInt

/-! # x86 JIT: the double-feedback binary operators

`genBinop` with double feedback: SSE arithmetic (NaN-canonicalized result), compares into a
bool, and the fused compare-and-branch. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The double compare of a non-fused binop: the flag into `al`, zero-extended, negated for
`!=`/`!==`, boxed as a bool. -/
def xbDblCmpBool (op : Nat) : JM Unit := do
  genDblCompare op
  MOVZX8 RAX RAX
  if op = Op.NE ∨ op = Sep.Op.SNE then ALUI ALU_XOR 0 RAX 1
  boxBool RAX

/-- The double-feedback loads of a binop into `xmm0`, `xmm1`. -/
def xbBinDblLd (ka kb : Int) : JM Unit :=
  loadDouble XMM0 ka >>= fun _ => loadDouble XMM1 kb

/-- The SSE arithmetic of a double binop, NaN-canonicalized into `rax`. -/
def xbDblArith (op : Nat) : JM Unit :=
  (if op = Sep.Op.ADD then ADDSD XMM0 XMM1 else if op = Op.SUB then SUBSD XMM0 XMM1
    else if op = Op.MUL then MULSD XMM0 XMM1 else DIVSD XMM0 XMM1) >>= fun _ =>
  MOVQ_RX RAX XMM0 >>= fun _ => canonNan RAX

def xbIsArith (op : Nat) : Prop := op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV

instance (op : Nat) : Decidable (xbIsArith op) := by unfold xbIsArith; infer_instance

def xbBinDblOp (op : Nat) : JM Unit :=
  if xbIsArith op then xbDblArith op else xbDblCmpBool op

section
variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
theorem xtr_dblCmp01 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {op : Nat}
    (hA : XFr [RAX, RCX] A) : XTr ε I q s (genDblCompare op >>= fun _ => MOVZX8 RAX RAX) R A
      (fun g => A g ∧ ((g .GPR)[RAX]! = 0 ∨ (g .GPR)[RAX]! = 1)) := by
  unfold genDblCompare
  repeat' split
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RAX, RCX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    try (simp only [*]; xjget)
    repeat' split
    all_goals
      try generalize gprAt _ 0 = x
      try generalize gprAt _ 1 = y
      bv_decide

theorem xtr_xor01 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RAX] A) :
    XTr ε I q s (ALUI ALU_XOR 0 RAX 1) R (fun g => A g ∧ ((g .GPR)[RAX]! = 0 ∨ (g .GPR)[RAX]! = 1))
      (fun g => A g ∧ ((g .GPR)[RAX]! = 0 ∨ (g .GPR)[RAX]! = 1)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  have hb := hAf.2
  simp only [hgpr]; xjget
  simp only [RAX] at hb
  rcases hb with h | h <;> rw [h] <;> decide

theorem xap_genDblCompare (op : Nat) : XAp (genDblCompare op) := by unfold genDblCompare; xap
theorem xap_xbDblCmpBool (op : Nat) : XAp (xbDblCmpBool op) := by
  unfold xbDblCmpBool boxBool; exact XAp.bind (xap_genDblCompare op) fun _ => by xap
theorem xap_xbBinDblLd (ka kb : Int) : XAp (xbBinDblLd ka kb) :=
  XAp.bind (xap_loadDouble _ _) fun _ => xap_loadDouble _ _
theorem xap_xbDblArith (op : Nat) : XAp (xbDblArith op) := by
  unfold xbDblArith; exact XAp.bind (by xap) fun _ => XAp.bind (by xap) fun _ => xap_canonNan _
theorem xap_xbBinDblOp (op : Nat) : XAp (xbBinDblOp op) := by
  unfold xbBinDblOp; split
  · exact xap_xbDblArith op
  · exact xap_xbDblCmpBool op
theorem xtk_xbBinDblOp (op : Nat) : XTk (xbBinDblOp op) := by
  unfold xbBinDblOp xbDblArith xbDblCmpBool genDblCompare; xtk

theorem xtr_dblCmpBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbDblCmpBool op) R (fun _ => True) (fun g => xbBool (g .GPR)[RAX]!) := by
  have T : ∀ {rs}, XFr rs (fun _ : Regs => True) := fun _ _ _ h => h
  refine xtr_of_meq (m' := (genDblCompare op >>= fun _ => MOVZX8 RAX RAX) >>= fun _ =>
    (if op = Op.NE ∨ op = Sep.Op.SNE then ALUI ALU_XOR 0 RAX 1 else pure ()) >>= fun _ => boxBool RAX)
    (by simp only [xbDblCmpBool, bind_assoc]; split <;> simp) ?_
  refine XTr.bind (XAp.bind (xap_genDblCompare op) fun _ => xap_MOVZX8 _ _)
    (fun _ => XAp.bind (by split <;> xap) fun _ => by unfold boxBool; xap) (xtr_dblCmp01 T) ?_
  refine XTr.bind (by split <;> xap) (fun _ => by unfold boxBool; xap) (Q := fun g => xbBool (g .GPR)[RAX]!) ?_
    ((xtr_boxBool T).conseq (fun _ h => h) (fun _ h => h.2))
  split
  · exact xtr_xor01 T
  · exact XTr.nocode (by simp)

theorem xtr_xbDblArith {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbDblArith op) R (fun _ => True) (fun g => IsNum (g .GPR)[RAX]!) := by
  have T : ∀ {rs}, XFr rs (fun _ : Regs => True) := fun _ _ _ h => h
  unfold xbDblArith
  refine XTr.bind (S := fun _ => True) (by xap) (fun _ => XAp.bind (by xap) fun _ => xap_canonNan _) ?_ ?_
  · split
    · exact xtr_xmm (by simp) T
    split
    · exact xtr_xmm (by simp) T
    split
    · exact xtr_xmm (by simp) T
    · exact xtr_xmm (by simp) T
  refine XTr.bind (by xap) (fun _ => xap_canonNan _) (xtr_dclob (by simp) T) ?_
  exact (xtr_canonNan T).conseq (fun _ h => h) (fun _ h => h.2)

theorem xtr_xbBinDblOp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbBinDblOp op) R (fun _ => True)
      (fun g => (xbIsArith op → IsNum (g .GPR)[RAX]!) ∧ (¬ xbIsArith op → xbBool (g .GPR)[RAX]!)) := by
  unfold xbBinDblOp
  split
  · rename_i h; exact xtr_xbDblArith.conseq (fun _ h => h) (fun _ hg => ⟨fun _ => hg, fun hn => absurd h hn⟩)
  · rename_i h; exact xtr_dblCmpBool.conseq (fun _ h => h) (fun _ hg => ⟨fun hn => absurd hn h, fun _ => hg⟩)

theorem jexec_genBinop_dbl {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_DOUBLE) :
    (jexec (genBinop pc op d none) i s).2 = (jexec ((xbBinDblLd (d - 2) (d - 1) >>= fun _ => xbBinDblOp op)
      >>= fun _ => storeStack RAX (d - 2) (if xbIsArith op then AT_DOUBLE else AT_BOOL)) i s).2 := by
  simp only [genBinop, genBinopDouble, jexec_bind, jexec_read, hst, xbBinDblLd, xbBinDblOp, xbDblArith, xbDblCmpBool,
    xbIsArith, bind_assoc]
  simp only [S_DOUBLE, S_INT]
  by_cases h : op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV
  · simp only [h, if_true]
    rcases h with h | h | h | h <;> subst h <;> simp [jexec_bind, Op.ADD, Op.SUB, Op.MUL, Op.DIV]
  · simp only [h, if_false]
    have h' := h
    simp only [not_or] at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    by_cases hn : op = Op.NE ∨ op = Sep.Op.SNE
    · simp only [hn, if_true]; simp [jexec_bind]
    · simp only [hn, if_false]; simp [jexec_bind]

theorem xb_cmp_notArith {op : Nat} (h : isCompare op) : ¬ xbIsArith op := by
  unfold isCompare at h; unfold xbIsArith
  simp only [decide_eq_true_eq] at h
  simp only [Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT] at *; omega

theorem jexec_genBinop_dblF {pc op b t : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_DOUBLE)
    (hcmp : isCompare op) :
    ∃ cc, (cc = CC_NE ∨ cc = CC_E) ∧ (jexec (genBinop pc op d (some (b, t))) i s).2 =
      (jexec ((xbBinDblLd (d - 2) (d - 1) >>= fun _ => genDblCompare op >>= fun _ => MOVZX8 RAX RAX >>= fun _ =>
        TEST 0 RAX RAX) >>= fun _ => jumpToPcIf (some cc) t) i s).2 ∧ ¬ xbIsArith op := by
  have ha := xb_cmp_notArith hcmp
  have h' := ha
  unfold xbIsArith at h'
  simp only [not_or] at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  simp only [genBinop, genBinopDouble, jexec_bind, jexec_read, hst, xbBinDblLd, bind_assoc, S_DOUBLE, S_INT]
  simp only [h1, h2, h3, h4, or_false, if_false]
  by_cases hb : (b = Sep.Op.JMP_IF_TRUE ↔ op = Op.NE ∨ op = Sep.Op.SNE)
  · exact ⟨CC_E, Or.inr rfl, by simp [jexec_bind]; rw [if_pos hb], ha⟩
  · exact ⟨CC_NE, Or.inl rfl, by simp [jexec_bind]; rw [if_neg hb], ha⟩

section
variable [HG : HeapGS]

/-- `loadDouble` in a state `s1` with the pending state of `s`. -/
theorem xtr_loadDoubleP {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s s1 : JS}
    {A : Regs → Prop} {x : Nat} {k : Int} (hpe : xbPend s1 = xbPend s) (hx : x = XMM0 ∨ x = XMM1)
    (hA : XFr [T0, T1] A) (hnv : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls st) q s1 (loadDouble x k) (xjRes ε Φ0 ls (st.take s.pb)) A A := by
  simp only [xbPend, Prod.mk.injEq] at hpe
  obtain ⟨p1, p2, p3, p4⟩ := hpe
  have := xtr_loadDouble (Φ0 := Φ0) (q := q) (s := s1) (I := xbI s ls st) (ls := ls) (st := st) hx hA
    (fun g h => by rw [p1, p2, p3]; exact h) (by rw [p4, p3]; exact hnv) hls hk0 hk hN
  rwa [p3] at this

theorem xtr_xbBinDblLd {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS} {ka kb : Int}
    (hnv : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (ha0 : 0 ≤ ka) (hka : ka.toNat < st.length) (hb0 : 0 ≤ kb)
    (hkb : kb.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls st) q s (xbBinDblLd ka kb) (xjRes ε Φ0 ls (st.take s.pb)) (fun _ => True) (fun _ => True) :=
  XTr.bind (xap_loadDouble _ _) (fun _ => xap_loadDouble _ _)
    (xtr_loadDoubleP rfl (Or.inl rfl) (fun _ _ _ h => h) hnv hls ha0 hka hN)
    (xtr_loadDoubleP ((xtk_loadDouble _ _).pend ε.i s) (Or.inr rfl) (fun _ _ _ h => h) hnv hls hb0 hkb hN)

theorem xpk_xbBinDblLd (ka kb : Int) : XPk (xbBinDblLd ka kb) :=
  XPk.bind (XPk.of_tk (xtk_loadDouble _ _)) fun _ => XPk.of_tk (xtk_loadDouble _ _)

/-- **Non-fused binop with double feedback.** -/
theorem xwp_binDbl {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_DOUBLE) (hd2 : 2 ≤ d) (hd : st.length = d.toNat)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpk : (d - 2).toNat < s.pkind.length)
    (hnv : s.virt = false → st.length ≤ s.pb) (hc : XCF ε.i q s (jexec (genBinop pc op d none) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genBinop pc op d none) ε.i s).2 (d.toNat - 1) -∗
      xjKDP ε Φ q (jexec (genBinop pc op d none) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genBinop_dbl hst] at hc ⊢
  have hka : (d - 2).toNat < st.length := by omega
  have hkb : (d - 1).toNat < st.length := by omega
  have e : d.toNat - 1 = (d - 2).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := 0) (P := fun _ => True)
    (Q := fun g => (xbIsArith op → IsNum (g .GPR)[RAX]!) ∧ (¬ xbIsArith op → xbBool (g .GPR)[RAX]!))
    (fun hN => XTr.bind (xap_xbBinDblLd _ _) (fun _ => xap_xbBinDblOp op)
      (xtr_xbBinDblLd hnv hls (by omega) hka (by omega) hkb hN) xtr_xbBinDblOp)
    (XAp.bind (xap_xbBinDblLd _ _) fun _ => xap_xbBinDblOp op)
    ((XPk.bind (xpk_xbBinDblLd _ _) fun _ => XPk.of_tk (xtk_xbBinDblOp op)) ε.i s) ?_
    (fun g h => ?_) (fun g h ht => ?_) (by split <;> decide) (fun _ => trivial) (by simp) (by omega) hka
    hpk hnv hq hr hrip hls hs hc
  · intro g _ ha
    exact XTyM.bind (XTyM.bind (XTyM.of_tk (xtk_loadDouble _ _)) fun _ => XTyM.of_tk (xtk_loadDouble _ _))
      (fun _ => XTyM.of_tk (xtk_xbBinDblOp op)) ε.i s ha
  · by_cases hn : xbIsArith op
    · exact xb_valOk_num (h.1 hn)
    · exact xb_valOk_bool (h.2 hn)
  · by_cases hn : xbIsArith op
    · rw [if_pos hn] at ht; exact absurd ht (by decide)
    · exact h.2 hn

/-- **Fused double compare-and-branch.** -/
theorem xwp_binDblF {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op b t : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_DOUBLE) (hcmp : isCompare op) (hd2 : 2 ≤ d)
    (hd : st.length = d.toNat) (hq : q < 2 ^ 31) (hdep : ε.i.fc.depthAt t = d.toNat - 2)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpb : d.toNat ≤ s.pb + 2)
    (hnv : s.virt = false → st.length ≤ s.pb)
    (hc : XCF ε.i q s (jexec (genBinop pc op d (some (b, t))) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genBinop pc op d (some (b, t))) ε.i s).2 (d.toNat - 2) -∗
      ▷ xjKJ ε Φ t s.head -∗ xjKDP ε Φ q (jexec (genBinop pc op d (some (b, t))) ε.i s).2 s ls st -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨cc, hcc, e, -⟩ := jexec_genBinop_dblF (b := b) (t := t) (d := d) (op := op) (i := ε.i) (s := s) hst hcmp
  rw [e] at hc ⊢
  have hka : (d - 2).toNat < st.length := by omega
  have hkb : (d - 1).toNat < st.length := by omega
  have T : ∀ {rs}, XFr rs (fun _ : Regs => True) := fun _ _ _ h => h
  refine xwp_tyJump (kb := 0) (P := fun _ => True) (Q := fun _ => True)
    (fun hN => XTr.bind (xap_xbBinDblLd _ _) (fun _ => XAp.bind (xap_genDblCompare op) fun _ =>
        XAp.bind (xap_MOVZX8 _ _) fun _ => xap_TEST _ _ _)
      (xtr_xbBinDblLd hnv hls (by omega) hka (by omega) hkb hN)
      (xtr_of_meq (m' := (genDblCompare op >>= fun _ => MOVZX8 RAX RAX) >>= fun _ => TEST 0 RAX RAX)
        (by simp only [bind_assoc])
        (XTr.bind (XAp.bind (xap_genDblCompare op) fun _ => xap_MOVZX8 _ _) (fun _ => xap_TEST _ _ _)
          ((xtr_dblCmp01 T).conseq (fun _ h => h) (fun _ _ => trivial)) (xtr_raxop (by simp) T))))
    (XAp.bind (xap_xbBinDblLd _ _) fun _ => XAp.bind (xap_genDblCompare op) fun _ =>
        XAp.bind (xap_MOVZX8 _ _) fun _ => xap_TEST _ _ _) ?_ (fun _ => trivial) ?_ (by omega) (by omega)
    (by rw [hdep]; omega) hlab hq hr hrip hls hs hc
  · intro g _ ha
    exact XTyM.bind (XTyM.bind (XTyM.of_tk (xtk_loadDouble _ _)) fun _ => XTyM.of_tk (xtk_loadDouble _ _))
      (fun _ => XTyM.of_tk (by unfold genDblCompare; xtk)) ε.i s ha
  · rcases hcc with rfl | rfl <;> decide

end
end

end SafeJIT.X86.Jit
