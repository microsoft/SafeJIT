import SafeJIT.X86.Jit.XBinUn

/-! # x86 JIT: double operands and the double-feedback unary operators

`loadDouble`, `canonNan`, SSE instruction rules, a store-less typed tail (`xwp_tyNone`), and
`genUnop` with double feedback (`NEG`/`INC`/`DEC`/`TONUM`). -/

set_option linter.unusedSectionVars false
namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
theorem xb_ext_patch {s0 s1 : JS} {a : Nat} (h : XExt s0 s1) (ha : s0.buf.length ≤ a)
    (ha4 : a + 4 ≤ s1.buf.length) : XExt s0 (xbPatch a s1) := by
  obtain ⟨⟨bs, eb⟩, ⟨fs, ef, hf⟩, ⟨gs, eg, hg⟩, hl⟩ := h
  have hlen : s1.buf.length = s0.buf.length + bs.length := by rw [eb]; simp
  let r := relTo a s1.buf.length
  refine ⟨⟨(((bs.set (a - s0.buf.length) (r.extractLsb' 0 8)).set (a - s0.buf.length + 1) (r.extractLsb' 8 8)).set
    (a - s0.buf.length + 2) (r.extractLsb' 16 8)).set (a - s0.buf.length + 3) (r.extractLsb' 24 8), ?_⟩, ⟨fs, by simp [ef], fun f hm => ?_⟩, ⟨gs, by simp [eg], fun g hm => ?_⟩,
    by simpa [xbPatch] using hl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, a = s0.buf.length + j := ⟨a - s0.buf.length, by omega⟩
    simp only [xbPatch, r]
    rw [eb]
    simp only [Nat.add_sub_cancel_left, Nat.add_assoc, xb_set_app]
  · have := hf f hm; simp only [xbPatch_len]; omega
  · have := hg g hm; simp only [xbPatch_len]; omega

theorem xb_ext_app (s : JS) (bs : List Byte) : XExt s { s with buf := s.buf ++ bs } :=
  ⟨⟨bs, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

theorem xap_xbIte (c : Nat) {thn els : JM Unit} (ht : XAp thn) (he : XAp els) :
    XAp (xbIte c thn els) := fun i s => by
  rw [jexec_xbIte]
  have X1 : XExt s (xbS1 c s) := xb_ext_app s _
  have X2 := X1.trans (ht i (xbS1 c s))
  have l2 := (ht i (xbS1 c s)).len
  generalize (jexec thn i (xbS1 c s)).2 = T at X2 l2 ⊢
  simp only [xbS1_buf, List.length_append, List.length_cons, List.length_nil] at l2
  have X3 : XExt s (xbSJ T) := X2.trans (xb_ext_app T _)
  have X4 := xb_ext_patch (a := s.buf.length + 2) X3 (by omega) (by simp; omega)
  have X5 := X4.trans (he i _)
  have l5 := (he i (xbPatch (s.buf.length + 2) (xbSJ T))).len
  simp only [xbPatch_len, xbSJ_buf, List.length_append, List.length_cons, List.length_nil] at l5
  exact xb_ext_patch X5 (by omega) (by omega)

section
variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- SSE instructions: no general register changes. -/
theorem xtr_xmm {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = CVTSI2SD32 XMM0 T1 ∨ m = CVTSI2SD32 XMM1 T1 ∨ m = MOVQ_XR XMM0 T1 ∨ m = MOVQ_XR XMM1 T1 ∨
      m = CVTSI2SD32 XMM1 T0 ∨ m = ADDSD XMM0 XMM1 ∨ m = SUBSD XMM0 XMM1 ∨ m = MULSD XMM0 XMM1 ∨
      m = DIVSD XMM0 XMM1 ∨ m = UCOMISD XMM1 XMM0 ∨ m = UCOMISD XMM0 XMM1)
    (hA : XFr [] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

set_option maxHeartbeats 4000000 in
/-- Instructions clobbering `rax`, `rcx` or `r11`. -/
theorem xtr_dclob {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = MOVQ_RX RAX XMM0 ∨ m = BTC RAX 63 ∨ m = LI T0 1 ∨ m = SETCC CC_A RAX ∨
      m = SETCC CC_AE RAX ∨ m = SETCC CC_E RAX ∨ m = SETCC CC_NP RCX ∨ m = ALU ALU_AND 0 RAX RCX)
    (hA : XFr [RAX, RCX, T0] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RAX, RCX, T0]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_cmpBox {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [] A) :
    XTr ε I q s (ALU ALU_CMP 1 RAX T0) R (fun g => A g ∧ (g .GPR)[T0]! = INT_BOX)
      (fun g => A g ∧ (g .CF = 1#1 → (g .GPR)[RAX]! < INT_BOX)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  have h11 := hAf.2
  simp only [T0, R11] at h11
  simp only [hcf, hgpr]; xjget
  rw [h11]
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp [BitVec.usubOverflow, BitVec.lt_def]

theorem xtr_liNan {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RAX] A) :
    XTr ε I q s (LI RAX CANON_NAN.toInt) R A (fun g => A g ∧ IsNum (g .GPR)[RAX]!) :=
  (xtr_LIw CANON_NAN (by simp) hA).conseq (fun _ h => h) fun _ ⟨h1, h2⟩ => ⟨h1, by
    rw [h2]; unfold IsNum; left; decide⟩

theorem jexec_canonNan (r : Nat) (i : JIn) (s : JS) :
    (jexec (canonNan r) i s).2 = (jexec ((LI T0 INT_BOX.toInt >>= fun _ => ALU ALU_CMP 1 r T0) >>= fun _ =>
      xbFwd CC_B (LI r CANON_NAN.toInt)) i s).2 := by
  simp [canonNan, xbFwd, jexec_bind]

/-- **`canonNan rax`**: `rax` becomes a valid number. -/
theorem xtr_canonNan {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RAX, T0] A) :
    XTr ε I q s (canonNan RAX) R A (fun g => A g ∧ IsNum (g .GPR)[RAX]!) := by
  refine XTr.of_eq (jexec_canonNan RAX ε.i s) ?_
  refine XTr.bind (XAp.bind (xap_LI _ _) fun _ => xap_ALU _ _ _ _) (fun _ => xap_xbFwd _ (xap_LI _ _))
    (XTr.bind (xap_LI _ _) (fun _ => xap_ALU _ _ _ _) (xtr_LIw INT_BOX (by simp) (hA.mono (by simp)))
      (xtr_cmpBox (hA.mono (by simp)))) ?_
  have hA1 : XFr [RAX] A := hA.mono (by simp)
  refine xtr_fwd (P' := A) (by decide) (xap_LI _ _) ?_ (xtr_liNan hA1) ?_ ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hc, hg]; exact h2⟩
  · rintro f ⟨h1, h2⟩ hc
    rw [show (128#8 ||| BitVec.ofNat 8 CC_B).extractLsb' 0 4 = 2#4 by decide, ccHolds_b] at hc
    exact ⟨h1, Or.inl (h2 hc)⟩
  · exact fun f h _ => h.1

def xbLdTail (x : Nat) (t : Nat) : JM Unit :=
  if t = AT_INT then CVTSI2SD32 x T1
  else if t = AT_DOUBLE then MOVQ_XR x T1
  else (do tagOf T1; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) >>= fun _ =>
    xbIte CC_NE (CVTSI2SD32 x T1) (deoptIf (some CC_AE) >>= fun _ => MOVQ_XR x T1)

theorem jexec_loadDouble (x : Nat) (k : Int) (i : JIn) (s : JS) :
    (jexec (loadDouble x k) i s).2 =
      (jexec (loadStack T1 k >>= fun _ => xbLdTail x (s.stype.getD k.toNat 0)) i s).2 := by
  have e1 := xtk_loadStack T1 k i s
  simp only [xbTys, Prod.mk.injEq] at e1
  simp only [loadDouble, jexec_bind, stypeAt, jexec_get, e1.1, xbLdTail, xbIte]
  generalize s.stype.getD k.toNat 0 = t
  have hp : ∀ (a : JS), (jexec (Pure.pure t : JM Nat) i a) = (t, a) := fun _ => rfl
  simp only [hp]
  by_cases h1 : t = AT_INT
  · simp [h1]
  by_cases h2 : t = AT_DOUBLE
  · simp [h2]
  simp [h1, h2, jexec_bind]

theorem xap_xbLdTail (x t : Nat) : XAp (xbLdTail x t) := by
  unfold xbLdTail
  exact XAp.ite (xap_CVTSI2SD32 _ _) (XAp.ite (xap_MOVQ_XR _ _) (XAp.bind (xap_tagcmp _) fun _ =>
    xap_xbIte _ (xap_CVTSI2SD32 _ _) (XAp.bind (xap_deoptIf _) fun _ => xap_MOVQ_XR _ _)))

theorem xap_loadDouble (x : Nat) (k : Int) : XAp (loadDouble x k) := fun i s => by
  rw [jexec_loadDouble]; exact XAp.bind (xap_loadStack _ _) (fun _ => xap_xbLdTail _ _) i s

theorem xtk_loadDouble (x : Nat) (k : Int) : XTk (loadDouble x k) := by
  unfold loadDouble; xtk

section
variable [HG : HeapGS]
/-- **`loadDouble x k`**: safe (it clobbers `r10`, `r11`, and deopts on a non-number). -/
theorem xtr_loadDouble {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {I A : Regs → Prop} {x : Nat} {k : Int} (hx : x = XMM0 ∨ x = XMM1) (hA : XFr [T0, T1] A)
    (hI : ∀ g, I g → XLocOk g ls ∧ XPendAt s.pkind s.parg s.pb g ls st)
    (hvirt : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε I q s (loadDouble x k) (xjRes ε Φ0 ls (st.take s.pb)) A A := by
  have h0 : XFr [] A := hA.mono (by simp)
  refine XTr.of_eq (jexec_loadDouble x k ε.i s) ?_
  refine XTr.bind (xap_loadStack _ _) (fun _ => ?_) (XTr.conseq (xtr_loadStack (Φ0 := Φ0) (rd := T1)
    (A := A) (by simp) (Or.inl (by decide)) (hA.mono (by simp)) hI hvirt hls hk0 hk hN) (fun _ h => h) (fun _ h => h.1)) ?_
  · exact xap_xbLdTail _ _
  have e1 := xtk_loadStack T1 k ε.i s
  simp only [xbTys, Prod.mk.injEq] at e1
  unfold xbLdTail
  split
  · exact xtr_xmm (by rcases hx with rfl | rfl <;> simp) h0
  split
  · exact xtr_xmm (by rcases hx with rfl | rfl <;> simp) h0
  refine XTr.bind (xap_tagcmp _) (fun _ => xap_xbIte _ (xap_CVTSI2SD32 _ _) (XAp.bind (xap_deoptIf _) fun _ => xap_MOVQ_XR _ _)) (xtr_tagcmp (by simp) (hA.mono (by simp))) ?_
  refine xtr_ite (Pt := A) (Pe := A) (by decide) (xap_CVTSI2SD32 _ _) (XAp.bind (xap_deoptIf _) fun _ => xap_MOVQ_XR _ _) hA.stab hA.stab
    (xtr_xmm (by rcases hx with rfl | rfl <;> simp) h0) (fun s' => ?_) (fun _ h _ => h) (fun _ h _ => h)
  refine XTr.bind (xap_deoptIf _) (fun _ => xap_MOVQ_XR _ _)
    (XTr.conseq (xtr_deoptIf (by decide) hA.stab) (fun _ h => h) (fun _ h => h.1)) ?_
  exact xtr_xmm (by rcases hx with rfl | rfl <;> simp) h0


/-- **A typed operator's code without a store** (e.g. a guard leaving the stack unchanged). -/
theorem xwp_tyNone {α} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {m : JM α} {P Q : Regs → Prop} {n : Nat}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls st) q s m (xjRes ε Φ ls (st.take s.pb)) P Q)
    (hpe : xbPend (jexec m ε.i s).2 = xbPend s)
    (hty : ∀ g, Q g → xbAl ls st s → XTyW ls st s (jexec m ε.i s).2) {kb : Nat}
    (hP : (∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v) → P f)
    (hd : st.length = n) (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hc : XCF ε.i q s (jexec m ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec m ε.i s).2 n -∗ xjKDP ε Φ q (jexec m ε.i s).2 s ls st -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  simp only [xbPend, Prod.mk.injEq] at hpe
  obtain ⟨e1, e2, e3, -⟩ := hpe
  iintro #Hx HKF HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hpend, HR, #HPV⟩ := xb_resP $$ HR
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave %hal := xb_ty_al $$ Hty
  ihave %hB := xb_ty_boolAt (kb := kb) $$ Hty
  have T := hm hN ε.msk Φ f hc hs.stB hfit hlen hq (XRk.of_pend hr hpend) hrip (hP hB)
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kdp rfl (XExt.refl _)) $$ HKD HPV
  iintro %g %⟨hrg, hripg, hQ⟩ HR
  ihave Hty := xb_ty_W (hty g hQ hal) $$ Hty
  unfold xjKFP
  iapply HKF $$ %g %ls %st %⟨hrg.pend_regs, hripg, hls, hd⟩ Hty [HR HPV]
  · unfold xjResP; rw [e1, e2, e3]
    isplitl []; · ipureintro; exact hrg.2.1.2
    iframe; iexact HPV
  iexact HVC

end
end

/-- The double-feedback operation of `NEG`/`INC`/`DEC` on `xmm0`, result in `rax`. -/
def xbUnDblOp (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then MOVQ_RX RAX XMM0 >>= fun _ => BTC RAX 63
  else LI T0 1 >>= fun _ => CVTSI2SD32 XMM1 T0 >>= fun _ =>
    (if op = Op.INC then ADDSD XMM0 XMM1 else SUBSD XMM0 XMM1) >>= fun _ => MOVQ_RX RAX XMM0

def xbUnDblPre (op : Nat) (k : Int) : JM Unit :=
  loadDouble XMM0 k >>= fun _ => xbUnDblOp op >>= fun _ => canonNan RAX

/-- The double-feedback `TONUM`: a number guard (no code if the operand is known a number). -/
def xbUnTonum (t : Nat) (k : Int) : JM Unit :=
  if t = AT_INT ∨ t = AT_DOUBLE then pure ()
  else loadStack RAX k >>= fun _ => (do tagOf RAX; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) >>= fun _ =>
    deoptIf (some CC_A)

theorem jexec_genUnop_dbl {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_DOUBLE)
    (hop : op ≠ Op.TONUM) :
    (jexec (genUnop pc op d) i s).2 =
      (jexec (xbUnDblPre op (d - 1) >>= fun _ => storeStack RAX (d - 1) AT_DOUBLE) i s).2 := by
  simp only [genUnop, genUnopDouble, jexec_bind, jexec_read, hst, xbUnDblPre, xbUnDblOp]
  simp only [S_DOUBLE, S_INT, S_BOOL, hop]
  by_cases h1 : op = Sep.Op.NEG
  · simp [h1, jexec_bind]
  · simp only [h1]
    by_cases h2 : op = Op.INC
    · simp only [eq_true h2, ite_true]; simp [jexec_bind]
    · simp only [eq_false h2, ite_false]; simp [jexec_bind]

theorem jexec_genUnop_tonum {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_DOUBLE)
    (hop : op = Op.TONUM) :
    (jexec (genUnop pc op d) i s).2 = (jexec (xbUnTonum (s.stype.getD (d - 1).toNat 0) (d - 1)) i s).2 := by
  subst hop
  simp only [genUnop, genUnopDouble, jexec_bind, jexec_read, hst, xbUnTonum, stypeAt]
  simp only [S_DOUBLE, S_INT, S_BOOL]
  simp [jexec_bind]
  split <;> simp [jexec_bind]

section
variable [G : EngineGS]

theorem xap_xbUnDblOp (op : Nat) : XAp (xbUnDblOp op) := by unfold xbUnDblOp; xap
theorem xtk_xbUnDblOp (op : Nat) : XTk (xbUnDblOp op) := by unfold xbUnDblOp; xtk
theorem xap_canonNan (r : Nat) : XAp (canonNan r) := fun i s => by
  rw [jexec_canonNan]
  exact XAp.bind (XAp.bind (xap_LI _ _) fun _ => xap_ALU _ _ _ _) (fun _ => xap_xbFwd _ (xap_LI _ _)) i s
theorem xtk_canonNan (r : Nat) : XTk (canonNan r) := by unfold canonNan; xtk
theorem xap_xbUnDblPre (op : Nat) (k : Int) : XAp (xbUnDblPre op k) :=
  XAp.bind (xap_loadDouble _ _) fun _ => XAp.bind (xap_xbUnDblOp _) fun _ => xap_canonNan _
theorem xtk_xbUnDblPre (op : Nat) (k : Int) : XTk (xbUnDblPre op k) :=
  XTk.bind (xtk_loadDouble _ _) fun _ => XTk.bind (xtk_xbUnDblOp _) fun _ => xtk_canonNan _
theorem xap_xbUnTonum (t : Nat) (k : Int) : XAp (xbUnTonum t k) := by unfold xbUnTonum; xap
theorem xtk_xbUnTonum (t : Nat) (k : Int) : XTk (xbUnTonum t k) := by unfold xbUnTonum; xtk


theorem xtr_xbUnDblOp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbUnDblOp op) R (fun _ => True) (fun _ => True) := by
  have F : XFr [RAX, RCX, T0] (fun _ => True) := fun _ _ _ h => h
  have F0 : XFr [] (fun _ => True) := fun _ _ _ h => h
  unfold xbUnDblOp
  split
  · exact XTr.bind (xap_MOVQ_RX _ _) (fun _ => xap_BTC _ _) (xtr_dclob (by simp) F) (xtr_dclob (by simp) F)
  refine XTr.bind (xap_LI _ _) (fun _ => by xap) (xtr_dclob (by simp) F) ?_
  refine XTr.bind (xap_CVTSI2SD32 _ _) (fun _ => by xap) (xtr_xmm (by simp) F0) ?_
  refine XTr.bind (by xap) (fun _ => xap_MOVQ_RX _ _) ?_ (xtr_dclob (by simp) F)
  split <;> exact xtr_xmm (by simp) F0

section
variable [HG : HeapGS]

/-- **`NEG`/`INC`/`DEC`/`TONUM` with double feedback.** -/
theorem xwp_unDbl {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_DOUBLE) (hd1 : 1 ≤ d) (hd : st.length = d.toNat)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpk : (d - 1).toNat < s.pkind.length)
    (hnv : s.virt = false → st.length ≤ s.pb) (hc : XCF ε.i q s (jexec (genUnop pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genUnop pc op d) ε.i s).2 d.toNat -∗
      xjKDP ε Φ q (jexec (genUnop pc op d) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  have hk : (d - 1).toNat < st.length := by omega
  have F : XFr [RAX, RCX, T0] (fun _ => True) := fun _ _ _ h => h
  by_cases hop : op = Op.TONUM
  · rw [jexec_genUnop_tonum hst hop] at hc ⊢
    refine xwp_tyNone (kb := 0) (P := fun _ => True) (Q := fun _ => True) (fun hN => ?_)
      ((xtk_xbUnTonum _ _).pend ε.i s) (fun g _ _ => XTyW.of_tys (xtk_xbUnTonum _ _ ε.i s)) (fun _ => trivial) hd hq hr hrip hls hs hc
    unfold xbUnTonum
    split
    · exact XTr.nocode (by simp)
    refine XTr.bind (xap_loadStack _ _) (fun _ => by xap) (XTr.conseq (xtr_loadStack (Φ0 := Φ) (ls := ls)
      (st := st) (rd := RAX) (k := d - 1) (A := fun _ => True) (by simp) (Or.inl (by decide)) (fun _ _ _ h => h)
      (fun _ h => h) hnv hls (by omega)
      hk hN) (fun _ h => h) (fun _ _ => trivial)) ?_
    refine XTr.bind (xap_tagcmp _) (fun _ => by xap) (xtr_tagcmp (by simp) (fun _ _ _ h => h)) ?_
    exact xtr_deoptT (by decide)
  rw [jexec_genUnop_dbl hst hop] at hc ⊢
  have e : d.toNat = (d - 1).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := 0) (P := fun _ => True) (Q := fun g => True ∧ IsNum (g .GPR)[RAX]!)
    (fun hN => ?_) (xap_xbUnDblPre _ _) ((xtk_xbUnDblPre _ _).pend ε.i s)
    (fun g _ _ => XTyW.of_tys (xtk_xbUnDblPre _ _ ε.i s))
    (fun g h => xb_valOk_num h.2) (fun g h ht => absurd ht (by decide)) (by decide) (fun _ => trivial)
    (by simp) (by omega) hk hpk hnv hq hr hrip hls hs hc
  unfold xbUnDblPre
  refine XTr.bind (xap_loadDouble _ _) (fun _ => XAp.bind (xap_xbUnDblOp _) fun _ => xap_canonNan _)
    (xtr_loadDouble (Φ0 := Φ) (ls := ls) (st := st) (A := fun _ => True) (Or.inl rfl) (fun _ _ _ h => h)
      (fun _ h => h) hnv hls (by omega) hk hN) ?_
  exact XTr.bind (xap_xbUnDblOp _) (fun _ => xap_canonNan _) xtr_xbUnDblOp (xtr_canonNan (fun _ _ _ h => h))

end
end

end SafeJIT.X86.Jit
