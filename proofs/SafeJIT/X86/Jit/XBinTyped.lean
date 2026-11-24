import SafeJIT.X86.Jit.XBinGen

/-! # x86 JIT: typed operator code (shared tools)

The bool guard, valid results (`int`/`double`/`bool` values) and the generic "typed prefix,
then store" theorem `xwp_tyStore`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xb_bool_of_xor {v : BitVec 64} (h : (v ^^^ V_FALSE).toNat < 2) : xbBool v := by
  have h' : (v ^^^ V_FALSE) < 2#64 := by rw [BitVec.lt_def]; simpa using h
  unfold xbBool V_TRUE V_FALSE at *
  bv_decide

theorem xb_cf_one {g : Regs} (h : ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 CC_AE).extractLsb' 0 4)) :
    g .CF = 1#1 := by
  rw [show (128#8 ||| BitVec.ofNat 8 CC_AE).extractLsb' 0 4 = 3#4 by decide, ccHolds_ae] at h
  revert h; generalize g .CF = c; bv_decide

section
variable [G : EngineGS]

theorem xap_guardBool (r : Nat) (k : Int) : XAp (guardBool r k) := by
  unfold guardBool
  refine XAp.bind (xap_stypeAt k) fun t => ?_
  split
  · exact XAp.pure _
  · xap


/-- A 64-bit constant into a scratch register. -/
theorem xtr_LIw {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {rd : Nat} (w : BitVec 64)
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = T0 ∨ rd = T1) (hA : XFr [rd] A) :
    XTr ε I q s (LI rd w.toInt) R A (fun g => A g ∧ (g .GPR)[rd]! = w) :=
  (xtr_LI (by omega) (Or.inl (by rcases hrd with h | h | h | h | h <;> subst h <;> decide)) hA
    (xb_toInt_bnd w)).conseq (fun _ h => h) fun _ ⟨h1, h2⟩ => ⟨h1, by rw [h2, BitVec.ofInt_toInt]⟩

theorem xtr_xorcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop}
    (hA : XFr [T0] A) :
    XTr ε I q s (do ALU ALU_XOR 1 T0 RAX; ALUI ALU_CMP 1 T0 2 : JM Unit) R
      (fun g => A g ∧ (g .GPR)[T0]! = V_FALSE)
      (fun g => A g ∧ (g .CF = 1#1 ↔ ((g .GPR)[RAX]! ^^^ V_FALSE).toNat < 2)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  have h11 := hAf.2
  simp only [T0, R11] at h11
  simp only [hcf, hgpr]; xjget
  rw [h11, BitVec.xor_comm V_FALSE]
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp [BitVec.usubOverflow]

/-- **The bool guard** on `rax`: no code if the compiler knows it's a bool. -/
theorem xtr_guardBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {k : Int}
    (hA : XFr [T0] A) :
    XTr ε I q s (guardBool RAX k) R
      (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RAX]!))
      (fun g => A g ∧ xbBool (g .GPR)[RAX]!) := by
  have hA' : XFr [T0] (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RAX]!)) :=
    XFr.and_reg (r := RAX) (p := fun v => s.stype.getD k.toNat 0 = AT_BOOL → xbBool v) hA
      (by decide) (by decide)
  by_cases h : s.stype.getD k.toNat 0 = AT_BOOL
  all_goals have h' := h; rw [List.getD_eq_getElem?_getD] at h'
  · exact XTr.of_eq (m' := (pure () : JM Unit)) (by simp [guardBool, stypeAt, jexec_bind, h'])
      (XTr.conseq (XTr.nocode (by simp)) (fun _ h => h) (fun _ hg => ⟨hg.1, hg.2 h⟩))
  refine XTr.of_eq (m' := (LI T0 V_FALSE.toInt >>= fun _ =>
      (do ALU ALU_XOR 1 T0 RAX; ALUI ALU_CMP 1 T0 2 : JM Unit)) >>= fun _ =>
      deoptIf (some CC_AE) >>= fun _ => refine k AT_BOOL)
    (by simp [guardBool, stypeAt, jexec_bind, h']) ?_
  refine XTr.bind (by xap) (fun _ => by xap)
    (XTr.bind (xap_LI _ _) (fun _ => by xap) (xtr_LIw (A := fun g => A g ∧ _) V_FALSE (by simp) hA')
      (xtr_xorcmp (A := fun g => A g ∧ _) hA')) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA'.stab f g hg hz hs hp hc ho hm h1, by rw [hc, hg]; exact h2⟩
  refine XTr.conseq (XTr.nocode (jexec_refine_buf ..)) (fun _ h => h) ?_
  rintro g ⟨⟨hAg, hc⟩, hn⟩
  exact ⟨hAg.1, xb_bool_of_xor (hc.1 (xb_cf_one hn))⟩

theorem xtym_guardBoolT {ls st : List (BitVec 64)} {k : Int} (hk : k.toNat < st.length) (hb : xbBool st[k.toNat]) :
    XTyM ls st (guardBool RAX k) :=
  xtym_guardBool RAX hk fun v hv => by
    rw [List.getElem?_eq_getElem hk] at hv; cases hv; exact hb

/-- Code on `rax` that only clobbers `rax` (and the flags). -/
theorem xtr_raxop {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {m : JM Unit}
    (hm : m = TEST 0 RAX RAX ∨ m = NEG 0 RAX ∨ m = NOT 0 RAX ∨ m = ALUI ALU_ADD 0 RAX 1 ∨
      m = ALUI ALU_SUB 0 RAX 1)
    (hA : XFr [RAX] A) : XTr ε I q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_mov32 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop}
    (hA : XFr [RAX] A) :
    XTr ε I q s (MOV32 RAX RAX) R A (fun g => A g ∧ ∃ y : BitVec 32, (g .GPR)[RAX]! = y.setWidth 64) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget
  exact ⟨_, rfl⟩

theorem xtr_orT0 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {p : BitVec 64 → Prop}
    (hA : XFr [RAX] A) :
    XTr ε I q s (ALU ALU_OR 1 RAX T0) R (fun g => A g ∧ p ((g .GPR)[RAX]! ||| (g .GPR)[T0]!)) (fun g => A g ∧ p (g .GPR)[RAX]!) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  simp only [hgpr]; xjget
  exact hAf.2

theorem xtr_boxInt {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop}
    (hA : XFr [RAX, T0] A) : XTr ε I q s (boxInt RAX) R A (fun g => A g ∧ IsNum (g .GPR)[RAX]!) := by
  unfold boxInt
  refine XTr.bind (xap_emit _ _ _ _ _ _ _) (fun _ => XAp.bind (xap_LI _ _) fun _ => xap_ALU _ _ _ _)
    (xtr_mov32 (hA.mono (by simp))) ?_
  have hA1 : XFr [T0] (fun g => A g ∧ ∃ y : BitVec 32, (g .GPR)[RAX]! = y.setWidth 64) :=
    XFr.and_reg (r := RAX) (p := fun v => ∃ y : BitVec 32, v = y.setWidth 64) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (xap_LI _ _) (fun _ => xap_ALU _ _ _ _) (xtr_LIw INT_BOX (by simp) hA1) ?_
  refine XTr.conseq (xtr_orT0 (A := A) (p := IsNum) (hA.mono (by simp))) ?_ (fun _ h => h)
  rintro g ⟨⟨hAg, y, hy⟩, ht⟩
  refine ⟨hAg, ?_⟩
  rw [hy, ht]; unfold IsNum INT_BOX; right; bv_decide

theorem xtr_boxBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop}
    (hA : XFr [RAX, T0] A) :
    XTr ε I q s (boxBool RAX) R (fun g => A g ∧ ((g .GPR)[RAX]! = 0#64 ∨ (g .GPR)[RAX]! = 1#64))
      (fun g => A g ∧ xbBool (g .GPR)[RAX]!) := by
  unfold boxBool
  have hA1 : XFr [T0] (fun g => A g ∧ ((g .GPR)[RAX]! = 0#64 ∨ (g .GPR)[RAX]! = 1#64)) :=
    XFr.and_reg (r := RAX) (p := fun v => v = 0#64 ∨ v = 1#64) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (xap_LI _ _) (fun _ => xap_ALU _ _ _ _) (xtr_LIw V_FALSE (by simp) hA1) ?_
  refine XTr.conseq (xtr_orT0 (A := A) (p := xbBool) (hA.mono (by simp))) ?_ (fun _ h => h)
  rintro g ⟨⟨hAg, h01⟩, ht⟩
  refine ⟨hAg, ?_⟩
  rw [ht]; unfold xbBool V_TRUE V_FALSE
  rcases h01 with h | h <;> rw [h] <;> decide

set_option maxHeartbeats 1000000 in
theorem xtr_setcc01 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {c : Nat}
    (hc : c = CC_E ∨ c = CC_NE ∨ c = CC_L ∨ c = CC_GE ∨ c = CC_LE ∨ c = CC_G)
    (hA : XFr [RAX] A) : XTr ε I q s (do SETCC c RAX; MOVZX8 RAX RAX : JM Unit) R A
      (fun g => A g ∧ ((g .GPR)[RAX]! = 0#64 ∨ (g .GPR)[RAX]! = 1#64)) := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [CC_E, CC_NE, CC_L, CC_GE, CC_LE, CC_G]
  all_goals
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget
  generalize gprAt _ 0 = x
  split <;> bv_decide

/-- `setBool c`: a boolean in `rax`. -/
theorem xtr_setBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {c : Nat}
    (hc : c = CC_E ∨ c = CC_NE ∨ c = CC_L ∨ c = CC_GE ∨ c = CC_LE ∨ c = CC_G)
    (hA : XFr [RAX, T0] A) : XTr ε I q s (setBool c) R A (fun g => A g ∧ xbBool (g .GPR)[RAX]!) := by
  refine XTr.of_eq (m' := (do SETCC c RAX; MOVZX8 RAX RAX : JM Unit) >>= fun _ => boxBool RAX)
    (by simp [setBool, jexec_bind]) ?_
  exact XTr.bind (by xap) (fun _ => by unfold boxBool; xap) (xtr_setcc01 hc (hA.mono (by simp)))
    (xtr_boxBool hA)

theorem xtr_deoptT {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c : Nat} (hc : c < 16) :
    XTr ε I q s (deoptIf (some c)) R (fun _ => True) (fun _ => True) :=
  XTr.conseq (xtr_deoptIf hc (fun _ _ _ _ _ _ _ _ _ h => h)) (fun _ h => h) (fun _ _ => trivial)

section
variable [HG : HeapGS]

theorem xb_valOk_bool {v : BitVec 64} (h : xbBool v) : ⊢ valOk v := by
  unfold valOk; iright; ileft; ipureintro
  unfold IsSpecial ptrMask
  rcases h with rfl | rfl <;> decide

theorem xb_valOk_num {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact h

theorem xb_ty_boolAt {s : JS} {ls st : List (BitVec 64)} {kb : Nat} :
    xtyOk s ls st ⊢ ⌜∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v⌝ := by
  cases h : st[kb]? with
  | none => iintro -; ipureintro; intro v hv; cases hv
  | some v =>
    iintro #Hty
    ihave %h2 := xb_ty_bool h $$ Hty
    ipureintro; intro v' hv'; cases hv'; exact h2

theorem jexec_storeStack_tys (r : Nat) (k : Int) (t : Nat) (i : JIn) (s : JS) :
    (jexec (storeStack r k t) i s).2.stype = s.stype.set k.toNat t ∧
    (jexec (storeStack r k t) i s).2.ssrc = s.ssrc.set k.toNat (-1) ∧
    (jexec (storeStack r k t) i s).2.ltype = s.ltype := by
  cases h : s.virt <;> simp [storeStack, stackOff, setPending, jexec_bind, h, MOV, jexec_emit]

/-- The pending state of `s`. -/
def xbPend (s : JS) : List Nat × List (BitVec 64) × Nat × Bool := (s.pkind, s.parg, s.pb, s.virt)

theorem XTk.pend {α} {m : JM α} (h : XTk m) (i : JIn) (s : JS) : xbPend (jexec m i s).2 = xbPend s := by
  have := h i s; simp only [xbTys, Prod.mk.injEq] at this; simp only [xbPend, this]

/-- `m` keeps the pending state. -/
def XPk {α} (m : JM α) : Prop := ∀ i s, xbPend (jexec m i s).2 = xbPend s

theorem XPk.bind {α β} {m : JM α} {k : α → JM β} (h1 : XPk m) (h2 : ∀ a, XPk (k a)) : XPk (m >>= k) :=
  fun i s => by rw [jexec_bind, h2, h1]
theorem XPk.ite {α} {c : Prop} [Decidable c] {a b : JM α} (ha : XPk a) (hb : XPk b) :
    XPk (if c then a else b) := by split <;> assumption
theorem XPk.of_tk {α} {m : JM α} (h : XTk m) : XPk m := h.pend
theorem xpk_refine (k : Int) (t : Nat) : XPk (refine k t) := fun i s => by
  simp only [refine, jexec_bind, jexec_modify, jexec_get]; split <;> simp [xbPend]
theorem xpk_guardInt (r : Nat) (k : Int) : XPk (guardInt r k) := by
  unfold guardInt
  refine XPk.bind (XPk.of_tk (xtk_stypeAt k)) fun t => ?_
  dsimp only
  split
  · exact XPk.bind (XPk.of_tk (by xtk)) fun _ => XPk.bind (XPk.of_tk (by xtk)) fun _ =>
      XPk.bind (XPk.of_tk (xtk_deoptIf _)) fun _ => XPk.bind (xpk_refine _ _) fun _ => XPk.of_tk (by xtk)
  · exact XPk.of_tk (by xtk)
theorem xpk_guardBool (r : Nat) (k : Int) : XPk (guardBool r k) := by
  unfold guardBool
  refine XPk.bind (XPk.of_tk (xtk_stypeAt k)) fun t => ?_
  split
  · exact XPk.of_tk (by xtk)
  · exact XPk.bind (XPk.of_tk (by xtk)) fun _ => XPk.bind (XPk.of_tk (by xtk)) fun _ =>
      XPk.bind (XPk.of_tk (by xtk)) fun _ => XPk.bind (XPk.of_tk (xtk_deoptIf _)) fun _ => xpk_refine _ _

/-- **A typed operator's code**: a prefix `m` (loads, guards, arithmetic) leaving a valid result
in `r`, stored to entry `k` with type `t`; the operands may be pending. -/
theorem xwp_tyStore {α} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {m : JM α} {P Q : Regs → Prop} {r : Nat} {k : Int} {t : Nat}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls st) q s m (xjRes ε Φ ls (st.take s.pb)) P Q) (ha : XAp m)
    (hpe : xbPend (jexec m ε.i s).2 = xbPend s)
    (hty : ∀ g, Q g → xbAl ls st s → XTyW ls st s (jexec m ε.i s).2)
    (hv : ∀ g, Q g → ⊢ valOk (g .GPR)[r]!) (hb : ∀ g, Q g → t = AT_BOOL → xbBool (g .GPR)[r]!)
    (htA : t ≠ AT_ARRAY) {kb : Nat}
    (hP : (∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v) → P f)
    (hrr : r = RAX ∨ r = RDX ∨ r = T0) (hk0 : 0 ≤ k) (hk : k.toNat < st.length)
    (hpk : k.toNat < s.pkind.length) (hnv : s.virt = false → st.length ≤ s.pb)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (m >>= fun _ => storeStack r k t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (m >>= fun _ => storeStack r k t) ε.i s).2 (k.toNat + 1) -∗
      xjKDP ε Φ q (jexec (m >>= fun _ => storeStack r k t) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c2⟩ := XCF.bind ha (fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  have x2 := xap_storeStack r k t ε.i (jexec m ε.i s).2
  have x1 := ha ε.i s
  generalize hs1 : (jexec m ε.i s).2 = s1 at c1 c2 x1 x2 hty hpe ⊢
  simp only [xbPend, Prod.mk.injEq] at hpe
  obtain ⟨e1, e2, e3, e4⟩ := hpe
  have hs1B : XStB s1 := x1.stB hs.stB
  iintro #Hx HKF HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hpend, HR, #HPV⟩ := xb_resP $$ HR
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave %hal := xb_ty_al $$ Hty
  ihave %hB := xb_ty_boolAt (kb := kb) $$ Hty
  have hPf : P f := hP hB
  have T := hm hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq (XRk.of_pend hr hpend) hrip hPf
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kdp rfl x2) $$ HKD HPV
  iintro %g %⟨hrg, hripg, hQ⟩ HR
  ihave #Hv := hv g hQ
  iapply (xwp_storeStackP (s := s1) (r := r) (k := k) (t := t) hrr hk0 hk (by rw [e1]; exact hpk) hls hN
    (by rw [e4, e3]; exact hnv) c2 hs1B hfit hrg.pend_regs hripg) $$ Hc Hv [HR HPV]
  · unfold xjResP; rw [e1, e2, e3]
    isplitl []; · ipureintro; exact hrg.2.1.2
    iframe; iexact HPV
  iintro %g' %⟨hrg', hripg'⟩ HR
  obtain ⟨t1, t2, t3⟩ := jexec_storeStack_tys r k t ε.i s1
  ihave Hty := xb_ty_W (hty g hQ hal) $$ Hty
  ihave Hty := xb_ty_store (s' := (jexec (storeStack r k t) ε.i s1).2) (k := k.toNat)
    (t := t) (v := (g .GPR)[r]!) hk htA (hb g hQ) t1 t2 t3 $$ Hty
  unfold xjKFP
  iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp; omega⟩ Hty HR
  iexact HVC

end
end

end SafeJIT.X86.Jit
