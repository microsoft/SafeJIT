import SafeJITX86.Jit.XOpCond

set_option linter.unusedSectionVars false

/-! `GET_ELEM`/`SET_ELEM`/`GET_LENGTH` in x86 JIT code: the generic paths (strategy not
`S_ARRAY`), which load the operands into argument registers and call the runtime helper. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_GE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    (jexec (genInsn pc Sep.Op.GET_ELEM d) i s).2 = (jexec (genGetElem pc d) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [hfb, jexec_map]

theorem xo_ex_SE {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    (jexec (genInsn pc Sep.Op.SET_ELEM d) i s).2 = (jexec (genSetElem pc d) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [hfb, jexec_map]

theorem xo_ex_GL {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    (jexec (genInsn pc Sep.Op.GET_LENGTH d) i s).2 = (jexec (genGetLength pc d) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [hfb, jexec_map]

theorem xo_ex_GE_gen {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc ≠ S_ARRAY) :
    (jexec (genGetElem pc d) i s).2 = (jexec ((loadStack RDI (d - 2) >>= fun _ => loadStack RSI (d - 1)) >>=
      fun _ => callHelper H_GET_ELEM >>= fun _ => storeStack RAX (d - 2) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetElem, jexec_bind, hrd]
  rw [if_pos h, jexec_bind]

theorem xo_ex_SE_gen {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc ≠ S_ARRAY) :
    (jexec (genSetElem pc d) i s).2 = (jexec ((loadStack RDI (d - 3) >>= fun _ => loadStack RSI (d - 2) >>=
      fun _ => loadStack RDX (d - 1)) >>= fun _ => callHelper H_SET_ELEM >>= fun _ =>
      storeStack RAX (d - 3) (s.stype.getD (d - 1).toNat 0)) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genSetElem, jexec_bind, hrd, stypeAt, jexec_get]
  rw [if_pos h]
  have e : ∀ r k s, (jexec (loadStack r k) i s).2.stype = s.stype :=
    fun r k s => congrArg (·.1) (xtk_loadStack r k i s)
  simp [e, List.getD_eq_getElem?_getD, jexec_bind]

theorem xo_ex_GL_gen {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc ≠ S_ARRAY) :
    (jexec (genGetLength pc d) i s).2 = (jexec (loadStack RDI (d - 1) >>=
      fun _ => callHelper H_GET_LENGTH >>= fun _ => storeStack RAX (d - 1) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetLength, jexec_bind, hrd]
  rw [if_pos h, jexec_bind]

section
variable [G : EngineGS] [HG : HeapGS]
set_option maxRecDepth 100000

/-- `xb_ty_store` with the type fact of the stored value given. -/
theorem xo_ty_store {s s' : JS} {ls st : List (BitVec 64)} {k t : Nat} {v : BitVec 64}
    (hk : k < st.length)
    (h1 : s'.stype = s.stype.set k t) (h2 : s'.ssrc = s.ssrc.set k (-1)) (h3 : s'.ltype = s.ltype) :
    xtyOk s ls st ∗ xtyV t v ⊢ xtyOk s' ls (st.take k ++ [v]) := by
  unfold xtyOk
  rw [h1, h2, h3]
  iintro ⟨⟨%ha, #Hs, #Hl⟩, #Ht⟩
  isplitr
  · ipureintro
    intro j hj h0
    simp only [List.length_append, List.length_take, List.length_singleton] at hj
    rw [xb_getD_set] at h0 ⊢
    split at h0
    · simp at h0
    · rename_i hne
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · exfalso
          have e : j = k := by omega
          subst e
          by_cases hl : j < s.ssrc.length
          · exact hne ⟨rfl, hl⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h0; simp at h0
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hjk, if_neg hne]
      exact ha j (by omega) h0
  isplitr
  · imodintro; iintro %j %w %hw
    rw [xb_getD_set]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [if_neg (by omega)]
      iapply Hs; ipureintro
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hjk] at hw; exact hw
    · have e : j = k := by
        rcases Nat.lt_or_ge j (k + 1) with h | h
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hw; cases hw
      subst e
      rw [List.getElem?_append_right (by simp; omega)] at hw
      simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hw
      subst hw
      by_cases hc : j = j ∧ j < s.stype.length
      · rw [if_pos hc]; iexact Ht
      · rw [if_neg hc, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp only [Option.getD_none]
        unfold xtyV
        rw [if_neg (show (0 : Nat) ≠ AT_ARRAY by decide)]; isplitr
        · iempintro
        ipureintro; intro h; cases h
  · iexact Hl

/-- **A helper call whose result is stored**: a prefix `pre` (loading the arguments), the call of
helper `h`, and the store of `rax` (a valid value with `Pv`) to stack entry `k` with type `t`. -/
theorem xo_wp_hstore {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)}
    {q h W k t : Nat} {s : JS} {pre : JM Unit} {Qp : Regs → Prop} {Q : Regs → IP}
    {Q2 : Regs → Regs → IP} {Pv : BitVec 64 → Prop}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε q s pre (xjRes ε Φ ls st) (fun _ => True) Qp)
    (ha : XAp pre) (htk : XTk pre) (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ f1, Qp f1 → ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h →
      g .GPR = (f1 .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q f1 -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B ((jexec pre ε.i s).2.buf.length + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B ((jexec pre ε.i s).2.buf.length + 4)) (.own 1) rwPerm (g .GPR)
          (fun f' => iprop(Q2 f1 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗
            joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hQ : ∀ f1, Qp f1 → xjRes ε Φ ls st ⊢ Q f1 ∗ xjRes ε Φ ls st)
    (hQ2 : ∀ f1 f2, Qp f1 → Q2 f1 f2 ⊢ □ valOk (f2 .GPR)[RAX]! ∗ ⌜Pv (f2 .GPR)[RAX]!⌝)
    (hk : k < st.length) (hT : ∀ v, Pv v → xtyOk s ls st ⊢ xtyV t v)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2 ls st -∗
      xjKF ε Φ (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2 (k + 1) -∗
      xtyOk s ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c23⟩ := XCF.bind ha (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  generalize hs1 : (jexec pre ε.i s).2 = s1 at c1 c2 c3 hspec ⊢
  have x1 : XExt s s1 := hs1 ▸ ha ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ htk ε.i s
  have e2 : (jexec (callHelper h) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB h } :=
    congrArg Prod.snd (jexec_callHelper h hh ε.i s1)
  have k2 : xbTys (jexec (callHelper h) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper h ε.i s1
  have x3 := xap_storeStack RAX (k : Int) t ε.i (jexec (callHelper h) ε.i s1).2
  generalize hs2 : (jexec (callHelper h) ε.i s1).2 = s2 at c2 c3 e2 k2 x2 x3 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB h) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
  have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
  iintro #Hx HKD HKF Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have T := hm hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl (x2.trans x3)) $$ HKD
  iintro %f1 %⟨hr1, hrip1, hp1⟩ HR
  ihave ⟨HQ, HR⟩ := (hQ f1 hp1) $$ HR
  iapply (xo_wp_callR (ε := ε) (Φ := Φ) (ls := ls) (st := st) (h := h) (W := W) (Q := Q f1)
    (Q2 := Q2 f1) hh hW (hspec f1 hp1) hr1 hrip1 hj2) $$ Hx HQ HR
  iintro !> %f2 %⟨hr2, hrip2⟩ HQ2 HR
  ihave ⟨#Hv, %hP⟩ := (hQ2 f1 f2 hp1) $$ HQ2
  iapply (xwp_storeStack (r := RAX) (k := (k : Int)) (t := t) (by decide) (by omega) (by simpa using hk)
    hls hN c3 hs2B hfit hr2 (by rw [hrip2, hl2])) $$ Hc [] HR
  · iexact Hv
  iintro %g %⟨hrg, hripg⟩ HR
  have hst' : (jexec (storeStack RAX (k : Int) t) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack RAX (k : Int) t) ε.i s2).2.buf,
      stype := s2.stype.set k t, ssrc := s2.ssrc.set k (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave #Ht := (hT _ hP) $$ Hty
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans k1)) $$ Hty
  ihave Hty := xo_ty_store (s' := (jexec (storeStack RAX (k : Int) t) ε.i s2).2) (k := k)
    (t := t) (v := (f2 .GPR)[RAX]!) hk
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty Ht]
  · isplitl [Hty]
    · iexact Hty
    · iexact Ht
  unfold xjKF
  rw [Int.toNat_natCast]
  iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp; omega⟩ Hty HR
  inext; iexact HVC

theorem xo_ge_hspec [SafeJIT.Holds rt_get_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 3 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * geWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ (□ valOk (f .GPR)[7]! ∗ □ valOk (f .GPR)[6]!) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * geWx ε.nj)) (geWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          □ valOk (f' .GPR)[0]! ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * geWx ε.nj)) (geWx ε.nj) ∗
          rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_get_elem_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 7 (by decide) (by decide), e 6 (by decide) (by decide)] at M
  iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hb Hs HW HJ Hra HK

/-- `loadStack RDI k; loadStack RSI (k + 1)`. -/
theorem xo_tr_load2 {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q k : Nat} {s : JS}
    (hls : ls.length = ε.i.fc.nlocals) (hk : k + 1 < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (loadStack RDI (k : Int) >>= fun _ => loadStack RSI ((k + 1 : Nat) : Int)) (xjRes ε Φ0 ls st)
      (fun _ => True) (fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1]) := by
  refine XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
    (xtr_loadStack (A := fun _ => True) (by simp) (fun _ _ _ h => h) hls (by omega) (by simp; omega) hN) ?_
  refine XTr.conseq (xtr_loadStack (A := fun g => (g .GPR)[RDI]! = st[k]) (by simp)
    (fun f g hfg h => (hfg RDI (by decide) (by decide)).trans h) hls (by omega) (by simp; omega) hN)
    (fun g h => by simpa using h.2) (fun g h => ⟨h.1, by simpa using h.2⟩)

theorem xo_GE_gen [SafeJIT.Holds rt_get_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 ls (st ++ [a, b]) -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b]) -∗ xjRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_GE hfb, xo_ex_GE_gen hst] at hc ⊢
  have e2 : (((st ++ [a, b]).length : Nat) : Int) - 2 = ((st.length : Nat) : Int) := by simp
  have e1 : (((st ++ [a, b]).length : Nat) : Int) - 1 = ((st.length + 1 : Nat) : Int) := by simp; omega
  rw [e2, e1] at hc ⊢
  exact xo_wp_hstore (Pv := fun _ => True)
    (Qp := fun g => (g .GPR)[RDI]! = (st ++ [a, b])[st.length]'(by simp) ∧
      (g .GPR)[RSI]! = (st ++ [a, b])[st.length + 1]'(by simp))
    (Q := fun f1 => iprop(□ valOk (f1 .GPR)[7]! ∗ □ valOk (f1 .GPR)[6]!))
    (Q2 := fun _ f2 => iprop(□ valOk (f2 .GPR)[0]!))
    (fun hN => xo_tr_load2 hls (by simp) hN)
    (XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _) (by decide)
    (by unfold xjW vcW vcR; omega) (fun f1 _ => xo_ge_hspec)
    (fun f1 ⟨h7, h6⟩ => by
      iintro HR
      ihave ⟨#Va, HR⟩ := xb_res_val (k := st.length) (by simp) $$ HR
      ihave ⟨#Vb, HR⟩ := xb_res_val (k := st.length + 1) (by simp) $$ HR
      iframe HR
      rw [show (7 : Nat) = RDI from rfl, show (6 : Nat) = RSI from rfl, h7, h6]
      isplitl []
      · iexact Va
      · iexact Vb)
    (fun f1 f2 _ => by
      rw [show RAX = 0 from rfl]
      iintro #H
      isplitl
      · imodintro; iexact H
      · ipureintro; trivial)
    (by simp) (fun _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h) hq hr hrip hls hs hc

theorem xo_se_hspec [SafeJIT.Holds rt_set_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 4 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * seWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ (□ valOk (f .GPR)[7]! ∗ □ valOk (f .GPR)[6]! ∗ □ valOk (f .GPR)[2]!) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * seWx ε.nj)) (seWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          (⌜(f' .GPR)[0]! = (f .GPR)[2]!⌝ ∗ □ valOk (f .GPR)[2]!) ∗
          slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * seWx ε.nj)) (seWx ε.nj) ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_set_elem_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 7 (by decide) (by decide), e 6 (by decide) (by decide), e 2 (by decide) (by decide)] at M
  iintro #HC #HΦ ⟨#Ha, #Hb, #Hv⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hb Hv Hs HW HJ Hra
  iintro %f' %hret ⟨%he, Hs, HW, HJ⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr
  · isplitr
    · ipureintro; exact he
    · iexact Hv
  iframe

theorem xo_gl_hspec [SafeJIT.Holds rt_get_length_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 5 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 199 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) 199 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          □ valOk (f' .GPR)[0]! ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) 199 ∗ rtWorld ∗
          joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_get_length_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) hcfg (by rw [hrip]; rfl) rfl hal (by omega)
  rw [e 7 (by decide) (by decide)] at M
  have S := slots_split (a := (g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) (b := (g .GPR)[4]! - 1584) 1 198
    (by bv_omega)
  iintro #HC #HΦ #Ha Hs HW HJ Hra HK
  ihave ⟨H1, Hs⟩ := S.1 $$ Hs
  iapply M $$ HC Ha Hs HW HΦ Hra
  iintro %f' %hret ⟨#Hv, Hs, HW⟩ Hra
  iapply HK $$ %f' %hret [H1 Hs HW HJ] Hra
  isplitr
  · iexact Hv
  isplitl [H1 Hs]
  · iapply S.2; isplitl [H1]
    · iexact H1
    · iexact Hs
  iframe

/-- `loadStack RDI k; loadStack RSI (k + 1); loadStack RDX (k + 2)`. -/
theorem xo_tr_load3 {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q k : Nat} {s : JS}
    (hls : ls.length = ε.i.fc.nlocals) (hk : k + 2 < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (loadStack RDI (k : Int) >>= fun _ => loadStack RSI ((k + 1 : Nat) : Int) >>= fun _ =>
      loadStack RDX ((k + 2 : Nat) : Int)) (xjRes ε Φ0 ls st)
      (fun _ => True) (fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1] ∧
        (g .GPR)[RDX]! = st[k + 2]) := by
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (xtr_loadStack (A := fun _ => True) (by simp) (fun _ _ _ h => h) hls (by omega) (by simp; omega) hN) ?_
  refine XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
    (XTr.conseq (xtr_loadStack (A := fun g => (g .GPR)[RDI]! = st[k]) (by simp)
      (fun f g hfg h => (hfg RDI (by decide) (by decide)).trans h) hls (by omega) (by simp; omega) hN)
      (fun g h => by simpa using h.2) (fun g h => h)) ?_
  refine XTr.conseq (xtr_loadStack (A := fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1])
    (by simp) (fun f g hfg h => ⟨(hfg RDI (by decide) (by decide)).trans h.1,
      (hfg RSI (by decide) (by decide)).trans h.2⟩) hls (by omega) (by simp; omega) hN)
    (fun g h => ⟨h.1, by have h2 := h.2; simp only [Int.toNat_natCast] at h2; exact h2⟩)
    (fun g h => ⟨h.1.1, h.1.2, by have h2 := h.2; simp only [Int.toNat_natCast] at h2; exact h2⟩)

theorem xo_SE_gen [SafeJIT.Holds rt_set_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b v : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 ls
        (st ++ [a, b, v]) -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b, v]) -∗ xjRes ε Φ ls (st ++ [a, b, v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_SE hfb, xo_ex_SE_gen hst] at hc ⊢
  have e3 : (((st ++ [a, b, v]).length : Nat) : Int) - 3 = ((st.length : Nat) : Int) := by simp
  have e2 : (((st ++ [a, b, v]).length : Nat) : Int) - 2 = ((st.length + 1 : Nat) : Int) := by simp; omega
  have e1 : (((st ++ [a, b, v]).length : Nat) : Int) - 1 = ((st.length + 2 : Nat) : Int) := by simp; omega
  rw [e3, e2, e1, Int.toNat_natCast] at hc ⊢
  refine xo_wp_hstore (h := 4) (W := seWx ε.nj) (k := st.length)
    (t := s.stype.getD (st.length + 2) 0) (Pv := fun w => w = (st ++ [a, b, v])[st.length + 2]'(by simp))
    (Qp := fun g => (g .GPR)[RDI]! = (st ++ [a, b, v])[st.length]'(by simp) ∧
      (g .GPR)[RSI]! = (st ++ [a, b, v])[st.length + 1]'(by simp) ∧
      (g .GPR)[RDX]! = (st ++ [a, b, v])[st.length + 2]'(by simp))
    (Q := fun f1 => iprop(□ valOk (f1 .GPR)[7]! ∗ □ valOk (f1 .GPR)[6]! ∗ □ valOk (f1 .GPR)[2]!))
    (Q2 := fun f1 f2 => iprop(⌜(f2 .GPR)[0]! = (f1 .GPR)[2]!⌝ ∗ □ valOk (f1 .GPR)[2]!))
    ?_ (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (XTk.bind (xtk_loadStack _ _) fun _ => XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _)
    (by decide) (by unfold xjW vcW vcR; omega) (fun f1 _ => xo_se_hspec) ?_ ?_ (by simp) ?_ hq hr hrip hls hs hc
  · exact fun hN => xo_tr_load3 hls (by simp) hN
  · intro f1 ⟨h7, h6, h2⟩
    iintro HR
    ihave ⟨#Va, HR⟩ := xb_res_val (k := st.length) (by simp) $$ HR
    ihave ⟨#Vb, HR⟩ := xb_res_val (k := st.length + 1) (by simp) $$ HR
    ihave ⟨#Vv, HR⟩ := xb_res_val (k := st.length + 2) (by simp) $$ HR
    iframe HR
    rw [show (f1 .GPR)[7]! = (f1 .GPR)[RDI]! from rfl, show (f1 .GPR)[6]! = (f1 .GPR)[RSI]! from rfl,
      show (f1 .GPR)[2]! = (f1 .GPR)[RDX]! from rfl, h7, h6, h2]
    isplitl []
    · iexact Va
    isplitl []
    · iexact Vb
    · iexact Vv
  · intro f1 f2 ⟨_, _, h2⟩
    rw [show RAX = 0 from rfl]
    iintro ⟨%he, #H⟩
    rw [he, show (f1 .GPR)[2]! = (f1 .GPR)[RDX]! from rfl, h2]
    isplitl
    · imodintro; iexact H
    · ipureintro; rfl
  · intro w hw
    subst hw
    iintro #Hty
    unfold xtyOk
    icases Hty with ⟨-, #Hs, -⟩
    iapply Hs; ipureintro; simp

theorem xo_GL_gen [SafeJIT.Holds rt_get_length_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 ls (st ++ [a]) -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a]) -∗ xjRes ε Φ ls (st ++ [a]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_GL hfb, xo_ex_GL_gen hst] at hc ⊢
  have e1 : (((st ++ [a]).length : Nat) : Int) - 1 = ((st.length : Nat) : Int) := by simp
  rw [e1] at hc ⊢
  exact xo_wp_hstore (Pv := fun _ => True)
    (Qp := fun g => True ∧ (g .GPR)[RDI]! = (st ++ [a])[st.length]'(by simp))
    (Q := fun f1 => iprop(□ valOk (f1 .GPR)[7]!))
    (Q2 := fun _ f2 => iprop(□ valOk (f2 .GPR)[0]!))
    (fun hN => xtr_loadStack (A := fun _ => True) (by simp) (fun _ _ _ h => h) hls (by omega) (by simp) hN)
    (xap_loadStack _ _) (xtk_loadStack _ _)
    (by decide) (by unfold xjW vcW vcR; omega) (fun f1 _ => xo_gl_hspec)
    (fun f1 ⟨_, h7⟩ => by
      iintro HR
      ihave ⟨#Va, HR⟩ := xb_res_val (k := st.length) (by simp) $$ HR
      iframe HR
      rw [show (7 : Nat) = RDI from rfl, h7]
      iexact Va)
    (fun f1 f2 _ => by
      rw [show RAX = 0 from rfl]
      iintro #H
      isplitl
      · imodintro; iexact H
      · ipureintro; trivial)
    (by simp) (fun _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h) hq hr hrip hls hs hc

end

end SafeJIT.X86.Jit
