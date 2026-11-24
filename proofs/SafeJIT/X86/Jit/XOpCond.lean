import SafeJIT.X86.Jit.XOpCall
import SafeJIT.X86.Jit.XBinTyped
import SafeJIT.X86.Jit.Intf.XOps2
import SafeJIT.X86.Jit.XBinOps
import SafeJIT.X86.Jit.XBinInt
import SafeJIT.X86.Jit.XBinGen

set_option linter.unusedSectionVars false

/-! # x86 JIT: conditional jumps

The `spec_holds` proof of `xwp_CJ` (`Jit/Intf/XOps2.lean`): `JMP_IF_FALSE`/`JMP_IF_TRUE` on a
boolean (guard, compare with `false`), an integer (guard, test), with the condition possibly
pending, or any flushed value (`rt_truthy`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_CJ {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (hop : op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE) (hfb : fbAt i pc ≠ 0) :
    (jexec (genInsn pc op d) i s).2 = (jexec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  rcases hop with rfl | rfl
  all_goals simp +decide [hfb, jexec_bind, jexec_map]

/-- The condition code of the jump. -/
def xoCC (op : Nat) : Nat := if op = Sep.Op.JMP_IF_TRUE then CC_NE else CC_E

/-- The boolean test: load, guard, compare with `false`. -/
def xoBoolPre (k : Int) : JM Unit := do loadStack RAX k; guardBool RAX k; xbCmpF

/-- The integer test: load, guard, test. -/
def xoIntPre (k : Int) : JM Unit := do loadStack RAX k; guardInt RAX k; TEST 0 RAX RAX

theorem xo_ex_CJ_bool {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL) :
    (jexec (genCondJump pc op d t) i s).2 =
      (jexec (xoBoolPre (d - 1) >>= fun _ => jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, stypeAt, jexec_get, jexec_pure]
  rw [if_pos (by simpa using h)]
  simp [jexec_bind, xoBoolPre, xbCmpF, xoCC]

theorem xo_ex_CJ_int {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL)) (hi : strategy i pc = S_INT) :
    (jexec (genCondJump pc op d t) i s).2 =
      (jexec (xoIntPre (d - 1) >>= fun _ => jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, stypeAt, jexec_get, jexec_pure]
  rw [if_neg (by simpa using h), if_pos hi]
  simp [jexec_bind, xoIntPre, xoCC]

theorem xo_ex_CJ_gen {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL)) (hi : strategy i pc ≠ S_INT) :
    (jexec (genCondJump pc op d t) i s).2 = (jexec (loadStack RDI (d - 1) >>= fun _ =>
      callHelper H_TRUTHY >>= fun _ => (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) >>= fun _ =>
      jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, stypeAt, jexec_get, jexec_pure]
  rw [if_neg (by simpa using h), if_neg hi]
  simp [jexec_bind, xoCC]

section
variable [G : EngineGS]

theorem xap_xoBoolPre (k : Int) : XAp (xoBoolPre k) :=
  XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardBool _ _) fun _ => xap_cmpFalse

theorem xap_xoIntPre (k : Int) : XAp (xoIntPre k) :=
  XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_TEST _ _ _


theorem xo_tr_zxtest {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [RAX] A) :
    XTr ε I q s (do MOVZX8 RAX RAX; TEST 0 RAX RAX : JM Unit) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

/-- `cmp rax, false`, keeping a register-free fact. -/
theorem xo_tr_cmpFalseC {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {c : Prop} :
    XTr ε I q s xbCmpF R (fun _ => c) (fun _ => c) :=
  XTr.bind (xap_LI _ _) (fun _ => xap_ALU _ _ _ _)
    (xtr_LI (A := fun _ => c) (by simp) (Or.inl (by decide)) (fun _ _ _ h => h) (xb_toInt_bnd _))
    ((xtr_cmpT0 (A := fun _ => c) (fun _ _ _ h => h)).conseq (fun _ h => h.1) fun _ h => h)

end

section
variable [G : EngineGS] [HG : HeapGS]

theorem xtr_xoBoolPre {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {v : BitVec 64} {q : Nat}
    {s : JS} (hnv : s.virt = false → (st ++ [v]).length ≤ s.pb) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls (st ++ [v])) q s (xoBoolPre (st.length : Int)) (xjRes ε Φ0 ls ((st ++ [v]).take s.pb))
      (fun _ => s.stype.getD st.length 0 = AT_BOOL → xbBool v) (fun _ => xbBool v) := by
  have hk : ((st.length : Int)).toNat < (st ++ [v]).length := by simp
  have hgv : (st ++ [v])[((st.length : Int)).toNat] = v := by simp
  unfold xoBoolPre
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardBool _ _) fun _ => xap_cmpFalse)
    (xtr_loadStack (Φ0 := Φ0) (ls := ls) (st := st ++ [v]) (rd := RAX) (k := (st.length : Int)) (by simp)
      (Or.inl (by decide)) (fun _ _ _ h => h) (fun _ h => h) hnv hls (by omega) hk hN) ?_
  refine XTr.bind (xap_guardBool _ _) (fun _ => xap_cmpFalse) (XTr.conseq (xtr_guardBool (k := (st.length : Int))
    (A := fun g => (g .GPR)[RAX]! = v) ?_) ?_ (fun g h => h)) ?_
  · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
  · have e1 := xtk_loadStack RAX (st.length : Int) ε.i s
    simp only [xbTys, Prod.mk.injEq] at e1
    rintro g ⟨hP, hv⟩
    rw [hgv] at hv
    refine ⟨hv, fun h => hv ▸ hP ?_⟩
    rw [e1.1] at h; simpa using h
  refine XTr.conseq xo_tr_cmpFalseC ?_ (fun g h => h)
  rintro g ⟨hv, hb⟩; exact hv ▸ hb

theorem xtr_xoIntPre {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {v : BitVec 64} {q : Nat}
    {s : JS} (hnv : s.virt = false → (st ++ [v]).length ≤ s.pb) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (xbI s ls (st ++ [v])) q s (xoIntPre (st.length : Int)) (xjRes ε Φ0 ls ((st ++ [v]).take s.pb))
      (fun _ => True) (fun _ => True) := by
  have hk : ((st.length : Int)).toNat < (st ++ [v]).length := by simp
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  unfold xoIntPre
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_TEST _ _ _)
    ((xtr_loadStack (Φ0 := Φ0) (ls := ls) (st := st ++ [v]) (rd := RAX) (k := (st.length : Int)) (by simp)
      (Or.inl (by decide)) T (fun _ h => h) hnv hls (by omega) hk hN).conseq (fun _ h => h) (fun _ _ => trivial)) ?_
  refine XTr.bind (xap_guardInt _ _) (fun _ => xap_TEST _ _ _)
    ((xtr_guardInt (Or.inl rfl) T).conseq (fun _ h => h) (fun _ _ => trivial)) ?_
  exact xtr_inog (Or.inl rfl) T

theorem xo_truthy_hspec [SafeJIT.Holds rt_truthy_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ra : Addr} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 2 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 0 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 0)) 0 -∗
        rtWorld -∗ joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        retK ε.msk Φ (g .GPR)[4]! ra (.own 1) rwPerm (g .GPR) (fun _ => iprop(
          True ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 0)) 0 ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg _ _ _
  have e7 : (g .GPR)[7]! = (f .GPR)[7]! := by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_truthy_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) hcfg (by rw [hrip]; rfl) rfl
  rw [e7] at M
  iintro #HC #HΦ #Ha Hs HW HJ Hra HK
  iapply M $$ HC Ha HW Hra
  iintro %f' %hret ⟨-, HW⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr; · itrivial
  iframe

variable [SafeJIT.Holds rt_truthy_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- `JMP_IF_FALSE`/`JMP_IF_TRUE` through `rt_truthy` (nothing pending). -/
theorem xo_wp_CJgen {op : Nat} {v : BitVec 64} (hb : ¬ (strategy ε.i pc = S_BOOL ∨
      s.stype.getD ((((st ++ [v]).length : Nat) : Int) - 1).toNat 0 = AT_BOOL))
    (hi : strategy ε.i pc ≠ S_INT) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hlab : xjLab ε.i (ε.i.fc.u16 (pc + 1)) < 2 ^ 31) (hq : q < 2 ^ 31) (hs : XStW s)
    (hpb : (st ++ [v]).length ≤ s.pb)
    (hc : XCF ε.i q s (jexec (genCondJump pc op ((st ++ [v]).length : Int) (ε.i.fc.u16 (pc + 1))) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKD ε Φ q (jexec (genCondJump pc op ((st ++ [v]).length : Int) (ε.i.fc.u16 (pc + 1))) ε.i s).2 ls (st ++ [v]) -∗
      xjKF ε Φ (jexec (genCondJump pc op ((st ++ [v]).length : Int) (ε.i.fc.u16 (pc + 1))) ε.i s).2 st.length -∗
      ▷ xjKJ ε Φ (ε.i.fc.u16 (pc + 1)) s.head -∗ xtyOk s ls (st ++ [v]) -∗ xjRes ε Φ ls (st ++ [v]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  have hk1 : (((st ++ [v]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  have hk : st.length < (st ++ [v]).length := by simp
  have hgv : (st ++ [v])[st.length] = v := by simp
  have hcc : xoCC op < 16 := by unfold xoCC; split <;> decide
  rw [xo_ex_CJ_gen hb hi] at hc ⊢
  rw [hk1] at hc ⊢
  generalize ht : ε.i.fc.u16 (pc + 1) = t at hc hd hlab ⊢
  have xa3 : XAp ((MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) >>= fun _ => jumpToPcIf (some (xoCC op)) t) :=
    XAp.bind (XAp.bind (xap_MOVZX8 _ _) fun _ => xap_TEST _ _ _) fun _ => xap_jumpToPcIf _ _
  obtain ⟨c1, c23⟩ := XCF.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_callHelper _) fun _ => xa3) hc
  obtain ⟨c2, c34⟩ := XCF.bind (xap_callHelper _) (fun _ => xa3) c23
  obtain ⟨c3, c4⟩ := XCF.bind (XAp.bind (xap_MOVZX8 _ _) fun _ => xap_TEST _ _ _) (fun _ => xap_jumpToPcIf _ _) c34
  rw [jexec_bind, jexec_bind, jexec_bind]
  generalize hs1 : (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = s1 at c1 c2 c3 c4 ⊢
  have x1 : XExt s s1 := hs1 ▸ xap_loadStack RDI _ ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ xtk_loadStack RDI _ ε.i s
  have k2 : xbTys (jexec (callHelper H_TRUTHY) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper H_TRUTHY ε.i s1
  generalize hs2 : (jexec (callHelper H_TRUTHY) ε.i s1).2 = s2 at c2 c3 c4 k2 x2 ⊢
  have x3 := (XAp.bind (xap_MOVZX8 RAX RAX) fun _ => xap_TEST 0 RAX RAX) ε.i s2
  have k3 : xbTys (jexec (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) ε.i s2).2 = xbTys s2 :=
    (by xtk : XTk (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX)) ε.i s2
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  iintro #Hx HKD HKF HKJ Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  have e2 : s2 = { s1 with buf := s1.buf ++ xjHelperB ε.i 2 } := by
    rw [← hs2]; exact congrArg Prod.snd (jexec_callHelper 2 ε.i hin.2.2.2.1 s1)
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjHelperB ε.i 2) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (List.ne_nil_of_length_pos (by simp [xjHelperB]))
  have hl2 : s2.buf.length = s1.buf.length + (xjHelperB ε.i 2).length := by rw [e2]; simp
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have T := xtr_loadStackN (Φ0 := Φ) (q := q) (s := s) (rd := RDI) (k := (st.length : Int)) (ls := ls)
    (st := st ++ [v]) (A := fun _ => True) (by simp) (fun _ _ _ h => h) hpb hls (by omega) (by simp) hN
    ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq (XRk.of_regs hr) hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kdL rfl (x2.trans (x3.trans (xap_jumpToPcIf _ t ε.i _)))) $$ HKD
  iintro %f1 %⟨hr1, hrip1, -, h7⟩ HR
  have h7' : (f1 .GPR)[RDI]! = v := by rw [h7]; simp
  ihave ⟨#Vv, HR⟩ := xb_res_val (k := st.length) hk $$ HR
  have hW0 : 0 + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  iapply (xo_wp_callR (ε := ε) (Φ := Φ) (ls := ls) (st := st ++ [v]) (h := 2) (W := 0)
    (Q := iprop(□ valOk (f1 .GPR)[7]!)) (Q2 := fun _ => iprop(True)) (by decide) hW0 xo_truthy_hspec
    hr1.regs hls hrip1 hj2) $$ Hx [] HR
  · have e : (f1 .GPR)[7]! = (st ++ [v])[st.length] := by rw [show (7 : Nat) = RDI from rfl, h7', hgv]
    rw [e]; iexact Vv
  iintro !> %f2 %⟨hr2, -, hrip2⟩ - HR
  have T3 := xo_tr_zxtest (I := fun g => XLocOk g ls) (R := xjRes ε Φ ls (st ++ [v])) (q := q) (s := s2)
    (A := fun _ => True) (fun _ _ _ h => h) ε.msk Φ f2 c3 hs2B hfit hlen hq (XRk.of_regs hr2)
    (by rw [hrip2, hl2]) trivial
  have hs3B : XStB (jexec (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) ε.i s2).2 := x3.stB hs2B
  iapply T3 $$ Hc HR
  isplit
  · iapply (xb_kdL rfl (xap_jumpToPcIf _ t ε.i _)) $$ HKD
  iintro %g3 %⟨hr3, hrip3, -⟩ HR
  iapply (xwp_jumpToPcIfL (R := xjRes ε Φ ls (st ++ [v])) hcc c4 hs3B hfit hlen hlab hr3 hrip3) $$ Hc HR
  isplit
  · inext
    iintro %g %⟨hrg, hripg, hpm⟩ HR
    ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
    rw [show (st ++ [v]).take st.length = st by simp]
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st ++ [v]) (k3.trans (k2.trans k1))) $$ Hty
    ihave L := xtyOk_ltV $$ Hty
    unfold xjKJ
    iapply HKJ $$ %_ %g %ls %_ %⟨x3.head.trans (x2.head.trans x1.head), hrg.regs, hripg, hls, hd, hpm⟩ L HR
    inext; iexact HVC
  · iintro %g %⟨hrg, hripg⟩ HR
    ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
    rw [show (st ++ [v]).take st.length = st by simp]
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st ++ [v])
      ((xtk_jumpToPcIf (some (xoCC op)) t ε.i _).trans (k3.trans (k2.trans k1)))) $$ Hty
    ihave Hty := xb_ty_pop st.length $$ Hty
    rw [show (st ++ [v]).take st.length = st by simp]
    unfold xjKF
    iapply HKF $$ %g %ls %_ %⟨hrg.regs, hripg, hls, rfl⟩ Hty HR
    inext; iexact HVC

spec_holds xwp_CJ := by
  have hk1 : (((st ++ [v]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  have hgv : (st ++ [v])[st.length]? = some v := by simp
  have hcc : xoCC op < 16 := by unfold xoCC; split <;> decide
  rw [xo_ex_CJ hop hfb] at hc ⊢
  have hlen1 : (st ++ [v]).length = st.length + 1 := by simp
  by_cases hb : strategy ε.i pc = S_BOOL ∨ s.stype.getD ((((st ++ [v]).length : Nat) : Int) - 1).toNat 0 = AT_BOOL
  · rw [xo_ex_CJ_bool hb] at hc ⊢
    rw [hk1] at hc ⊢
    iintro #Hx HKD HKF HKJ Hty HR HVC
    iapply (xwp_tyJump (Φ := Φ) (kb := st.length) (n := st.length)
      (P := fun _ => s.stype.getD st.length 0 = AT_BOOL → xbBool v) (Q := fun _ => xbBool v)
      (fun hN => xtr_xoBoolPre (by rw [hlen1]; exact hvf) hls hN) (xap_xoBoolPre _)
      (fun g hQ ha => by
        unfold xoBoolPre
        exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ =>
          XTyM.bind (xtym_guardBoolT (by simp) (by simpa using hQ)) fun _ => XTyM.of_tk xtk_cmpFalse) ε.i s ha)
      (fun hB h => hB v hgv h) hcc (by simp) hpb hd hlab hq hr hrip hls hs hc) $$ Hx HKF HKJ HKD Hty HR HVC
  by_cases hi : strategy ε.i pc = S_INT
  · rw [xo_ex_CJ_int hb hi] at hc ⊢
    rw [hk1] at hc ⊢
    iintro #Hx HKD HKF HKJ Hty HR HVC
    iapply (xwp_tyJump (Φ := Φ) (kb := st.length) (n := st.length) (P := fun _ => True) (Q := fun _ => True)
      (fun hN => xtr_xoIntPre (by rw [hlen1]; exact hvf) hls hN) (xap_xoIntPre _)
      (fun g _ ha => by
        unfold xoIntPre
        exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ => XTyM.bind
          (xtym_guardInt RAX (by simp)) (fun _ => XTyM.of_tk (by xtk))) ε.i s ha)
      (fun _ => trivial) hcc (by simp) hpb hd hlab hq hr hrip hls hs hc) $$ Hx HKF HKJ HKD Hty HR HVC
  · have hv : s.virt = false := by
      cases h : s.virt
      · rfl
      · exfalso
        rcases hvs h with h1 | h1 | h1
        · exact hb (Or.inl h1)
        · exact hi h1
        · exact hb (Or.inr (by rw [hk1]; simpa using h1))
    have hpb1 : (st ++ [v]).length ≤ s.pb := by rw [hlen1]; exact hvf hv
    iintro #Hx HKD HKF HKJ Hty HR HVC
    ihave HKD := xb_kdp_kd hpb1 $$ HKD
    ihave HR := xb_resP_res hpb1 $$ HR
    iapply (xo_wp_CJgen hb hi hr hrip hls hd hlab hq hs hpb1 hc) $$ Hx HKD HKF HKJ Hty HR HVC

end

end SafeJIT.X86.Jit
