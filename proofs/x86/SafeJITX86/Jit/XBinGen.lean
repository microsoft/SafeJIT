import SafeJITX86.Jit.XBinRun
import SafeJITX86.Sep.Intf.Binop
import SafeJITX86.Sep.Intf.UnOp

/-! # x86 JIT: the generic binary and unary operators

Without int/double feedback, `genBinop`/`genUnop` call the runtime helpers `rt_binop`/`rt_unop`
(through the helper table) and store the result. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The argument set-up of a generic binop's helper call. -/
def xbGenPre (op : Nat) (d : Int) : JM Unit := do
  LI RDI op
  loadStack RSI (d - 2)
  loadStack RDX (d - 1)

/-- The argument set-up of a generic unop's helper call. -/
def xbUnPre (op : Nat) (d : Int) : JM Unit := do
  LI RDI op
  loadStack RSI (d - 1)

theorem jexec_genUnop_gen {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (hst : strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_BOOL ∧ strategy i pc ≠ S_DOUBLE) :
    (jexec (genUnop pc op d) i s).2 =
      (jexec (do xbUnPre op d; callHelper H_UNOP
                 storeStack RAX (d - 1) (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)) i s).2 := by
  simp only [genUnop, genUnopGeneric, jexec_bind, jexec_read, hst.1, hst.2.1, hst.2.2, if_false, xbUnPre]

theorem jexec_genBinop_gen {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (hst : strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE) :
    (jexec (genBinop pc op d none) i s).2 =
      (jexec (do xbGenPre op d; callHelper H_BINOP
                 storeStack RAX (d - 2) (if isCompare op then AT_BOOL else AT_UNKNOWN)) i s).2 := by
  simp only [genBinop, genBinopGeneric, jexec_bind, jexec_read, hst.1, hst.2, if_false, xbGenPre]

theorem jexec_genBinop_genF {pc op : Nat} {d : Int} {i : JIn} {s : JS} {b t : Nat}
    (hst : strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE) :
    (jexec (genBinop pc op d (some (b, t))) i s).2 =
      (jexec (do
        xbGenPre op d
        callHelper H_BINOP
        ALU ALU_CMP 1 RAX R_FALSE
        jumpToPcIf (some (if b = Sep.Op.JMP_IF_TRUE then CC_NE else CC_E)) t) i s).2 := by
  simp only [genBinop, genBinopGeneric, jexec_bind, jexec_read, hst.1, hst.2, if_false, xbGenPre, Option.map_some,
    Option.some.injEq]

theorem xb_jexec_callHelper (h : Nat) (hh : h < 2) (i : JIn) (s : JS) :
    jexec (callHelper h) i s = ((), { s with buf := s.buf ++ xjCallB h }) := by
  rw [callHelper, CALL_M, jexec_emit]
  congr
  rcases h with _ | _ | h
  all_goals first | omega | (simp [emitB, memB, rexOf, modOf, xjCallB, R_HELPERS, RSP]; try decide)

theorem xap_jumpToPcIf (c t : Nat) : XAp (jumpToPcIf (some c) t) := fun i s => by
  by_cases hj : xjHead i s t
  · rw [xb_jexec_jumpToPcIf_head _ _ _ _ hj]
    exact ⟨⟨_, rfl⟩, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩, id, rfl⟩
  · rw [xb_jexec_jumpToPcIf _ _ _ _ hj]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl, by simp⟩, ⟨[], by simp, by simp⟩, id, rfl⟩

theorem xap_callHelper (h : Nat) : XAp (callHelper h) := xap_emit _ _ _ _ _ _ _
theorem xtk_callHelper (h : Nat) : XTk (callHelper h) := xtk_emit _ _ _ _ _ _ _

theorem xtk_xbUnPre (op : Nat) (d : Int) : XTk (xbUnPre op d) :=
  XTk.bind (xtk_LI _ _) fun _ => xtk_loadStack _ _

theorem xtk_xbGenPre (op : Nat) (d : Int) : XTk (xbGenPre op d) :=
  XTk.bind (xtk_LI _ _) fun _ => XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _

section
variable [G : EngineGS]

theorem xap_xbGenPre (op : Nat) (d : Int) : XAp (xbGenPre op d) :=
  XAp.bind (xap_LI _ _) fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _

theorem xap_xbUnPre (op : Nat) (d : Int) : XAp (xbUnPre op d) :=
  XAp.bind (xap_LI _ _) fun _ => xap_loadStack _ _

theorem xtr_LI_rdi {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : 0 ≤ v ∧ v ≤ 0xffffffff) (hA : XFr [RDI] A) :
    XTr ε q s (LI RDI v) R A (fun g => A g ∧ (g .GPR)[RDI]! = BitVec.ofNat 64 v.toNat) := by
  refine XTr.plain (bs := [0xbf, (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8])
    (by simp [LI, hv, RDI, jexec_bind, le32]) (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
  have hcfg := hr.1
  iintro #Hc HR HK
  xjstep Hc hj
  obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem xtr_cmpFalse {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [] A) :
    XTr ε q s (ALU ALU_CMP 1 RAX R_FALSE) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (fun _ _ _ => rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

section
variable [HG : HeapGS]

theorem xtr_xbGenPre {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {op : Nat} {d : Int} (hop : op < 2 ^ 32) (hls : ls.length = ε.i.fc.nlocals) (hd2 : 2 ≤ d)
    (hd : st.length = d.toNat) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (xbGenPre op d) (xjRes ε Φ0 ls st) (fun _ => True) (fun g =>
      (g .GPR)[RDI]! = BitVec.ofNat 64 op ∧ (g .GPR)[RSI]! = st[(d - 2).toNat]'(by omega) ∧
      (g .GPR)[RDX]! = st[(d - 1).toNat]'(by omega)) := by
  unfold xbGenPre
  refine XTr.bind (xap_LI _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (xtr_LI_rdi (A := fun _ => True) (by omega) fun _ _ _ _ => trivial) ?_
  refine XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
    (xtr_loadStack (Φ0 := Φ0) (ls := ls) (st := st) (rd := RSI) (k := d - 2) (by simp) (XFr.and_reg (r := RDI) (p := fun v => v = BitVec.ofNat 64 (op : Int).toNat) (fun _ _ _ _ => trivial) (by decide) (by decide))
      hls (by omega) (by omega) hN) ?_
  refine XTr.conseq (xtr_loadStack (Φ0 := Φ0) (ls := ls) (st := st) (rd := RDX) (k := d - 1) (by simp)
    (XFr.and_reg (r := RSI) (p := fun v => v = st[(d - 2).toNat]'(by omega)) (XFr.and_reg (r := RDI) (p := fun v => v = BitVec.ofNat 64 (op : Int).toNat) (fun _ _ _ _ => trivial) (by decide) (by decide))
      (by decide) (by decide))
      hls (by omega) (by omega) hN) (fun _ h => h) ?_
  rintro g ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
  exact ⟨by simpa using h1, h2, h3⟩

theorem xtr_xbUnPre {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {op : Nat} {d : Int} (hop : op < 2 ^ 32) (hls : ls.length = ε.i.fc.nlocals) (hd1 : 1 ≤ d)
    (hd : st.length = d.toNat) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (xbUnPre op d) (xjRes ε Φ0 ls st) (fun _ => True) (fun g =>
      (g .GPR)[RDI]! = BitVec.ofNat 64 op ∧ (g .GPR)[RSI]! = st[(d - 1).toNat]'(by omega)) := by
  unfold xbUnPre
  refine XTr.bind (xap_LI _ _) (fun _ => xap_loadStack _ _)
    (xtr_LI_rdi (A := fun _ => True) (by omega) fun _ _ _ _ => trivial) ?_
  refine XTr.conseq (xtr_loadStack (Φ0 := Φ0) (ls := ls) (st := st) (rd := RSI) (k := d - 1) (by simp)
    (XFr.and_reg (r := RDI) (p := fun v => v = BitVec.ofNat 64 (op : Int).toNat) (fun _ _ _ _ => trivial)
      (by decide) (by decide)) hls (by omega) (by omega) hN) (fun _ h => h) ?_
  rintro g ⟨⟨-, h1⟩, h2⟩
  exact ⟨by simpa using h1, h2⟩

theorem xb_ctx {ε : XJEnv} {Φ : Byte → IP} :
    xjCtx ε Φ ⊢ ⌜x86JitIn ε.fi ε.i ∧ x86JitFits ε.B (compile ε.i).buf.length ∧
      ε.a.toNat + 8 * ε.N = ε.Ee.toNat ∧ ε.nj ≤ 1000⌝ ∗ codeAt ε.B (compile ε.i).buf := by
  unfold xjCtx
  iintro ⟨%h, #Hc, -⟩
  isplitr
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · iexact Hc

theorem xb_res_val {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xjRes ε Φ ls st ⊢ □ valOk st[k] ∗ xjRes ε Φ ls st := by
  iintro HR
  ihave ⟨%hN, Hv, Hcl⟩ := xb_res_vstk $$ HR
  have e : (ls ++ st)[ls.length + k]'(by simp; omega) = st[k] := by simp
  ihave ⟨Hp, #Hval, Hvc⟩ := vstk_read (ls ++ st) (ls.length + k) (by simp; omega) $$ Hv
  rw [e]
  isplitr
  · iexact Hval
  · iapply Hcl; iapply Hvc; iexact Hp

theorem xb_binop_hspec [SafeJIT.Holds rt_binop_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {n op : Nat} (ho : (f .GPR)[7]! = BitVec.ofNat 64 op) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 0 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * boWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ (□ valOk (f .GPR)[6]! ∗ □ valOk (f .GPR)[2]!) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * boWx ε.nj)) (boWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        xjRtK ε Φ g (jpc ε.B (n + 4)) (boWx ε.nj) (boP (BitVec.ofNat 64 op)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_binop_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 6 (by decide) (by decide), e 2 (by decide) (by decide), e 7 (by decide) (by decide), ho] at M
  iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hb Hs HW HJ Hra HK

theorem xb_isBool {r : BitVec 64} (h : isBoolV r) : xbBool r := h

/-- **A generic binary operator** (no int/double feedback): `rt_binop` on the two top entries. -/
theorem xwp_binGen [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
    {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat} {d : Int} {s : JS}
    (hst : strategy ε.i pc ≠ S_INT ∧ strategy ε.i pc ≠ S_DOUBLE) (hop : isBinop op) (hd2 : 2 ≤ d)
    (hd : st.length = d.toNat) (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hc : XCF ε.i q s (jexec (genBinop pc op d none) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genBinop pc op d none) ε.i s).2 (d.toNat - 1) -∗
      xjKD ε Φ q (jexec (genBinop pc op d none) ε.i s).2 ls st -∗ xtyOk s ls st -∗ xjRes ε Φ ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  have hop' : 8 ≤ op ∧ op ≤ 26 := by
    unfold isBinop at hop; simpa [Sep.Op.ADD, Sep.Op.SNE] using hop
  rw [jexec_genBinop_gen hst] at hc ⊢
  generalize ht : (if isCompare op then AT_BOOL else AT_UNKNOWN) = t at hc ⊢
  obtain ⟨c1, c23⟩ := XCF.bind (xap_xbGenPre op d)
    (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  generalize hs1 : (jexec (xbGenPre op d) ε.i s).2 = s1 at c1 c2 c3 ⊢
  have x1 : XExt s s1 := hs1 ▸ xap_xbGenPre op d ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ xtk_xbGenPre op d ε.i s
  have e2 : (jexec (callHelper H_BINOP) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB 0 } := by
    exact congrArg Prod.snd (xb_jexec_callHelper 0 (by decide) ε.i s1)
  have k2 : xbTys (jexec (callHelper H_BINOP) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper H_BINOP ε.i s1
  have x3 := xap_storeStack RAX (d - 2) t ε.i (jexec (callHelper H_BINOP) ε.i s1).2
  generalize hs2 : (jexec (callHelper H_BINOP) ε.i s1).2 = s2 at c2 c3 e2 k2 x2 x3 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB 0) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
  have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
  iintro #Hx HKF HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hW : boWx ε.nj + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  have T := xtr_xbGenPre (Φ0 := Φ) (q := q) (s := s) (op := op) (d := d) (by omega) hls hd2 hd hN
    ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl (x2.trans x3)) $$ HKD
  iintro %f1 %⟨hr1, hrip1, h7, h6, h2⟩ HR
  ihave ⟨#Va, HR⟩ := xb_res_val (k := (d - 2).toNat) (by omega) $$ HR
  ihave ⟨#Vb, HR⟩ := xb_res_val (k := (d - 1).toNat) (by omega) $$ HR
  iapply (xwp_rtCall (ε := ε) (Φ := Φ) (f := f1) (ls := ls) (st := st) (n := s1.buf.length)
    (W := boWx ε.nj) (Q := iprop(□ valOk (f1 .GPR)[6]! ∗ □ valOk (f1 .GPR)[2]!))
    (P := boP (BitVec.ofNat 64 op)) (by decide) hW (xb_binop_hspec h7) hr1 hrip1 hj2) $$ Hx [] HR
  · rw [show (6 : Nat) = RSI from rfl, show (2 : Nat) = RDX from rfl, h6, h2]
    isplitl []
    · iexact Va
    · iexact Vb
  iintro !> %f2 %⟨hr2, hrip2, hP⟩ #Hv HR
  iapply (xwp_storeStack (r := RAX) (k := d - 2) (t := t) (by decide) (by omega) (by omega) hls hN c3 hs2B
    hfit hr2 (by rw [hrip2, hl2])) $$ Hc [] HR
  · imodintro; simp only [RAX]; iexact Hv
  iintro %g %⟨hrg, hripg⟩ HR
  have hst' : (jexec (storeStack RAX (d - 2) t) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack RAX (d - 2) t) ε.i s2).2.buf,
      stype := s2.stype.set (d - 2).toNat t, ssrc := s2.ssrc.set (d - 2).toNat (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans k1)) $$ Hty
  have hbool : t = AT_BOOL → xbBool (f2 .GPR)[RAX]! := by
    intro h; subst ht
    by_cases hcmp : isCompare op = true
    · apply xb_isBool; apply hP
      unfold isCompare at hcmp
      simp [Op.LT, Sep.Op.SNE] at hcmp
      simp only [BitVec.toNat_ofNat]; omega
    · rw [if_neg hcmp] at h; exact absurd h (by decide)
  ihave Hty := xb_ty_store (s' := (jexec (storeStack RAX (d - 2) t) ε.i s2).2) (k := (d - 2).toNat)
    (t := t) (v := (f2 .GPR)[RAX]!) (by omega) (by subst ht; split <;> decide) hbool
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ Hty
  unfold xjKF
  iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp; omega⟩ Hty HR
  inext; iexact HVC

/-- **A generic comparison fused with a conditional jump**: `rt_binop`, then a jump on whether
the result is `false`. -/
theorem xwp_binGenF [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
    {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op b t : Nat} {d : Int}
    {s : JS} (hst : strategy ε.i pc ≠ S_INT ∧ strategy ε.i pc ≠ S_DOUBLE) (hop : isBinop op) (hd2 : 2 ≤ d)
    (hd : st.length = d.toNat) (hq : q < 2 ^ 31) (hdep : ε.i.fc.depthAt t = d.toNat - 2)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genBinop pc op d (some (b, t))) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genBinop pc op d (some (b, t))) ε.i s).2 (d.toNat - 2) -∗
      ▷ xjKJ ε Φ t s.head -∗ xjKD ε Φ q (jexec (genBinop pc op d (some (b, t))) ε.i s).2 ls st -∗
      xtyOk s ls st -∗ xjRes ε Φ ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  have hop' : 8 ≤ op ∧ op ≤ 26 := by
    unfold isBinop at hop; simpa [Sep.Op.ADD, Sep.Op.SNE] using hop
  rw [jexec_genBinop_genF hst] at hc ⊢
  generalize hcc : (if b = Sep.Op.JMP_IF_TRUE then CC_NE else CC_E) = cc at hc ⊢
  have hcc16 : cc < 16 := by subst hcc; split <;> decide
  obtain ⟨c1, c234⟩ := XCF.bind (xap_xbGenPre op d)
    (fun _ => XAp.bind (xap_callHelper _) fun _ => XAp.bind (xap_ALU _ _ _ _) fun _ => xap_jumpToPcIf _ _) hc
  obtain ⟨c2, c34⟩ := XCF.bind (xap_callHelper _)
    (fun _ => XAp.bind (xap_ALU _ _ _ _) fun _ => xap_jumpToPcIf _ _) c234
  obtain ⟨c3, c4⟩ := XCF.bind (xap_ALU _ _ _ _) (fun _ => xap_jumpToPcIf _ _) c34
  rw [jexec_bind, jexec_bind, jexec_bind]
  generalize hs1 : (jexec (xbGenPre op d) ε.i s).2 = s1 at c1 c2 c3 c4 ⊢
  have x1 : XExt s s1 := hs1 ▸ xap_xbGenPre op d ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ xtk_xbGenPre op d ε.i s
  have e2 : (jexec (callHelper H_BINOP) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB 0 } := by
    exact congrArg Prod.snd (xb_jexec_callHelper 0 (by decide) ε.i s1)
  have k2 : xbTys (jexec (callHelper H_BINOP) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper H_BINOP ε.i s1
  generalize hs2 : (jexec (callHelper H_BINOP) ε.i s1).2 = s2 at c2 c3 c4 e2 k2 x2 ⊢
  have x3 := xap_ALU ALU_CMP 1 RAX R_FALSE ε.i s2
  have k3 : xbTys (jexec (ALU ALU_CMP 1 RAX R_FALSE) ε.i s2).2 = xbTys s2 := xtk_emit _ _ _ _ _ _ _ ε.i s2
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB 0) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
  have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
  iintro #Hx HKF HKJ HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hW : boWx ε.nj + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  have T := xtr_xbGenPre (Φ0 := Φ) (q := q) (s := s) (op := op) (d := d) (by omega) hls hd2 hd hN
    ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl (x2.trans (x3.trans (xap_jumpToPcIf cc t ε.i _)))) $$ HKD
  iintro %f1 %⟨hr1, hrip1, h7, h6, h2⟩ HR
  ihave ⟨#Va, HR⟩ := xb_res_val (k := (d - 2).toNat) (by omega) $$ HR
  ihave ⟨#Vb, HR⟩ := xb_res_val (k := (d - 1).toNat) (by omega) $$ HR
  iapply (xwp_rtCall (ε := ε) (Φ := Φ) (f := f1) (ls := ls) (st := st) (n := s1.buf.length)
    (W := boWx ε.nj) (Q := iprop(□ valOk (f1 .GPR)[6]! ∗ □ valOk (f1 .GPR)[2]!))
    (P := boP (BitVec.ofNat 64 op)) (by decide) hW (xb_binop_hspec h7) hr1 hrip1 hj2) $$ Hx [] HR
  · rw [show (6 : Nat) = RSI from rfl, show (2 : Nat) = RDX from rfl, h6, h2]
    isplitl []
    · iexact Va
    · iexact Vb
  iintro !> %f2 %⟨hr2, hrip2, -⟩ #Hv HR
  have T3 := xtr_cmpFalse (A := fun _ => True) (fun _ _ _ _ => trivial) (R := xjRes ε Φ ls st) ε.msk Φ f2
    c3 hs2B hfit hlen hq hr2 (by rw [hrip2, hl2]) trivial
  have hs3B : XStB (jexec (ALU ALU_CMP 1 RAX R_FALSE) ε.i s2).2 := x3.stB hs2B
  iapply T3 $$ Hc HR
  isplit
  · iapply (xb_kd rfl (xap_jumpToPcIf cc t ε.i _)) $$ HKD
  iintro %g3 %⟨hr3, hrip3, -⟩ HR
  iapply (xwp_jumpToPcIf (R := xjRes ε Φ ls st) hcc16 c4 hs3B hfit hlen hlab hr3 hrip3) $$ Hc HR
  isplit
  · iintro %g %⟨hrg, hripg, hpm⟩ HR
    ihave HR := xb_res_pop (k := (d - 2).toNat) (by omega) $$ HR
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k3.trans (k2.trans k1))) $$ Hty
    ihave L := xtyOk_ltV $$ Hty
    unfold xjKJ
    iapply HKJ $$ %_ %g %ls %_ %⟨x3.head.trans (x2.head.trans x1.head), hrg, hripg, hls, by simp; omega, hpm⟩ L HR
    inext; iexact HVC
  · iintro %g %⟨hrg, hripg⟩ HR
    ihave HR := xb_res_pop (k := (d - 2).toNat) (by omega) $$ HR
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st)
      ((xtk_jumpToPcIf (some cc) t ε.i _).trans (k3.trans (k2.trans k1)))) $$ Hty
    ihave Hty := xb_ty_pop (d - 2).toNat $$ Hty
    unfold xjKF
    iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp; omega⟩ Hty HR
    inext; iexact HVC

theorem xb_unop_hspec [SafeJIT.Holds rt_unop_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {n op : Nat} (ho : (f .GPR)[7]! = BitVec.ofNat 64 op) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 1 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * uoWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * uoWx ε.nj)) (uoWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        xjRtK ε Φ g (jpc ε.B (n + 4)) (uoWx ε.nj) (uoP (BitVec.ofNat 64 op)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_unop_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 6 (by decide) (by decide), e 7 (by decide) (by decide), ho] at M
  iintro #HC #HΦ #Ha Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hs HW HJ Hra HK

/-- **A generic unary operator** (no int/bool/double feedback): `rt_unop` on the top entry. -/
theorem xwp_unGen [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_unop_spec.Stmt]
    {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat} {d : Int} {s : JS}
    (hst : strategy ε.i pc ≠ S_INT ∧ strategy ε.i pc ≠ S_BOOL ∧ strategy ε.i pc ≠ S_DOUBLE)
    (hop : op < 2 ^ 32) (hd1 : 1 ≤ d)
    (hd : st.length = d.toNat) (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hc : XCF ε.i q s (jexec (genUnop pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genUnop pc op d) ε.i s).2 d.toNat -∗
      xjKD ε Φ q (jexec (genUnop pc op d) ε.i s).2 ls st -∗ xtyOk s ls st -∗ xjRes ε Φ ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genUnop_gen hst] at hc ⊢
  generalize ht : (if op = Op.NOT then AT_BOOL else AT_UNKNOWN) = t at hc ⊢
  obtain ⟨c1, c23⟩ := XCF.bind (xap_xbUnPre op d)
    (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  generalize hs1 : (jexec (xbUnPre op d) ε.i s).2 = s1 at c1 c2 c3 ⊢
  have x1 : XExt s s1 := hs1 ▸ xap_xbUnPre op d ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ xtk_xbUnPre op d ε.i s
  have e2 : (jexec (callHelper H_UNOP) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB 1 } := by
    exact congrArg Prod.snd (xb_jexec_callHelper 1 (by decide) ε.i s1)
  have k2 : xbTys (jexec (callHelper H_UNOP) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper H_UNOP ε.i s1
  have x3 := xap_storeStack RAX (d - 1) t ε.i (jexec (callHelper H_UNOP) ε.i s1).2
  generalize hs2 : (jexec (callHelper H_UNOP) ε.i s1).2 = s2 at c2 c3 e2 k2 x2 x3 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB 1) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
  have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
  iintro #Hx HKF HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hW : uoWx ε.nj + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  have T := xtr_xbUnPre (Φ0 := Φ) (q := q) (s := s) (op := op) (d := d) hop hls hd1 hd hN
    ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl (x2.trans x3)) $$ HKD
  iintro %f1 %⟨hr1, hrip1, h7, h6⟩ HR
  ihave ⟨#Va, HR⟩ := xb_res_val (k := (d - 1).toNat) (by omega) $$ HR
  iapply (xwp_rtCall (ε := ε) (Φ := Φ) (f := f1) (ls := ls) (st := st) (n := s1.buf.length)
    (W := uoWx ε.nj) (Q := iprop(□ valOk (f1 .GPR)[6]!))
    (P := uoP (BitVec.ofNat 64 op)) (by decide) hW (xb_unop_hspec h7) hr1 hrip1 hj2) $$ Hx [] HR
  · rw [show (6 : Nat) = RSI from rfl, h6]
    iexact Va
  iintro !> %f2 %⟨hr2, hrip2, hP⟩ #Hv HR
  iapply (xwp_storeStack (r := RAX) (k := d - 1) (t := t) (by decide) (by omega) (by omega) hls hN c3 hs2B
    hfit hr2 (by rw [hrip2, hl2])) $$ Hc [] HR
  · imodintro; simp only [RAX]; iexact Hv
  iintro %g %⟨hrg, hripg⟩ HR
  have hst' : (jexec (storeStack RAX (d - 1) t) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack RAX (d - 1) t) ε.i s2).2.buf,
      stype := s2.stype.set (d - 1).toNat t, ssrc := s2.ssrc.set (d - 1).toNat (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans k1)) $$ Hty
  have hbool : t = AT_BOOL → xbBool (f2 .GPR)[RAX]! := by
    intro h; subst ht
    by_cases hn : op = Op.NOT
    · apply xb_isBool; apply hP
      simp only [BitVec.toNat_ofNat]; simp [Op.NOT] at hn; omega
    · rw [if_neg hn] at h; exact absurd h (by decide)
  ihave Hty := xb_ty_store (s' := (jexec (storeStack RAX (d - 1) t) ε.i s2).2) (k := (d - 1).toNat)
    (t := t) (v := (f2 .GPR)[RAX]!) (by omega) (by subst ht; split <;> decide) hbool
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ Hty
  unfold xjKF
  iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp; omega⟩ Hty HR
  inext; iexact HVC

end
end

end SafeJIT.X86.Jit
