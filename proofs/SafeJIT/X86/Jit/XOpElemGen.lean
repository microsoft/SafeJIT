import SafeJIT.X86.Jit.XBinInt
import SafeJIT.X86.Jit.XVStk
import SafeJIT.X86.Sep.Intf.GetElem
import SafeJIT.X86.Sep.Intf.SetElem
import SafeJIT.X86.Sep.Intf.Value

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
  rw [if_pos h]; simp only [jexec_bind]

theorem xo_ex_SE_gen {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc ≠ S_ARRAY) :
    (jexec (genSetElem pc d) i s).2 = (jexec ((loadStack RDI (d - 3) >>= fun _ => loadStack RSI (d - 2) >>=
      fun _ => loadStack RDX (d - 1)) >>= fun _ => callHelper H_SET_ELEM >>= fun _ =>
      storeStack RAX (d - 3) (s.stype.getD (d - 1).toNat 0)) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  have hst : ∀ s, jexec (stypeAt (d - 1)) i s = (s.stype.getD (d - 1).toNat 0, s) := fun _ => rfl
  rw [genSetElem, jexec_bind, hst]
  dsimp only
  rw [jexec_bind, hrd]
  dsimp only
  rw [if_pos h]
  simp only [jexec_bind]

theorem xo_ex_GL_gen {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc ≠ S_ARRAY) :
    (jexec (genGetLength pc d) i s).2 = (jexec (loadStack RDI (d - 1) >>=
      fun _ => callHelper H_GET_LENGTH >>= fun _ => storeStack RAX (d - 1) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetLength, jexec_bind, hrd]
  rw [if_pos h]; simp only [jexec_bind]

section
variable [G : EngineGS] [HG : HeapGS]
set_option maxRecDepth 100000

/-- `xb_ty_store` with the type fact of the stored value given. -/
theorem xo_ty_store {s s' : JS} {ls st : List (BitVec 64)} {k t : Nat} {v : BitVec 64}
    (hk : k ≤ st.length)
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
      simp only [List.length_take, Nat.min_eq_left hk, Nat.sub_self, List.getElem?_cons_zero,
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

theorem vsm2_ctx {ε : XJEnv} {Φ : Byte → IP} :
    xjCtx ε Φ ⊢ ⌜x86JitIn ε.fi ε.i ∧ x86JitFits ε.B (compile ε.i).buf.length ∧
      ε.fi.fc.nlocals + ε.fi.fc.maxStack ≤ ε.N ∧ ε.a.toNat + 8 * ε.N = ε.Ee.toNat⌝ ∗
      codeAt ε.B (compile ε.i).buf := by
  unfold xjCtx
  iintro ⟨%h, #Hc, -⟩
  isplitr
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · iexact Hc

/-- **Pushing `r`** onto the stack `st` (nothing pending): `storeStack r |st| t`. -/
theorem vsm2_wp_storePush {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {E : CoPset} {Φ : Byte → IP} {f : Regs} {r : Nat} {t : Nat}
    (hrr : r < 16) (hlt : ls.length + st.length < ε.N) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hv : s.virt = false)
    (hc : XCF ε.i q s (jexec (storeStack r (st.length : Int) t) ε.i s).2)
    (hs : XStB s) (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (jexec (storeStack r (st.length : Int) t) ε.i s).2.buf.length⌝ -∗
        xjRes ε Φ0 ls (st ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hb : (jexec (storeStack r (st.length : Int) t) ε.i s).2.buf =
      s.buf ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) r := by
    simp [storeStack, stackOff, jexec_bind, jexec_get, hv]
  have hj : JSeg (compile ε.i).buf s.buf.length (stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) r) :=
    hc.seg hb (by simp [storeStack, stackOff, jexec_bind, jexec_get, hv])
      (by simp [storeStack, stackOff, jexec_bind, jexec_get, hv]) hs (by simp [stB, emitB])
  have hrk := XRk.of_regs hr
  iintro #Hc #Hv HR HK
  ihave ⟨%w, Hp, Hcl⟩ := xo_res_push hlt $$ HR
  have L := wp_jstore (E := E) (Φ := Φ) (r := r) (base := R_SLOTS) (p := rwPerm)
    (off := (ε.i.fc.nlocals + (st.length : Int)) * 8)
    (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (w := w) hrr (by decide) (by decide) (by omega) (by omega) hj hfit hr.1.1 hrip
    (by rw [xb_slot_addr (j := ε.i.fc.nlocals + st.length) hrk (by push_cast; omega), hls]) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  iapply HK $$ %f1 %⟨(xb_regs_same hrk hcfg1 hg1).regs, by rw [hrip1, hb]; simp⟩
  iapply Hcl $$ Hp Hv

/-- **Storing `r` into stack entry `k ≤ |st|`** (nothing pending). -/
theorem vsm2_wp_storeLe {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {E : CoPset} {Φ : Byte → IP} {f : Regs} {r k : Nat} {t : Nat}
    (hrr : r < 16) (hk : k ≤ st.length) (hlt : ls.length + k < ε.N) (hls : ls.length = ε.i.fc.nlocals)
    (hN : 8 * ε.N ≤ 0x800000) (hv : s.virt = false)
    (hc : XCF ε.i q s (jexec (storeStack r (k : Int) t) ε.i s).2)
    (hs : XStB s) (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (f .GPR)[r]! -∗ xjRes ε Φ0 ls st -∗
      (∀ g, ⌜XRegsOk ε g ls ∧ g .RIP = jpc ε.B (jexec (storeStack r (k : Int) t) ε.i s).2.buf.length⌝ -∗
        xjRes ε Φ0 ls (st.take k ++ [(f .GPR)[r]!]) -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rcases Nat.lt_or_ge k st.length with h | h
  · have T := xwp_storeStack (Φ0 := Φ0) (E := E) (Φ := Φ) (t := t) hrr (by omega) (by simpa using h) hls hN hv
      hc hs hfit hr hrip
    simp only [Int.toNat_natCast] at T
    exact T
  · have e : k = st.length := by omega
    subst e
    rw [List.take_of_length_le (le_refl _)]
    exact vsm2_wp_storePush (Φ0 := Φ0) (E := E) (Φ := Φ) (t := t) hrr hlt hls hN hv hc hs hfit hr hrip

/-- **The call of helper `h` and the store of its result** (nothing pending), from the state
`s1` after the argument loads. -/
theorem vsm2_wp_callStore [SafeJIT.Holds xwp_rtCall.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f1 : Regs}
    {ls st : List (BitVec 64)} {q h W k t : Nat} {s0 s1 : JS} {Q : IP} {Pv : BitVec 64 → Prop}
    (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h →
      g .GPR = (f1 .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (s1.buf.length + (xjHelperB ε.i h).length))) -∗
        xjRtK ε Φ g (jpc ε.B (s1.buf.length + (xjHelperB ε.i h).length)) W Pv -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hk : k ≤ st.length) (hlt : ls.length + k < ε.N)
    (hT : ∀ v, Pv v → xtyOk s0 ls st ⊢ xtyV t v) (k1 : xbTys s1 = xbTys s0)
    (hr1 : XRegsOk ε f1 ls) (hrip1 : f1 .RIP = jpc ε.B s1.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs1B : XStB s1) (hv : s1.virt = false)
    (hc : XCF ε.i q s1 (jexec (callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s1).2) :
    ⊢ xjCtx ε Φ -∗ Q -∗
      xjKF ε Φ (jexec (storeStack RAX (k : Int) t) ε.i (jexec (callHelper h) ε.i s1).2).2 (k + 1) -∗
      xtyOk s0 ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f1) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) hc
  have k2 : xbTys (jexec (callHelper h) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper h ε.i s1
  generalize hs2 : (jexec (callHelper h) ε.i s1).2 = s2 at c2 c3 k2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  iintro #Hx HQ HKF Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have e2 : s2 = { s1 with buf := s1.buf ++ xjHelperB ε.i h } := by
    rw [← hs2]; exact congrArg Prod.snd (jexec_callHelper h ε.i hin.2.2.2.1 s1)
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjHelperB ε.i h) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (List.ne_nil_of_length_pos (by simp [xjHelperB]))
  have hl2 : s2.buf.length = s1.buf.length + (xjHelperB ε.i h).length := by rw [e2]; simp
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  iapply (xwp_rtCall (ε := ε) (Φ := Φ) (f := f1) (ls := ls) (st := st) (n := s1.buf.length)
    (W := W) (Q := Q) (P := Pv) hh hW hspec hr1 hls hrip1 hj2) $$ Hx HQ HR
  iintro !> %f2 %⟨hr2, -, hrip2, hP⟩ #Hv HR
  have hv2 : s2.virt = false := by rw [e2]; exact hv
  iapply (vsm2_wp_storeLe (r := RAX) (k := k) (t := t) (by decide) hk hlt
    hls hN hv2 c3 hs2B hfit hr2 (by rw [hrip2, hl2])) $$ Hc [] HR
  · imodintro; simp only [RAX]; iexact Hv
  iintro %g %⟨hrg, hripg⟩ HR
  have hst' : (jexec (storeStack RAX (k : Int) t) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack RAX (k : Int) t) ε.i s2).2.buf,
      stype := s2.stype.set k t, ssrc := s2.ssrc.set k (-1) } := by
    simp [storeStack, stackOff, jexec_bind, hv2]
  ihave #Ht := (hT (f2 .GPR)[RAX]! hP) $$ Hty
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans k1)) $$ Hty
  ihave Hty := xo_ty_store (s' := (jexec (storeStack RAX (k : Int) t) ε.i s2).2) (k := k)
    (t := t) (v := (f2 .GPR)[RAX]!) hk
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty Ht]
  · isplitl [Hty]
    · iexact Hty
    · iexact Ht
  unfold xjKF
  try rw [Int.toNat_natCast]
  iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp; omega⟩ Hty HR
  inext; iexact HVC

/-- **A helper call whose result is stored** (nothing pending): a prefix `pre` (loading the
arguments), the call of helper `h` (spilling the register locals), and the store of `rax` (a
valid value with `Pv`) to stack entry `k` with type `t`. -/
theorem xo_wp_hstore [SafeJIT.Holds xwp_rtCall.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {q h W k t : Nat} {s : JS} {pre : JM Unit} {Qp : Regs → Prop} {Q : Regs → IP}
    {Pv : BitVec 64 → Prop}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε (fun g => XLocOk g ls) q s pre (xjRes ε Φ ls st) (fun _ => True) Qp)
    (ha : XAp pre) (htk : XTk pre) (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ f1, Qp f1 → ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h →
      g .GPR = (f1 .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q f1 -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm
          (qword (jpc ε.B ((jexec pre ε.i s).2.buf.length + (xjHelperB ε.i h).length))) -∗
        xjRtK ε Φ g (jpc ε.B ((jexec pre ε.i s).2.buf.length + (xjHelperB ε.i h).length)) W Pv -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hQ : ∀ f1, Qp f1 → xjRes ε Φ ls st ⊢ Q f1 ∗ xjRes ε Φ ls st)
    (hk : k ≤ st.length) (hlt : k < st.length ∨ ls.length + k < ε.N) (hT : ∀ v, Pv v → xtyOk s ls st ⊢ xtyV t v)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hv : s.virt = false)
    (hc : XCF ε.i q s (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2 ls st -∗
      xjKF ε Φ (jexec (pre >>= fun _ => callHelper h >>= fun _ => storeStack RAX (k : Int) t) ε.i s).2 (k + 1) -∗
      xtyOk s ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c23⟩ := XCF.bind ha (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind, jexec_bind]
  generalize hs1 : (jexec pre ε.i s).2 = s1 at c1 c23 hspec ⊢
  have x1 : XExt s s1 := hs1 ▸ ha ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ htk ε.i s
  have x23 := (XAp.bind (xap_callHelper h) fun _ => xap_storeStack RAX (k : Int) t) ε.i s1
  rw [jexec_bind] at x23
  have hs1B : XStB s1 := x1.stB hs.stB
  iintro #Hx HKD HKF Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave Hb := xb_res_vstk $$ HR
  icases Hb with ⟨%lm, %hlm, Hb, Hcl0⟩
  ihave HR := Hcl0 $$ Hb
  have hlt' : ls.length + k < ε.N := by rcases hlt with h | h <;> omega
  have T := hm hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq (XRk.of_regs hr) hrip trivial
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kdL rfl x23) $$ HKD
  iintro %f1 %⟨hr1, hrip1, hp1⟩ HR
  ihave ⟨HQ, HR⟩ := (hQ f1 hp1) $$ HR
  have hv1 : s1.virt = false := by rw [← hs1, htk.virt]; exact hv
  iapply (vsm2_wp_callStore (s0 := s) (Q := Q f1) (Pv := Pv) hh hW (hspec f1 hp1) hk hlt' hT k1 hr1.regs
    hrip1 hls hs1B hv1 c23) $$ Hx HQ HKF Hty HR HVC

theorem xo_ge_hspec [SafeJIT.Holds rt_get_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ra : Addr} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 3 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * geWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ (□ valOk (f .GPR)[7]! ∗ □ valOk (f .GPR)[6]!) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * geWx ε.nj)) (geWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        xjRtK ε Φ g ra (geWx ε.nj) (fun _ => True) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_get_elem_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 7 (by decide) (by decide), e 6 (by decide) (by decide)] at M
  iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hb Hs HW HJ Hra
  iintro %f' %hret ⟨#Hv, Hs, HW, HJ⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr
  · iexact Hv
  isplitr
  · ipureintro; trivial
  iframe

/-- `loadStack RDI k; loadStack RSI (k + 1)` (nothing pending). -/
theorem xo_tr_load2 {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q k : Nat} {s : JS}
    (hls : ls.length = ε.i.fc.nlocals) (hk : k + 1 < st.length) (hpb : st.length ≤ s.pb)
    (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (fun g => XLocOk g ls) q s (loadStack RDI (k : Int) >>= fun _ => loadStack RSI ((k + 1 : Nat) : Int))
      (xjRes ε Φ0 ls st)
      (fun _ => True) (fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1]) := by
  have p1 := (xtk_loadStack RDI (k : Int)).pb ε.i s
  refine XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
    (xtr_loadStackN (A := fun _ => True) (by simp) (fun _ _ _ _ => trivial) hpb hls (by omega)
      (by simp; omega) hN) ?_
  refine XTr.conseq (xtr_loadStackN (rd := RSI) (k := ((k + 1 : Nat) : Int))
    (A := fun g => (g .GPR)[RDI]! = st[k]) (by simp)
    (fun f g hfg h => (hfg RDI (by decide) (by decide)).trans h)
    (by rw [p1]; exact hpb) hls (by omega) (by simp; omega) hN)
    (fun g h => by simpa using h.2) (fun g h => ⟨h.1, by simpa using h.2⟩)

theorem xo_GE_gen [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_get_elem_spec.Stmt] {ε : XJEnv}
    {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s) (hv : s.virt = false)
    (hpb : (st ++ [a, b]).length ≤ s.pb)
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
    (fun hN => xo_tr_load2 hls (by simp) hpb hN)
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
    (by simp) (Or.inl (by simp)) (fun _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h) hq hr hrip hls hs hv hc

theorem xo_se_hspec [SafeJIT.Holds rt_set_elem_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ra : Addr} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 4 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * seWx ε.nj ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ (□ valOk (f .GPR)[7]! ∗ □ valOk (f .GPR)[6]! ∗ □ valOk (f .GPR)[2]!) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * seWx ε.nj)) (seWx ε.nj) -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        xjRtK ε Φ g ra (seWx ε.nj) (fun w => w = (f .GPR)[2]!) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_set_elem_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (nj := ε.nj) hcfg (by rw [hrip]; rfl) rfl hal hsl
  rw [e 7 (by decide) (by decide), e 6 (by decide) (by decide), e 2 (by decide) (by decide)] at M
  iintro #HC #HΦ ⟨#Ha, #Hb, #Hv⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Ha Hb Hv Hs HW HJ Hra
  iintro %f' %hret ⟨%he, Hs, HW, HJ⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr
  · rw [he]; iexact Hv
  isplitr
  · ipureintro; exact he
  iframe

theorem xo_gl_hspec [SafeJIT.Holds rt_get_length_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ra : Addr} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 5 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 199 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) 199 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        xjRtK ε Φ g ra 199 (fun _ => True) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have e : ∀ i, i < 16 → i ≠ 4 → (g .GPR)[i]! = (f .GPR)[i]! := fun i hi h => by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_get_length_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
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
  isplitr
  · ipureintro; trivial
  isplitl [H1 Hs]
  · iapply S.2; isplitl [H1]
    · iexact H1
    · iexact Hs
  iframe

/-- `loadStack RDI k; loadStack RSI (k + 1); loadStack RDX (k + 2)` (nothing pending). -/
theorem xo_tr_load3 {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q k : Nat} {s : JS}
    (hls : ls.length = ε.i.fc.nlocals) (hk : k + 2 < st.length) (hpb : st.length ≤ s.pb)
    (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε (fun g => XLocOk g ls) q s (loadStack RDI (k : Int) >>= fun _ => loadStack RSI ((k + 1 : Nat) : Int) >>= fun _ =>
      loadStack RDX ((k + 2 : Nat) : Int)) (xjRes ε Φ0 ls st)
      (fun _ => True) (fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1] ∧
        (g .GPR)[RDX]! = st[k + 2]) := by
  have p1 := (xtk_loadStack RDI (k : Int)).pb ε.i s
  have p2 := (xtk_loadStack RSI ((k + 1 : Nat) : Int)).pb ε.i (jexec (loadStack RDI (k : Int)) ε.i s).2
  refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (xtr_loadStackN (A := fun _ => True) (by simp) (fun _ _ _ _ => trivial) hpb hls (by omega)
      (by simp; omega) hN) ?_
  refine XTr.bind (xap_loadStack _ _) (fun _ => xap_loadStack _ _)
    (XTr.conseq (xtr_loadStackN (rd := RSI) (k := ((k + 1 : Nat) : Int))
      (A := fun g => (g .GPR)[RDI]! = st[k]) (by simp)
      (fun f g hfg h => (hfg RDI (by decide) (by decide)).trans h) (by rw [p1]; exact hpb) hls (by omega)
      (by simp; omega) hN)
      (fun g h => by simpa using h.2) (fun g h => h)) ?_
  refine XTr.conseq (xtr_loadStackN (rd := RDX) (k := ((k + 2 : Nat) : Int))
    (A := fun g => (g .GPR)[RDI]! = st[k] ∧ (g .GPR)[RSI]! = st[k + 1])
    (by simp) (fun f g hfg h => ⟨(hfg RDI (by decide) (by decide)).trans h.1,
      (hfg RSI (by decide) (by decide)).trans h.2⟩) (by rw [p2, p1]; exact hpb) hls (by omega)
      (by simp; omega) hN)
    (fun g h => ⟨h.1, by have h2 := h.2; simp only [Int.toNat_natCast] at h2; exact h2⟩)
    (fun g h => ⟨h.1.1, h.1.2, by have h2 := h.2; simp only [Int.toNat_natCast] at h2; exact h2⟩)

theorem xo_SE_gen [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_set_elem_spec.Stmt] {ε : XJEnv}
    {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a b v : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s) (hv : s.virt = false)
    (hpb : (st ++ [a, b, v]).length ≤ s.pb)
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
    ?_ (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_loadStack _ _) fun _ => xap_loadStack _ _)
    (XTk.bind (xtk_loadStack _ _) fun _ => XTk.bind (xtk_loadStack _ _) fun _ => xtk_loadStack _ _)
    (by decide) (by unfold xjW vcW vcR; omega) ?_ ?_ (by simp) (Or.inl (by simp)) ?_ hq hr hrip hls hs hv hc
  · exact fun hN => xo_tr_load3 hls (by simp) hpb hN
  · intro f1 ⟨_, _, h2⟩
    have M := xo_se_hspec (ε := ε) (Φ := Φ) (f := f1)
      (ra := jpc ε.B ((jexec (loadStack RDI (st.length : Int) >>= fun _ =>
        loadStack RSI ((st.length + 1 : Nat) : Int) >>= fun _ => loadStack RDX ((st.length + 2 : Nat) : Int))
          ε.i s).2.buf.length + (xjHelperB ε.i 4).length))
    rw [show (f1 .GPR)[2]! = (f1 .GPR)[RDX]! from rfl, h2] at M ⊢
    exact M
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
  · intro w hw
    subst hw
    iintro #Hty
    unfold xtyOk
    icases Hty with ⟨-, #Hs, -⟩
    iapply Hs; ipureintro; simp

theorem xo_GL_gen [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_get_length_spec.Stmt] {ε : XJEnv}
    {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a : BitVec 64} (hst : strategy ε.i pc ≠ S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s) (hv : s.virt = false)
    (hpb : (st ++ [a]).length ≤ s.pb)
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
    (fun hN => xtr_loadStackN (A := fun _ => True) (by simp) (fun _ _ _ _ => trivial) hpb hls (by omega)
      (by simp) hN)
    (xap_loadStack _ _) (xtk_loadStack _ _)
    (by decide) (by unfold xjW vcW vcR; omega) (fun f1 _ => xo_gl_hspec)
    (fun f1 ⟨_, h7⟩ => by
      iintro HR
      ihave ⟨#Va, HR⟩ := xb_res_val (k := st.length) (by simp) $$ HR
      iframe HR
      rw [show (7 : Nat) = RDI from rfl, h7]
      iexact Va)
    (by simp) (Or.inl (by simp)) (fun _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h) hq hr hrip hls hs hv hc

end

end SafeJIT.X86.Jit
