import SafeJITX86.Jit.XIcCheck
import SafeJITX86.Jit.XOpCall
import SafeJITX86.Jit.XOpElemGen
import SafeJITX86.Sep.Intf.PropGet
import SafeJITX86.SpecParam

set_option linter.unusedSectionVars false

/-! # x86 JIT: `GET_PROP` through its inline cache -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- The continuation after `GET_PROP`'s inline part (offset `n + 99`): the property in RAX. -/
def xiGpDoneK (ε : XJEnv) (E : CoPset) (Φ : Byte → IP) (n : Nat) (a : BitVec 64) (nm : Nat) : IP :=
  iprop(∀ g : Regs, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + 99)⌝ -∗ □ valOk (g .GPR)[RAX]! -∗
    icCell a nm -∗ rtWorld -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000 in
/-- The `GET_PROP` hit path (from `n + 60`): a cached own property is loaded into RAX; a cached
transition goes to the call at `n + 95`. -/
theorem xi_wp_gpHit {ε : XJEnv} {E : CoPset} {Φ : Byte → IP} {n : Nat} {v a : BitVec 64} {nm : Nat}
    (hj : JSeg (compile ε.i).buf (n + 60) xiGpHitB) (hfit : x86JitFits ε.B (compile ε.i).buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ (xiMissK ε E Φ (n + 95) v a nm (fun _ => True) ∧ xiGpDoneK ε E Φ n a nm) -∗
      xiHitK ε E Φ n v a nm (fun _ => True) := by
  simp only [xiGpHitB] at hj
  unfold xiHitK xiMissK xiGpDoneK
  iintro #Hc K %f %p %sh %d %nx %cap %ns %vs %sl %rest %⟨hr, hrip, h7, h6, h11, hp, hv48, -, hc⟩
    Hcap Hsh Hdp Hm #Hsa #Hvs Hcl Hi0 Hi1 Hi2 Hi3 #Hok
  have hcfg := hr.1
  replace h7 : (f .GPR)[7]! = v := h7
  replace h6 : (f .GPR)[6]! = a := h6
  replace h11 : (f .GPR)[11]! = p := h11
  rw [ptsN_eq_bytes 8 (a + 8#64)]
  xjstep Hc hj with Hi1 (v := nx)
  case hea => rw [h6]; exact xo_canon huser (by simp)
  case h1 => rw [h6]; exact xo_ld8 hdat hfit'
  case h2 => rw [h6]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (a + 8#64)]
  have e1 := hgpr
  xjstep Hc hj
  xjstep Hc hj
  split at hrip
  · rename_i hb
    obtain ⟨hr', F⟩ := xb_fin (rs := [RCX]) hr hcfg hgpr (by xjfr) (by decide)
    icases K with ⟨K, -⟩
    ihave HW := Hcl $$ [Hcap Hsh Hdp Hm]
    · iapply (objO_close hc) $$ Hcap Hsh Hdp Hm Hsa Hvs
    iapply K $$ %f %⟨hr', by rw [hrip, jpc_add], (F 7 (by decide) (by decide)).trans h7,
      (F 6 (by decide) (by decide)).trans h6, trivial⟩ [Hi0 Hi1 Hi2 Hi3] HW
    iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
  rename_i hb
  have hnx : nx = 0 := by revert hb; generalize nx = x; bv_decide
  subst hnx
  obtain ⟨hr1, F1⟩ := xb_fin (rs := [RCX]) hr hcfg hgpr (by xjfr) (by decide)
  clear hgpr
  have g6 : (f .GPR)[6]! = a := (F1 6 (by decide) (by decide)).trans h6
  have g11 : (f .GPR)[11]! = p := (F1 11 (by decide) (by decide)).trans h11
  ihave %hs0 := gp_shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', #Hsa', #Hc'⟩ := (show icOk nm sh 0 sl ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜(0 : Addr) = 0 ∧ sl.toNat < ns'.length⌝ ∨ ⌜(0 : Addr) ≠ 0 ∧ sl.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt 0 (nm :: ns'))) by
    unfold icOk; iintro (%h | H)
    · exact absurd h hs0
    · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  icases Hc' with (%⟨-, hsl⟩ | ⟨%⟨h, -⟩, -⟩)
  rotate_left
  · exact absurd rfl h
  have hmv : sl.toNat < vs.length := by omega
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest sl.toNat d hmv $$ Hb
  rw [ptsN_eq_bytes 4 (a + 20#64)]
  xjstep Hc hj with Hi3 (v := sl)
  case hea => rw [g6]; exact xo_canon huser (by simp)
  case h1 => rw [g6]; exact hdat.load4 hfit'
  case h2 => rw [g6]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4 (a + 20#64)]
  have e2 := hgpr
  rw [ptsN_eq_bytes 8 (p + 16#64)]
  xjstep Hc hj with Hdp (v := d)
  case hea => rw [g11]; exact xo_canon huser (by simp)
  case h1 => rw [g11]; exact xo_ld8 hdat hfit'
  case h2 => rw [g11]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (p + 16#64)]
  have e3 := hgpr
  xjstep Hc hj
  xjstep Hc hj
  have ea : BitVec.setWidth 64 sl <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * sl.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * sl.toNat))]
  xjstep Hc hj with He (v := vs[sl.toNat])
  case hea => rw [ea]; exact xo_canon huser (by simp)
  case h1 => rw [ea]; exact xo_ld8 hdat hfit'
  case h2 => rw [ea]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * sl.toNat))]
  have e4 := hgpr
  xjstep Hc hj
  obtain ⟨hr2, -⟩ := xb_fin (rs := [RCX, T0, RAX]) hr1 hcfg hgpr (by xjfr) (by decide)
  have g0 : (f .GPR)[RAX]! = vs[sl.toNat] := by simp only [hgpr]; xjget
  ihave Hb := Hbc $$ He
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
  · iapply (objO_close hc) $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa Hvs
    unfold mblock
    isplitr; · ipureintro; exact hmb
    isplitl [Hbh]; · iexact Hbh
    isplitl [Hbp]; · iexact Hbp
    iexact Hb
  icases K with ⟨-, K⟩
  iapply K $$ %f %⟨hr2, by rw [hrip, jpc_add]⟩ [] [Hi0 Hi1 Hi2 Hi3] HW
  · imodintro; rw [g0]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
  iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
theorem xi_ctx_obj {ε : XJEnv} {Φ : Byte → IP} : xjCtx ε Φ ⊢ objAt ε.p (.fn ε.fi) := by
  unfold xjCtx; iintro ⟨-, -, #Ho, -⟩; iexact Ho

section
variable [SafeJIT.Holds rt_get_prop_spec.Stmt]

/-- The call of `rt_get_prop` on the miss path. -/
theorem xi_gp_hspec {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} {v a : BitVec 64} {nm : Nat}
    (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_GET_PROP → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 199 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ iprop(□ valOk v ∗ □ propName nm ∗ icCell a nm) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) 199 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          (□ valOk (f' .GPR)[0]! ∗ icCell a nm) ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) 199 ∗
          rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have g7 : (g .GPR)[7]! = v := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact h7
  have g6 : (g .GPR)[6]! = a := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact h6
  have M := rt_get_prop_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (n := nm) hcfg (by rw [hrip]; rfl) rfl hal (by omega)
  rw [g7, g6] at M
  have hS := slots_split (a := (g .GPR)[4]! - BitVec.ofNat 64 (8 * 199)) (b := (g .GPR)[4]! - 1584)
    1 198 (by bv_omega)
  iintro #HC #HΦ ⟨#Hv, #Hpn, Hi⟩ Hs HW HJ Hra HK
  ihave ⟨H1, Hs⟩ := hS.1 $$ Hs
  iapply M $$ HC Hv Hpn Hi Hs HW HΦ Hra
  iintro %f' %hret ⟨#Hv', Hi, Hs, HW⟩ Hra
  iapply HK $$ %f' %hret [Hi H1 Hs HW HJ] Hra
  isplitl [Hi]
  · isplitr
    · iexact Hv'
    iexact Hi
  isplitl [H1 Hs]
  · iapply hS.2; isplitl [H1]
    · iexact H1
    iexact Hs
  iframe

set_option maxHeartbeats 4000000 in
/-- The inline part of `GET_PROP` (from the receiver check to the end of the miss call). -/
theorem xi_wp_gpMid {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} {v a : BitVec 64} {nm : Nat}
    (hj : JSeg (compile ε.i).buf n xiGpB) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n)
    (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a) :
    ⊢ xjCtx ε Φ -∗ □ valOk v -∗ □ propName nm -∗ icCell a nm -∗
      slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * 199)) 199 -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
      joinSt ε.nj -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + 99)⌝ -∗ □ valOk (g .GPR)[RAX]! -∗ icCell a nm -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * 199)) 199 -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xiGpB at hj
  have hj1 := hj.left.left
  have hj2 : JSeg (compile ε.i).buf (n + 60) xiGpHitB := by
    have := hj.left.right; rwa [show (xiIcB 0x4b 0x33 0x23).length = 60 from rfl] at this
  have hj3 : JSeg (compile ε.i).buf (n + 95) (xjCallB H_GET_PROP) := by
    have := hj.right; rwa [show (xiIcB 0x4b 0x33 0x23 ++ xiGpHitB).length = 95 from rfl] at this
  have hW : 199 + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  iintro #Hx #Hv #Hpn Hi Hl Hra HW HJ K
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨-, hfit, -, -⟩ := hx
  ihave KK : iprop(xiMissK ε ε.msk Φ (n + 95) v a nm (fun _ => True) ∧ xiGpDoneK ε ε.msk Φ n a nm) $$ [Hl Hra HJ K]
  · isplit
    · unfold xiMissK
      iintro %g %⟨hrg, hripg, hg7, hg6, -⟩ Hi HW
      iapply (xo_wp_call (ε := ε) (Φ := Φ) (h := H_GET_PROP) (W := 199)
        (Q := iprop(□ valOk v ∗ □ propName nm ∗ icCell a nm))
        (Q2 := fun f' => iprop(□ valOk (f' .GPR)[0]! ∗ icCell a nm)) (by decide) hW
        (xi_gp_hspec hg7 hg6) hrg hripg hj3) $$ Hx [Hi] Hl Hra HW HJ
      · isplitr
        · iexact Hv
        isplitr
        · iexact Hpn
        iexact Hi
      iintro !> %f' %⟨hr', hrip'⟩ ⟨#Hv', Hi⟩ Hl Hra HW HJ
      iapply K $$ %f' %⟨hr', by rw [hrip']⟩ [] Hi Hl Hra HW HJ
      imodintro; rw [show RAX = 0 from rfl]; iexact Hv'
    · unfold xiGpDoneK
      iintro %g %hg #Hv' Hi HW
      iapply K $$ %g %hg Hv' Hi Hl Hra HW HJ
  iapply (xi_wp_icCheck (E := ε.msk) (Φ := Φ) (M := n + 95) (A := fun _ => True) (hA := fun _ _ _ h => h) (hAf := trivial)
    hj1 hfit hr hrip h7 h6
    (by rw [show jpc ε.B (n + 95) = jpc ε.B (n + 20) + BitVec.ofNat 64 75 by rw [jpc_add]]; exact congrArg _ (by decide))
    (by rw [show jpc ε.B (n + 95) = jpc ε.B (n + 44) + BitVec.ofNat 64 51 by rw [jpc_add]]; exact congrArg _ (by decide))
    (by rw [show jpc ε.B (n + 95) = jpc ε.B (n + 60) + BitVec.ofNat 64 35 by rw [jpc_add]]; exact congrArg _ (by decide))) $$ Hc Hv Hi HW
  isplit
  · icases KK with ⟨KK, -⟩; iexact KK
  · iapply (xi_wp_gpHit hj2 hfit) $$ Hc KK

set_option maxHeartbeats 8000000 in
spec_holds xwp_GET_PROP := by
  rw [xi_ex_GP hop] at hc ⊢
  have e1 : (((st ++ [v]).length : Nat) : Int) - 1 = ((st.length : Nat) : Int) := by simp
  rw [e1] at hc ⊢
  iintro #Hx HKF Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  ihave #Ho := xi_ctx_obj $$ Hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hics : ε.i.ics = ε.fi.icsP := hin.2.2.2.2.2.1
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave ⟨%hic, -, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨-, -, hicB⟩ := hic
  have hk := hicB pc (by rw [← hfc]; exact hd) (Or.inl (by rw [← hfc]; exact hop))
  generalize hkk : ε.fi.fc.u16 (pc + 1) = k at hk
  have hA : BitVec.ofInt 64 (icAddr ε.i pc) = vbIcAddr ε.fi k := by
    unfold icAddr; rw [BitVec.ofInt_toInt, hics, hfc, hkk]; rfl
  ihave #Hpn := (BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk)) $$ Hns
  have VV : xjRes ε Φ ls (st ++ [v]) ⊢ □ valOk v ∗ xjRes ε Φ ls (st ++ [v]) := by
    have := xb_res_val (ε := ε) (Φ := Φ) (ls := ls) (st := st ++ [v]) (k := st.length) (by simp)
    have ev : (st ++ [v])[st.length]'(by simp) = v := by simp
    rwa [ev] at this
  ihave ⟨#Hv, HR⟩ := VV $$ HR
  -- the emitted pieces
  obtain ⟨c1, c2⟩ := XCF.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_LI _ _) fun _ =>
    XAp.bind xi_ap_gpMid fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  obtain ⟨bs1, he1, hne1, hst1⟩ := xi_ptr_loadStack (ε := ε) (Φ0 := Φ) (ls := ls) (st := st ++ [v]) (s := s)
    (A := fun _ => True) (rd := RDI) (k := (st.length : Int)) (by decide) (fun _ _ _ h => h) hls (by omega)
    (by simp) hN
  have k1 : xbTys (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = xbTys s := xtk_loadStack _ _ ε.i s
  have x1 := xap_loadStack RDI (st.length : Int) ε.i s
  have hj1 : JSeg (compile ε.i).buf s.buf.length bs1 :=
    c1.seg (by rw [he1]) (by rw [he1]) (by rw [he1]) hs.stB hne1
  generalize hs1 : (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = s1 at c2 he1 k1 x1 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hl1 : s1.buf.length = s.buf.length + bs1.length := by rw [he1]; simp
  obtain ⟨c2, c3⟩ := XCF.bind (xap_LI _ _) (fun _ => XAp.bind xi_ap_gpMid fun _ => xap_storeStack _ _ _) c2
  rw [jexec_bind]
  have hv1 : -2 ^ 63 ≤ icAddr ε.i pc ∧ icAddr ε.i pc < 2 ^ 64 := by
    unfold icAddr
    have := @BitVec.le_toInt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1)))
    have := @BitVec.toInt_lt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1)))
    omega
  obtain ⟨bs2, he2, hne2, hst2⟩ := xi_ptr_LI_RSI (ε := ε) (s := s1) (R := xjRes ε Φ ls (st ++ [v]))
    (A := fun g => (g .GPR)[RDI]! = v) hv1 (fun f g hfg hA => (hfg RDI (by decide) (by decide)).trans hA)
  have k2 : xbTys (jexec (LI RSI (icAddr ε.i pc)) ε.i s1).2 = xbTys s1 := xtk_LI _ _ ε.i s1
  have x2 := xap_LI RSI (icAddr ε.i pc) ε.i s1
  have hj2 : JSeg (compile ε.i).buf s1.buf.length bs2 :=
    c2.seg (by rw [he2]) (by rw [he2]) (by rw [he2]) hs1B hne2
  generalize hs2 : (jexec (LI RSI (icAddr ε.i pc)) ε.i s1).2 = s2 at c3 he2 k2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  have hl2 : s2.buf.length = s1.buf.length + bs2.length := by rw [he2]; simp
  obtain ⟨c3, c4⟩ := XCF.bind xi_ap_gpMid (fun _ => xap_storeStack _ _ _) c3
  rw [jexec_bind]
  have e3 := xi_gpMid_eq ε.i s2
  have k3 : xbTys (jexec xiGpMid ε.i s2).2 = xbTys s2 := xi_tk_gpMid ε.i s2
  have x3 := xi_ap_gpMid ε.i s2
  have hj3 : JSeg (compile ε.i).buf s2.buf.length xiGpB :=
    c3.seg (by rw [e3]) (by rw [e3]) (by rw [e3]) hs2B (by simp [xiGpB, xiIcB])
  generalize hs3 : (jexec xiGpMid ε.i s2).2 = s3 at c4 e3 k3 x3 ⊢
  have hs3B : XStB s3 := x3.stB hs2B
  have hl3 : s3.buf.length = s2.buf.length + 99 := by
    rw [e3, List.length_append, show xiGpB.length = 99 from rfl]
  -- run it
  iapply (hst1 ε.msk Φ f s.buf.length hj1 hfit hr hrip trivial) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, -, hv1'⟩ HR
  have h71 : (f1 .GPR)[RDI]! = v := by rw [hv1']; simp
  iapply (hst2 ε.msk Φ f1 s1.buf.length hj2 hfit hr1 (by rw [hrip1, hl1]) h71) $$ Hc HR
  iintro %f2 %⟨hr2, hrip2, h72, h62⟩ HR
  rw [hA] at h62
  ihave ⟨Hs, Hl, HW, HJ, HG, Hcl⟩ := xi_res_ic (W := 199) (by unfold xjW vcW vcR; omega) $$ HR
  ihave ⟨HS, HIc, HGcl⟩ := vb_globalsInv_ic $$ HG
  imod (vb_ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  iapply (xi_wp_gpMid (Φ := Φ) (nm := ε.fi.ics[k]) hj3 hr2 (by rw [hrip2, hl2]) h72 h62)
    $$ Hx Hv Hpn Hi Hs Hl HW HJ
  iintro %g %⟨hrg, hripg⟩ #Hvg Hi Hs Hl HW HJ
  imod (vb_ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
  ihave HG := HGcl $$ HS HIc
  ihave HR := Hcl $$ Hs Hl HW HJ HG
  iapply (xwp_storeStack (r := RAX) (k := (st.length : Int)) (t := AT_UNKNOWN) (by decide) (by omega)
    (by simp) hls hN c4 hs3B hfit hrg (by rw [hripg, hl3])) $$ Hc Hvg HR
  iintro %g' %⟨hrg', hripg'⟩ HR
  have hst' : (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s3).2 = { s3 with
      buf := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s3).2.buf,
      stype := s3.stype.set st.length AT_UNKNOWN, ssrc := s3.ssrc.set st.length (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st ++ [v]) (k3.trans (k2.trans k1))) $$ Hty
  ihave Hty := xo_ty_store (s' := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s3).2)
    (ls := ls) (st := st ++ [v]) (k := st.length) (t := AT_UNKNOWN) (v := (g .GPR)[RAX]!) (by simp)
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty]
  · isplitl [Hty]
    · iexact Hty
    unfold xtyV; rw [if_neg (by decide)]; isplitr
    · iempintro
    ipureintro; intro h; cases h
  unfold xjKF
  rw [Int.toNat_natCast]
  iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp⟩ Hty HR HVC
end

end
end SafeJIT.X86.Jit
