import SafeJITX86.Jit.XIcGet
import SafeJITX86.Sep.Intf.PropSet
import SafeJITX86.SpecParam

set_option linter.unusedSectionVars false

/-! # x86 JIT: `SET_PROP` through its inline cache -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- The continuation after `SET_PROP`'s inline part (offset `n + 106`): the stored value in RAX. -/
def xiSpDoneK (ε : XJEnv) (E : CoPset) (Φ : Byte → IP) (n : Nat) (a : BitVec 64) (nm : Nat)
    (w : BitVec 64) : IP :=
  iprop(∀ g : Regs, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + 106) ∧ (g .GPR)[RAX]! = w⌝ -∗
    icCell a nm -∗ rtWorld -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000 in
/-- The `SET_PROP` hit path (from `n + 60`): store `w` (in RDX) in the cached slot and, for a cached
transition, move the object to the cached shape. -/
theorem xi_wp_spHit {ε : XJEnv} {E : CoPset} {Φ : Byte → IP} {n : Nat} {v a w : BitVec 64} {nm : Nat}
    (hj : JSeg (compile ε.i).buf (n + 60) xiSpHitB) (hfit : x86JitFits ε.B (compile ε.i).buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk w -∗ xiSpDoneK ε E Φ n a nm w -∗
      xiHitK ε E Φ n v a nm (fun g => (g .GPR)[RDX]! = w) := by
  simp only [xiSpHitB] at hj
  unfold xiHitK xiSpDoneK
  iintro #Hc #Hw K %f %p %sh %d %nx %cap %ns %vs %sl %rest %⟨hr, hrip, h7, h6, h11, hp, hv48, h2, hc⟩
    Hcap Hsh Hdp Hm #Hsa #Hvs Hcl Hi0 Hi1 Hi2 Hi3 #Hok
  have hcfg := hr.1
  replace h6 : (f .GPR)[6]! = a := h6
  replace h11 : (f .GPR)[11]! = p := h11
  replace h2 : (f .GPR)[2]! = w := h2
  ihave %hs0 := gp_shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', #Hsa', #Hc'⟩ := (show icOk nm sh nx sl ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜nx = 0 ∧ sl.toNat < ns'.length⌝ ∨ ⌜nx ≠ 0 ∧ sl.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt nx (nm :: ns'))) by
    unfold icOk; iintro (%h | H)
    · exact absurd h hs0
    · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  rw [ptsN_eq_bytes 4 (a + 20#64)]
  xjstep Hc hj with Hi3 (v := sl)
  case hea => rw [h6]; exact xo_canon huser (by simp)
  case h1 => rw [h6]; exact hdat.load4 hfit'
  case h2 => rw [h6]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4 (a + 20#64)]
  have e1 := hgpr
  obtain ⟨hr1, F1⟩ := xb_fin (rs := [RCX]) hr hcfg hgpr (by xjfr) (by decide)
  have g11 : (f .GPR)[11]! = p := (F1 11 (by decide) (by decide)).trans h11
  rw [ptsN_eq_bytes 8 (p + 16#64)]
  xjstep Hc hj with Hdp (v := d)
  case hea => rw [h11]; exact xo_canon huser (by simp)
  case h1 => rw [h11]; exact xo_ld8 hdat hfit'
  case h2 => rw [h11]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 (p + 16#64)]
  have e2 := hgpr
  xjstep Hc hj
  have e3 := hgpr
  xjstep Hc hj
  obtain ⟨hr2, F2⟩ := xb_fin (rs := [RCX, T1]) hr hcfg hgpr (by xjfr) (by decide)
  have ea : BitVec.setWidth 64 sl <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * sl.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have g10 : (f .GPR)[10]! = d + BitVec.ofNat 64 (8 * sl.toNat) := by
    simp only [hgpr]; xjget; rw [ea]
  have g2 : (f .GPR)[2]! = w := (F2 2 (by decide) (by decide)).trans h2
  have g6 : (f .GPR)[6]! = a := (F2 6 (by decide) (by decide)).trans h6
  have g11' : (f .GPR)[11]! = p := (F2 11 (by decide) (by decide)).trans h11
  clear hgpr e1 e2 e3
  icases Hc' with (%⟨hnx, hsl⟩ | ⟨%⟨hnx, hsl, hL⟩, #Hnx⟩)
  · subst hnx
    have hmv : sl.toNat < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_set vs rest sl.toNat d hmv $$ Hb
    rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * sl.toNat))]
    xjstep Hc hj with He writes (bytesOf 8 w)
    case hea => rw [g10]; exact xo_canon huser (by simp)
    case h1 => rw [g10]; exact xo_rd8 hdat hfit' rfl
    case h2 => rw [g10]; exact xo_wr8 hdat hfit' rfl
    case left => rw [g10]; simpa using writes_store _
    case left => rw [g10, g2]; exact hdat.store (n := 8) (by simp) (by decide) _
    simp only [bytesAt, ← ptsN_eq_bytes]
    have g2 : (f .GPR)[2]! = w := by rw [hgpr]; exact g2
    have g6 : (f .GPR)[6]! = a := by rw [hgpr]; exact g6
    obtain ⟨hr2, -⟩ := xb_fin (rs := []) hr2 hcfg hgpr (by intros; rfl) (by decide)
    clear hgpr
    rw [ptsN_eq_bytes 8 (a + 8#64)]
    xjstep Hc hj with Hi1 (v := 0)
    case hea => rw [g6]; exact xo_canon huser (by simp)
    case h1 => rw [g6]; exact xo_ld8 hdat hfit'
    case h2 => rw [g6]; exact xo_rd8 hdat hfit' rfl
    rw [← ptsN_eq_bytes 8 (a + 8#64)]
    xjstep Hc hj
    xjstep Hc hj
    split at hrip
    rotate_left
    · rename_i hb; exact absurd (by decide) hb
    rw [show jpc ε.B (n + 90) + 4#64 = jpc ε.B (n + 94) by rw [jpc_add]] at hrip
    replace hj := JSeg.right (bs := [73, 137, 75, 8]) hj
    xjstep Hc hj
    xjstep Hc hj
    obtain ⟨hr3, -⟩ := xb_fin (rs := [RCX, RAX]) hr2 hcfg hgpr (by xjfr) (by decide)
    have g0 : (f .GPR)[RAX]! = w := by simp only [hgpr]; xjget; exact g2
    ihave Hb := Hbc $$ He
    ihave HW := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
    · iapply (objO_close (rest := rest) (vs := vs.set sl.toNat w) (ns := ns) ⟨by simp; omega, hc.2⟩) $$
        Hcap Hsh Hdp [Hbh Hbp Hb] Hsa [Hvs]
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_set]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply valOks_set vs _ _ hmv
        isplitl; · iexact Hvs
        iexact Hw
    iapply K $$ %f %⟨hr3, by rw [hrip, jpc_add], g0⟩ [Hi0 Hi1 Hi2 Hi3] HW
    iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
  · have hr8 : 8 ≤ rest.length := by omega
    ihave ⟨⟨%w', He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
    have esl : BitVec.ofNat 64 (8 * sl.toNat) = BitVec.ofNat 64 (8 * vs.length) := by rw [hsl, hc.1]
    rw [esl] at g10
    rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * vs.length))]
    xjstep Hc hj with He writes (bytesOf 8 w)
    case hea => rw [g10]; exact xo_canon huser (by simp)
    case h1 => rw [g10]; exact xo_rd8 hdat hfit' rfl
    case h2 => rw [g10]; exact xo_wr8 hdat hfit' rfl
    case left => rw [g10]; simpa using writes_store _
    case left => rw [g10, g2]; exact hdat.store (n := 8) (by simp) (by decide) _
    simp only [bytesAt, ← ptsN_eq_bytes]
    have g2 : (f .GPR)[2]! = w := by rw [hgpr]; exact g2
    have g6 : (f .GPR)[6]! = a := by rw [hgpr]; exact g6
    have g11' : (f .GPR)[11]! = p := by rw [hgpr]; exact g11'
    obtain ⟨hr2, -⟩ := xb_fin (rs := []) hr2 hcfg hgpr (by intros; rfl) (by decide)
    clear hgpr
    rw [ptsN_eq_bytes 8 (a + 8#64)]
    xjstep Hc hj with Hi1 (v := nx)
    case hea => rw [g6]; exact xo_canon huser (by simp)
    case h1 => rw [g6]; exact xo_ld8 hdat hfit'
    case h2 => rw [g6]; exact xo_rd8 hdat hfit' rfl
    rw [← ptsN_eq_bytes 8 (a + 8#64)]
    xjstep Hc hj
    xjstep Hc hj
    split at hrip
    · rename_i hb
      have : nx = 0 := by revert hb; generalize nx = x; bv_decide
      exact absurd this hnx
    obtain ⟨hr2', F⟩ := xb_fin (rs := [RCX]) hr2 hcfg hgpr (by xjfr) (by decide)
    have g11 : (f .GPR)[11]! = p := (F 11 (by decide) (by decide)).trans g11'
    have g1 : (f .GPR)[1]! = nx := by simp only [hgpr]; xjget
    have g2 : (f .GPR)[2]! = w := (F 2 (by decide) (by decide)).trans g2
    clear hgpr
    rw [ptsN_eq_bytes 8 (p + 8#64)]
    xjstep Hc hj with Hsh writes (bytesOf 8 nx)
    case hea => rw [g11]; exact xo_canon huser (by simp)
    case h1 => rw [g11]; exact xo_rd8 hdat hfit' rfl
    case h2 => rw [g11]; exact xo_wr8 hdat hfit' rfl
    case left => rw [g11]; simpa using writes_store _
    case left => rw [g11, g1]; exact hdat.store (n := 8) (by simp) (by decide) _
    simp only [bytesAt, ← ptsN_eq_bytes]
    have g2 : (f .GPR)[2]! = w := by rw [hgpr]; exact g2
    obtain ⟨hr2, -⟩ := xb_fin (rs := []) hr2' hcfg hgpr (by intros; rfl) (by decide)
    clear hgpr
    xjstep Hc hj
    xjstep Hc hj
    obtain ⟨hr3, -⟩ := xb_fin (rs := [RAX]) hr2 hcfg hgpr (by xjfr) (by decide)
    have g0 : (f .GPR)[RAX]! = w := by simp only [hgpr]; xjget; exact g2
    ihave Hb := Hbc $$ He
    ihave HW := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
    · iapply (objO_close (rest := rest.drop 8) (vs := vs ++ [w]) (ns := nm :: ns)
        ⟨by simp; omega, by simp; omega, hc.2.2⟩) $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hnx [Hvs]
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
            List.length_nil]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply BigSepL.bigSepL_snoc.2
        isplitl; · iexact Hvs
        iexact Hw
    iapply K $$ %f %⟨hr3, by rw [hrip, jpc_add], g0⟩ [Hi0 Hi1 Hi2 Hi3] HW
    iapply sp_ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
section
variable [SafeJIT.Holds rt_set_prop_spec.Stmt]

/-- The call of `rt_set_prop` on the miss path. -/
theorem xi_sp_hspec {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} {v a w : BitVec 64} {nm : Nat}
    (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a) (h2 : (f .GPR)[RDX]! = w) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_SET_PROP → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 205 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ iprop(□ valOk v ∗ □ valOk w ∗ □ propName nm ∗ icCell a nm ∗ shapesInv) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 205)) 205 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          (⌜(f' .GPR)[0]! = w⌝ ∗ icCell a nm ∗ shapesInv) ∗
          slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 205)) 205 ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have g7 : (g .GPR)[7]! = v := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact h7
  have g6 : (g .GPR)[6]! = a := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact h6
  have g2 : (g .GPR)[2]! = w := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact h2
  have M := rt_set_prop_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (n := nm) hcfg (by rw [hrip]; rfl) rfl hal (by omega)
  rw [g7, g6, g2] at M
  have hS := slots_split (a := (g .GPR)[4]! - BitVec.ofNat 64 (8 * 205)) (b := (g .GPR)[4]! - 1632)
    1 204 (by bv_omega)
  iintro #HC #HΦ ⟨#Hv, #Hw, #Hpn, Hi, HS⟩ Hs HW HJ Hra HK
  ihave ⟨H1, Hs⟩ := hS.1 $$ Hs
  iapply M $$ HC Hv Hw Hpn Hi Hs HW HS HΦ Hra
  iintro %f' %hret ⟨%h0, Hi, Hs, HW, HS⟩ Hra
  iapply HK $$ %f' %hret [Hi HS H1 Hs HW HJ] Hra
  isplitl [Hi HS]
  · isplitr
    · ipureintro; exact h0
    isplitl [Hi]
    · iexact Hi
    iexact HS
  isplitl [H1 Hs]
  · iapply hS.2; isplitl [H1]
    · iexact H1
    iexact Hs
  iframe

set_option maxHeartbeats 4000000 in
/-- The inline part of `SET_PROP` (from the receiver check to the end of the miss call). -/
theorem xi_wp_spMid {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} {v a w : BitVec 64} {nm : Nat}
    (hj : JSeg (compile ε.i).buf n xiSpB) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n)
    (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a) (h2 : (f .GPR)[RDX]! = w) :
    ⊢ xjCtx ε Φ -∗ □ valOk v -∗ □ valOk w -∗ □ propName nm -∗ icCell a nm -∗ shapesInv -∗
      slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * 205)) 205 -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
      joinSt ε.nj -∗
      (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + 106) ∧ (g .GPR)[RAX]! = w⌝ -∗ icCell a nm -∗ shapesInv -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * 205)) 205 -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xiSpB at hj
  have hj1 := hj.left.left
  have hj2 : JSeg (compile ε.i).buf (n + 60) xiSpHitB := by
    have := hj.left.right; rwa [show (xiIcB 0x52 0x3a 0x2a).length = 60 from rfl] at this
  have hj3 : JSeg (compile ε.i).buf (n + 102) (xjCallB H_SET_PROP) := by
    have := hj.right; rwa [show (xiIcB 0x52 0x3a 0x2a ++ xiSpHitB).length = 102 from rfl] at this
  have hW : 205 + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
  iintro #Hx #Hv #Hw #Hpn Hi HS Hl Hra HW HJ K
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨-, hfit, -, -⟩ := hx
  ihave KK : iprop(xiMissK ε ε.msk Φ (n + 102) v a nm (fun g => (g .GPR)[RDX]! = w) ∧
      xiSpDoneK ε ε.msk Φ n a nm w) $$ [HS Hl Hra HJ K]
  · isplit
    · unfold xiMissK
      iintro %g %⟨hrg, hripg, hg7, hg6, hg2⟩ Hi HW
      iapply (xo_wp_call (ε := ε) (Φ := Φ) (h := H_SET_PROP) (W := 205)
        (Q := iprop(□ valOk v ∗ □ valOk w ∗ □ propName nm ∗ icCell a nm ∗ shapesInv))
        (Q2 := fun f' => iprop(⌜(f' .GPR)[0]! = w⌝ ∗ icCell a nm ∗ shapesInv)) (by decide) hW
        (xi_sp_hspec hg7 hg6 hg2) hrg hripg hj3) $$ Hx [Hi HS] Hl Hra HW HJ
      · isplitr
        · iexact Hv
        isplitr
        · iexact Hw
        isplitr
        · iexact Hpn
        isplitl [Hi]
        · iexact Hi
        iexact HS
      iintro !> %f' %⟨hr', hrip'⟩ ⟨%h0, Hi, HS⟩ Hl Hra HW HJ
      iapply K $$ %f' %⟨hr', by rw [hrip'], h0⟩ Hi HS Hl Hra HW HJ
    · unfold xiSpDoneK
      iintro %g %hg Hi HW
      iapply K $$ %g %hg Hi HS Hl Hra HW HJ
  iapply (xi_wp_icCheck (E := ε.msk) (Φ := Φ) (M := n + 102) (A := fun g => (g .GPR)[RDX]! = w)
    (hA := fun f g hfg h => (hfg RDX (by decide) (by decide)).trans h) (hAf := h2)
    hj1 hfit hr hrip h7 h6
    (by rw [show jpc ε.B (n + 102) = jpc ε.B (n + 20) + BitVec.ofNat 64 82 by rw [jpc_add]]; exact congrArg _ (by decide))
    (by rw [show jpc ε.B (n + 102) = jpc ε.B (n + 44) + BitVec.ofNat 64 58 by rw [jpc_add]]; exact congrArg _ (by decide))
    (by rw [show jpc ε.B (n + 102) = jpc ε.B (n + 60) + BitVec.ofNat 64 42 by rw [jpc_add]]; exact congrArg _ (by decide))) $$ Hc Hv Hi HW
  isplit
  · icases KK with ⟨KK, -⟩; iexact KK
  · icases KK with ⟨-, KK⟩
    iapply (xi_wp_spHit hj2 hfit) $$ Hc Hw KK


set_option maxHeartbeats 8000000 in
spec_holds xwp_SET_PROP := by
  rw [xi_ex_SP hop] at hc ⊢
  have e1 : (((st ++ [o, w]).length : Nat) : Int) - 2 = ((st.length : Nat) : Int) := by simp
  have e2 : (((st ++ [o, w]).length : Nat) : Int) - 1 = ((st.length + 1 : Nat) : Int) := by simp; omega
  rw [e1, e2, Int.toNat_natCast] at hc ⊢
  generalize htw : s.stype.getD (st.length + 1) 0 = tw at hc ⊢
  iintro #Hx HKF #Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  ihave #Ho := xi_ctx_obj $$ Hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hics : ε.i.ics = ε.fi.icsP := hin.2.2.2.2.2.1
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave ⟨%hic, -, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨-, -, hicB⟩ := hic
  have hk := hicB pc (by rw [← hfc]; exact hd) (Or.inr (by rw [← hfc]; exact hop))
  generalize hkk : ε.fi.fc.u16 (pc + 1) = k at hk
  have hA : BitVec.ofInt 64 (icAddr ε.i pc) = vbIcAddr ε.fi k := by
    unfold icAddr; rw [BitVec.ofInt_toInt, hics, hfc, hkk]; rfl
  ihave #Hpn := (BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk)) $$ Hns
  have VO : xjRes ε Φ ls (st ++ [o, w]) ⊢ □ valOk o ∗ xjRes ε Φ ls (st ++ [o, w]) := by
    have := xb_res_val (ε := ε) (Φ := Φ) (ls := ls) (st := st ++ [o, w]) (k := st.length) (by simp)
    have ev : (st ++ [o, w])[st.length]'(by simp) = o := by simp
    rwa [ev] at this
  have VW : xjRes ε Φ ls (st ++ [o, w]) ⊢ □ valOk w ∗ xjRes ε Φ ls (st ++ [o, w]) := by
    have := xb_res_val (ε := ε) (Φ := Φ) (ls := ls) (st := st ++ [o, w]) (k := st.length + 1) (by simp)
    have ev : (st ++ [o, w])[st.length + 1]'(by simp) = w := by simp
    rwa [ev] at this
  have TW : xtyOk s ls (st ++ [o, w]) ⊢ □ xtyV tw w := by
    have := xo_ty_stk (s := s) (ls := ls) (st := st ++ [o, w]) (k := st.length + 1) (by simp)
    have ev : (st ++ [o, w])[st.length + 1]'(by simp) = w := by simp
    rwa [ev, htw] at this
  ihave ⟨#Hv, HR⟩ := VO $$ HR
  ihave ⟨#Hw, HR⟩ := VW $$ HR
  ihave #Htw := TW $$ Hty
  -- the emitted pieces
  obtain ⟨c1, c2⟩ := XCF.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_LI _ _) fun _ =>
    XAp.bind (xap_loadStack _ _) fun _ => XAp.bind xi_ap_spMid fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  obtain ⟨bs1, he1, hne1, hst1⟩ := xi_ptr_loadStack (ε := ε) (Φ0 := Φ) (ls := ls) (st := st ++ [o, w]) (s := s)
    (A := fun _ => True) (rd := RDI) (k := (st.length : Int)) (by decide) (fun _ _ _ h => h) hls (by omega)
    (by simp) hN
  have k1 : xbTys (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = xbTys s := xtk_loadStack _ _ ε.i s
  have x1 := xap_loadStack RDI (st.length : Int) ε.i s
  have hj1 : JSeg (compile ε.i).buf s.buf.length bs1 :=
    c1.seg (by rw [he1]) (by rw [he1]) (by rw [he1]) hs.stB hne1
  generalize hs1 : (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = s1 at c2 he1 k1 x1 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hl1 : s1.buf.length = s.buf.length + bs1.length := by rw [he1]; simp
  obtain ⟨c2, c3⟩ := XCF.bind (xap_LI _ _) (fun _ => XAp.bind (xap_loadStack _ _) fun _ =>
    XAp.bind xi_ap_spMid fun _ => xap_storeStack _ _ _) c2
  rw [jexec_bind]
  have hv1 : -2 ^ 63 ≤ icAddr ε.i pc ∧ icAddr ε.i pc < 2 ^ 64 := by
    unfold icAddr
    have := @BitVec.le_toInt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1)))
    have := @BitVec.toInt_lt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1)))
    omega
  obtain ⟨bs2, he2, hne2, hst2⟩ := xi_ptr_LI_RSI (ε := ε) (s := s1) (R := xjRes ε Φ ls (st ++ [o, w]))
    (A := fun g => (g .GPR)[RDI]! = o) hv1 (fun f g hfg hA => (hfg RDI (by decide) (by decide)).trans hA)
  have k2 : xbTys (jexec (LI RSI (icAddr ε.i pc)) ε.i s1).2 = xbTys s1 := xtk_LI _ _ ε.i s1
  have x2 := xap_LI RSI (icAddr ε.i pc) ε.i s1
  have hj2 : JSeg (compile ε.i).buf s1.buf.length bs2 :=
    c2.seg (by rw [he2]) (by rw [he2]) (by rw [he2]) hs1B hne2
  generalize hs2 : (jexec (LI RSI (icAddr ε.i pc)) ε.i s1).2 = s2 at c3 he2 k2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  have hl2 : s2.buf.length = s1.buf.length + bs2.length := by rw [he2]; simp
  obtain ⟨c3, c4⟩ := XCF.bind (xap_loadStack _ _) (fun _ => XAp.bind xi_ap_spMid fun _ =>
    xap_storeStack _ _ _) c3
  rw [jexec_bind]
  obtain ⟨bs3, he3, hne3, hst3⟩ := xi_ptr_loadStack (ε := ε) (Φ0 := Φ) (ls := ls) (st := st ++ [o, w]) (s := s2)
    (A := fun g => (g .GPR)[RDI]! = o ∧ (g .GPR)[RSI]! = BitVec.ofInt 64 (icAddr ε.i pc)) (rd := RDX)
    (k := ((st.length + 1 : Nat) : Int)) (by decide)
    (XFr.and_reg (r := RSI) (p := fun x => x = _)
      (fun f g hfg hA => (hfg RDI (by decide) (by decide)).trans hA) (by decide) (by decide))
    hls (by omega) (by simp) hN
  have k3 : xbTys (jexec (loadStack RDX ((st.length + 1 : Nat) : Int)) ε.i s2).2 = xbTys s2 :=
    xtk_loadStack _ _ ε.i s2
  have x3 := xap_loadStack RDX ((st.length + 1 : Nat) : Int) ε.i s2
  have hj3 : JSeg (compile ε.i).buf s2.buf.length bs3 :=
    c3.seg (by rw [he3]) (by rw [he3]) (by rw [he3]) hs2B hne3
  generalize hs3 : (jexec (loadStack RDX ((st.length + 1 : Nat) : Int)) ε.i s2).2 = s3 at c4 he3 k3 x3 ⊢
  have hs3B : XStB s3 := x3.stB hs2B
  have hl3 : s3.buf.length = s2.buf.length + bs3.length := by rw [he3]; simp
  obtain ⟨c4, c5⟩ := XCF.bind xi_ap_spMid (fun _ => xap_storeStack _ _ _) c4
  rw [jexec_bind]
  have e4 := xi_spMid_eq ε.i s3
  have k4 : xbTys (jexec xiSpMid ε.i s3).2 = xbTys s3 := xi_tk_spMid ε.i s3
  have x4 := xi_ap_spMid ε.i s3
  have hj4 : JSeg (compile ε.i).buf s3.buf.length xiSpB :=
    c4.seg (by rw [e4]) (by rw [e4]) (by rw [e4]) hs3B (by simp [xiSpB, xiIcB])
  generalize hs4 : (jexec xiSpMid ε.i s3).2 = s4 at c5 e4 k4 x4 ⊢
  have hs4B : XStB s4 := x4.stB hs3B
  have hl4 : s4.buf.length = s3.buf.length + 106 := by
    rw [e4, List.length_append, show xiSpB.length = 106 from rfl]
  -- run it
  iapply (hst1 ε.msk Φ f s.buf.length hj1 hfit hr hrip trivial) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, -, hv1'⟩ HR
  have h71 : (f1 .GPR)[RDI]! = o := by rw [hv1']; simp
  iapply (hst2 ε.msk Φ f1 s1.buf.length hj2 hfit hr1 (by rw [hrip1, hl1]) h71) $$ Hc HR
  iintro %f2 %⟨hr2, hrip2, h72, h62⟩ HR
  iapply (hst3 ε.msk Φ f2 s2.buf.length hj3 hfit hr2 (by rw [hrip2, hl2]) ⟨h72, h62⟩) $$ Hc HR
  iintro %f3 %⟨hr3, hrip3, ⟨h73, h63⟩, hw3⟩ HR
  have h23 : (f3 .GPR)[RDX]! = w := by rw [hw3]; simp
  rw [hA] at h63
  ihave ⟨Hs, Hl, HW, HJ, HG, Hcl⟩ := xi_res_ic (W := 205) (by unfold xjW vcW vcR; omega) $$ HR
  ihave ⟨HS, HIc, HGcl⟩ := vb_globalsInv_ic $$ HG
  imod (vb_ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  iapply (xi_wp_spMid (Φ := Φ) (nm := ε.fi.ics[k]) hj4 hr3 (by rw [hrip3, hl3]) h73 h63 h23)
    $$ Hx Hv Hw Hpn Hi HS Hs Hl HW HJ
  iintro %g %⟨hrg, hripg, hg0⟩ Hi HS Hs Hl HW HJ
  imod (vb_ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
  ihave HG := HGcl $$ HS HIc
  ihave HR := Hcl $$ Hs Hl HW HJ HG
  iapply (xwp_storeStack (r := RAX) (k := (st.length : Int)) (t := tw) (by decide) (by omega)
    (by simp) hls hN c5 hs4B hfit hrg (by rw [hripg, hl4])) $$ Hc [] HR
  · imodintro; rw [hg0]; iexact Hw
  iintro %g' %⟨hrg', hripg'⟩ HR
  have hst' : (jexec (storeStack RAX (st.length : Int) tw) ε.i s4).2 = { s4 with
      buf := (jexec (storeStack RAX (st.length : Int) tw) ε.i s4).2.buf,
      stype := s4.stype.set st.length tw, ssrc := s4.ssrc.set st.length (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st ++ [o, w]) (k4.trans (k3.trans (k2.trans k1)))) $$ Hty
  ihave Hty := xo_ty_store (s' := (jexec (storeStack RAX (st.length : Int) tw) ε.i s4).2)
    (ls := ls) (st := st ++ [o, w]) (k := st.length) (t := tw) (v := (g .GPR)[RAX]!) (by simp)
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty]
  · isplitl [Hty]
    · iexact Hty
    rw [hg0]; iexact Htw
  unfold xjKF
  rw [Int.toNat_natCast]
  iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp⟩ Hty HR HVC
end

end
end SafeJIT.X86.Jit
