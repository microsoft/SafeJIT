import SafeJIT.X86.Jit.XIcBase
import SafeJIT.X86.Sep.PropSetBase
import SafeJIT.X86.Sep.PropGetBase
import SafeJIT.X86.Sep.InterpPropA

set_option linter.unusedSectionVars false

/-! # x86 JIT: the inline-cache receiver check

`genIcCheck RDI RSI` (`xiIcB`): the value in RDI is a plain object whose shape is the one cached
by the inline cache in RSI (the hit, with the object's and the cache's fields opened), or one of
three branches to the miss path. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- The continuation of an inline-cache hit at offset `n + 60`: the object `p` (`= v &&& ptrMask`,
in R11) and the cache `a` opened. -/
def xiHitK (ε : XJEnv) (I : Regs → Prop) (E : CoPset) (Φ : Byte → IP) (n : Nat) (v a : BitVec 64) (nm : Nat)
    (A : Regs → Prop) : IP :=
  iprop(∀ (g : Regs) (p sh d nx : Addr) (cap : Nat) (ns : List Nat) (vs : List (BitVec 64))
      (sl : BitVec 32) (rest : List Byte),
    ⌜XRk ε I g ∧ g .RIP = jpc ε.B (n + 60) ∧ (g .GPR)[RDI]! = v ∧ (g .GPR)[RSI]! = a ∧
      (g .GPR)[T0]! = p ∧ p = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ A g ∧
      vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192⌝ -∗
    ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
    ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
    □ shapeAt sh ns -∗ □ ([∗list] w ∈ vs, valOk w) -∗ (objBodyO p -∗ rtWorld) -∗
    ptsN a (.own 1) rwPerm 8 sh -∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx -∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nm) -∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl -∗
    □ icOk nm sh nx sl -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

/-- The continuation of an inline-cache miss at `M`. -/
def xiMissK (ε : XJEnv) (I : Regs → Prop) (E : CoPset) (Φ : Byte → IP) (M : Nat) (v a : BitVec 64) (nm : Nat)
    (A : Regs → Prop) : IP :=
  iprop(∀ g : Regs, ⌜XRk ε I g ∧ g .RIP = jpc ε.B M ∧ (g .GPR)[RDI]! = v ∧ (g .GPR)[RSI]! = a ∧ A g⌝ -∗
    icCell a nm -∗ rtWorld -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

theorem xi_objO_unfold {p : Addr} : objBodyO p ⊢ ∃ (sh : Addr) (ns : List Nat) (vs : List (BitVec 64)),
    (∃ (cap : Nat) (d : Addr) (rest : List Byte),
      ⌜vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192⌝ ∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ mblock d (8 * cap) (wordsBytes vs ++ rest)) ∗
    shapeAt sh ns ∗ [∗list] w ∈ vs, valOk w := .rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000 in
theorem xi_wp_icCheck {ε : XJEnv} {I : Regs → Prop} {E : CoPset} {Φ : Byte → IP} {f : Regs} {n M : Nat}
    {r1 r2 r3 : BitVec 32} {v a : BitVec 64} {nm : Nat} {A : Regs → Prop} (hA : XFr [T0, T1, RCX] A) (hAf : A f)
    (hj : JSeg (compile ε.i).buf n (xiIcB r1 r2 r3)) (hfit : x86JitFits ε.B (compile ε.i).buf.length)
    (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B n) (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a)
    (hm1 : jpc ε.B (n + 20) + r1.signExtend 64 = jpc ε.B M)
    (hm2 : jpc ε.B (n + 44) + r2.signExtend 64 = jpc ε.B M)
    (hm3 : jpc ε.B (n + 60) + r3.signExtend 64 = jpc ε.B M) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk v -∗ icCell a nm -∗ rtWorld -∗
      (xiMissK ε I E Φ M v a nm A ∧ xiHitK ε I E Φ n v a nm A) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1.1
  replace h7 : (f .GPR)[7]! = v := h7
  replace h6 : (f .GPR)[6]! = a := h6
  simp only [xiIcB] at hj
  iintro #Hc #Hv HI HW K
  unfold xiMissK xiHitK
  xjstep Hc hj
  xjstep Hc hj
  have e2 := hgpr
  xjstep Hc hj
  xjstep Hc hj
  split at hrip
  · obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
    icases K with ⟨K, -⟩
    iapply K $$ %f %⟨hr', by rw [hrip, hm1], (F 7 (by decide) (by decide)).trans h7,
      (F 6 (by decide) (by decide)).trans h6, hA.mono (by simp) _ _ F hAf⟩ HI HW
  rename_i hb
  have hv48 : v >>> 48 = 0xFFFC#64 := by
    revert hb; simp only [gpr32, e2]; xjget; rw [h7]; generalize v = x; bv_decide
  ihave Hv' := (show valOk v ⊢ iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨
    ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k) from .rfl) $$ Hv
  icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
  · exfalso; unfold IsNum at hn; revert hv48 hn; generalize v = x; bv_decide
  · exfalso; obtain ⟨hs, -⟩ := hs; revert hv48 hs; generalize v = x; bv_decide
  xjstep Hc hj
  xjstep Hc hj
  xjstep Hc hj
  have h11 : (f .GPR)[11]! = v &&& ptrMask := by
    simp only [hgpr]; xjget; rw [h7]; unfold ptrMask; bv_decide
  obtain ⟨hr1, F1⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  have hA1 := hA.mono (by simp) _ _ F1 hAf
  clear hgpr
  ihave ⟨%dq, Hp, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4 (v &&& ptrMask)]
  xjstep Hc hj with Hp (v := k.code)
  case hea => rw [h11]; exact xo_canon huser (by simp)
  case h1 => rw [h11]; exact hdat.load4 hfit'
  case h2 => rw [h11]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4 (v &&& ptrMask)]
  ihave HW := Hret $$ Hp
  have e3 := hgpr
  xjstep Hc hj
  xjstep Hc hj
  split at hrip
  · obtain ⟨hr', F⟩ := xb_fin (rs := [T1]) hr1 hcfg hgpr (by xjfr) (by decide)
    icases K with ⟨K, -⟩
    iapply K $$ %f %⟨hr', by rw [hrip, hm2], (F 7 (by decide) (by decide)).trans ((F1 7 (by decide) (by decide)).trans h7),
      (F 6 (by decide) (by decide)).trans ((F1 6 (by decide) (by decide)).trans h6),
      hA.mono (by simp) _ _ F hA1⟩ HI HW
  rename_i hb
  have hk : k = .obj := by
    apply xi_kind_code4
    revert hb; simp only [gpr32, e3]; xjget; generalize k.code = x; bv_decide
  subst hk
  obtain ⟨hr2, F2⟩ := xb_fin (rs := [T1]) hr1 hcfg hgpr (by xjfr) (by decide)
  have hA2 := hA.mono (by simp) _ _ F2 hA1
  clear hgpr
  have g11 : (f .GPR)[11]! = v &&& ptrMask := (F2 11 (by decide) (by decide)).trans h11
  have g6 : (f .GPR)[6]! = a := (F2 6 (by decide) (by decide)).trans ((F1 6 (by decide) (by decide)).trans h6)
  have g7 : (f .GPR)[7]! = v := (F2 7 (by decide) (by decide)).trans ((F1 7 (by decide) (by decide)).trans h7)
  ihave ⟨Hb, Hcl⟩ := xi_rtWorld_objO $$ Ho HW
  ihave Hb := xi_objO_unfold $$ Hb
  icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
  rw [ptsN_eq_bytes 8 ((v &&& ptrMask) + 8#64)]
  xjstep Hc hj with Hsh (v := sh)
  case hea => rw [g11]; exact xo_canon huser (by simp)
  case h1 => rw [g11]; exact xo_ld8 hdat hfit'
  case h2 => rw [g11]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 ((v &&& ptrMask) + 8#64)]
  have e4 := hgpr
  have g6' : (f .GPR)[6]! = a := by rw [e4]; xjget; exact g6
  unfold icCell
  icases HI with ⟨%sh0, %nx0, %sl0, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  rw [ptsN_eq_bytes 8 a]
  xjstep Hc hj with Hi0 (v := sh0)
  case hea => rw [g6]; exact xo_canon huser (by simp)
  case h1 => rw [g6]; exact xo_ld8 hdat hfit'
  case h2 => rw [g6]; exact xo_rd8 hdat hfit' rfl
  rw [← ptsN_eq_bytes 8 a]
  have e5 := hgpr
  xjstep Hc hj
  xjstep Hc hj
  obtain ⟨hr3, F3⟩ := xb_fin (rs := [T1, RCX]) hr2 hcfg hgpr (by xjfr) (by decide)
  have hA3 := hA.mono (by simp) _ _ F3 hA2
  have k7 : (f .GPR)[RDI]! = v := (F3 7 (by decide) (by decide)).trans g7
  have k6 : (f .GPR)[RSI]! = a := (F3 6 (by decide) (by decide)).trans g6
  split at hrip
  · ihave Ho := objO_close hc $$ Hcap Hsh Hdp Hm Hsa Hvs
    ihave HW := Hcl $$ Ho
    icases K with ⟨K, -⟩
    iapply K $$ %f %⟨hr3, by rw [hrip, hm3], k7, k6, hA3⟩ [Hi0 Hi1 Hi2 Hi3 Hok] HW
    iexists sh0, nx0, sl0; iframe; iexact Hok
  rename_i hb
  have hsh : sh0 = sh := by
    revert hb; generalize sh0 = x; generalize sh = y; bv_decide
  subst hsh
  icases K with ⟨-, K⟩
  iapply K $$ %f %(v &&& ptrMask) %sh0 %d %nx0 %cap %ns %vs %sl0 %rest
    %⟨hr3, hrip, k7, k6, (F3 11 (by decide) (by decide)).trans g11, rfl, hv48, hA3, hc⟩
    Hcap Hsh Hdp Hm Hsa Hvs Hcl Hi0 Hi1 Hi2 Hi3 Hok

/-- **`callHelper h`** (spills and call) borrowing, through an update, resources from the JIT
code's (`hR`, e.g. lending an inline cache): `vsm2_wp_rtCallG` with an extra resource `T` and
updates when borrowing and returning. -/
theorem vsm2_wp_rtCallU {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st st2 : List (BitVec 64)} {n h W : Nat}
    {T Q : IP} {Q2 Q4 : Regs → IP} (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + (xjHelperB ε.i h).length))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + (xjHelperB ε.i h).length)) (.own 1) rwPerm (g .GPR)
          (fun f' => iprop(Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗
            joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hR : T ∗ xjResM ε Φ ls st ⊢ |==> (Q ∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗
      slots (ε.sp - 64#64) 1 ∗ rtWorld ∗ joinSt ε.nj ∗
      (∀ f', Q2 f' -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗
        rtWorld -∗ joinSt ε.nj ==∗ Q4 f' ∗ xjResM ε Φ ls st2)))
    (hr : XRegsOk ε f ls) (hls : ls.length = ε.i.fc.nlocals) (hrip : f .RIP = jpc ε.B n)
    (hs : JSeg (compile ε.i).buf n (xjHelperB ε.i h)) :
    ⊢ xjCtx ε Φ -∗ T -∗ xjRes ε Φ ls st -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ls ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + (xjHelperB ε.i h).length)⌝ -∗ Q4 f' -∗
        xjRes ε Φ ls st2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx HT R K
  have hsl := hs.left
  have hsc := hs.right
  have eL : n + (xjHelperB ε.i h).length = n + (spillB 0 (xjNl ε.i)).length + 7 := by
    simp [xjHelperB]; omega
  iapply (xwp_spill hr hls hrip hsl) $$ Hx R
  iintro %f1 %hf1 R #Hl
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hf1
  unfold xjCtx
  icases Hx with ⟨%hc, #Hc, -, #HC, #HΦ, -⟩
  obtain ⟨hin, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  imod (hR) $$ [HT R] with ⟨HQ, Hl', Hra, HW, HJ, Hb⟩
  · isplitl [HT]
    · iexact HT
    iexact R
  have h4 : (f1 .GPR)[4]! = ε.sp - 56#64 := by rw [hg1]; exact hr.1.2.1
  have e64 : (f1 .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f1 .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) hh hsc hfit hcf1 hrip1 hpm) $$ Hc Ht Hra
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64, hg1]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl'] HW HJ [Hra]
  · rw [hg4]; iexact Hl'
  · rw [hg4, ← e64, eL]; iexact Hra
  iintro %f' %hret ⟨HQ2, Hl', HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XRegsOk ε f' ls := by
    obtain ⟨⟨-, -, h3, h5⟩, hlo⟩ := hr
    refine ⟨⟨hc', ?_, ?_, ?_⟩, hlo.agree fun r h1 h2 => hcs' r ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
    · simp [calleeSaved]; omega
  ihave HM := Hb $$ %f' HQ2 [Hl'] [Hra] HW HJ
  · rw [hg4]; iexact Hl'
  · iapply (slots_of_ptsN (w := jpc ε.B (n + (spillB 0 (xjNl ε.i)).length + 7)))
    rw [← hg4]; rw [eL] at *; iapply xj_pts_qword.2 $$ Hra
  imod HM with ⟨HQ4, HM⟩
  iapply K $$ %f' %⟨hr', hcs', by rw [hrip', eL]⟩ HQ4
  unfold xjRes
  iexists ls
  isplitl []; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitl [HM]
  · iexact HM
  · iexact Hl

end
end SafeJIT.X86.Jit
