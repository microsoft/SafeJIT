import SafeJITX86.Jit.XIcBase
import SafeJITX86.Sep.PropSetBase
import SafeJITX86.Sep.PropGetBase
import SafeJITX86.Sep.InterpPropA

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
def xiHitK (ε : XJEnv) (E : CoPset) (Φ : Byte → IP) (n : Nat) (v a : BitVec 64) (nm : Nat)
    (A : Regs → Prop) : IP :=
  iprop(∀ (g : Regs) (p sh d nx : Addr) (cap : Nat) (ns : List Nat) (vs : List (BitVec 64))
      (sl : BitVec 32) (rest : List Byte),
    ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (n + 60) ∧ (g .GPR)[RDI]! = v ∧ (g .GPR)[RSI]! = a ∧
      (g .GPR)[T0]! = p ∧ p = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ A g ∧
      vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192⌝ -∗
    ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
    ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
    □ shapeAt sh ns -∗ □ ([∗list] w ∈ vs, valOk w) -∗ (objBodyO p -∗ rtWorld) -∗
    ptsN a (.own 1) rwPerm 8 sh -∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx -∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nm) -∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl -∗
    □ icOk nm sh nx sl -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

/-- The continuation of an inline-cache miss at `M`. -/
def xiMissK (ε : XJEnv) (E : CoPset) (Φ : Byte → IP) (M : Nat) (v a : BitVec 64) (nm : Nat)
    (A : Regs → Prop) : IP :=
  iprop(∀ g : Regs, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B M ∧ (g .GPR)[RDI]! = v ∧ (g .GPR)[RSI]! = a ∧ A g⌝ -∗
    icCell a nm -∗ rtWorld -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

theorem xi_objO_unfold {p : Addr} : objBodyO p ⊢ ∃ (sh : Addr) (ns : List Nat) (vs : List (BitVec 64)),
    (∃ (cap : Nat) (d : Addr) (rest : List Byte),
      ⌜vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192⌝ ∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ mblock d (8 * cap) (wordsBytes vs ++ rest)) ∗
    shapeAt sh ns ∗ [∗list] w ∈ vs, valOk w := .rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000 in
theorem xi_wp_icCheck {ε : XJEnv} {E : CoPset} {Φ : Byte → IP} {f : Regs} {n M : Nat}
    {r1 r2 r3 : BitVec 32} {v a : BitVec 64} {nm : Nat} {A : Regs → Prop} (hA : XFr [T0, T1, RCX] A) (hAf : A f)
    (hj : JSeg (compile ε.i).buf n (xiIcB r1 r2 r3)) (hfit : x86JitFits ε.B (compile ε.i).buf.length)
    (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) (h7 : (f .GPR)[RDI]! = v) (h6 : (f .GPR)[RSI]! = a)
    (hm1 : jpc ε.B (n + 20) + r1.signExtend 64 = jpc ε.B M)
    (hm2 : jpc ε.B (n + 44) + r2.signExtend 64 = jpc ε.B M)
    (hm3 : jpc ε.B (n + 60) + r3.signExtend 64 = jpc ε.B M) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk v -∗ icCell a nm -∗ rtWorld -∗
      (xiMissK ε E Φ M v a nm A ∧ xiHitK ε E Φ n v a nm A) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1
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
end
end SafeJIT.X86.Jit
