import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopS
import SafeJIT.RV.Sep.Intf.BinopC

/-! The interface of `SafeJIT.Sep.BinopD`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- Continue with `bo_cat`. -/
macro "bo_acat" : tactic => `(tactic| (
  ihave Hm := boM_mono (Q := fun _ => True) (fun _ _ _ _ _ ha hb => by
    exfalso; have := ha.lt; have := hb.lt; bv_decide) $$ Hm
  sl_regs v hv
  iapply bo_cat hx0 hgp hsp hsl hnj ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (by subst hv; sl_simp; exact h9) (by subst hv; sl_simp; exact h10) $$ HC HΦ Ha Hb Hm))
set_option hygiene false in
/-- Continue with `bo_arith`'s addition. -/
macro "bo_aar" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_arith hx0 hgp hsp hsl hnj ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (by subst hv; sl_simp; exact h9) (by subst hv; sl_simp; exact h10) (.inl ⟨rfl, rfl⟩) $$ HC HΦ Ha Hb Hm))
set_option hygiene false in
/-- Open `valOk (x 12)` knowing its tag is the object tag. -/
macro "bo_openb" : tactic => `(tactic| (
  ihave #Hb' := valOk_open _ $$ Hb
  icases Hb' with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  ihave %hp' := objAt_pure $$ Ho'
  ihave ⟨%dq', Ht', HretB⟩ := boM_ty $$ Hm Ho'))
/-- `400096f0`: `+` concatenates if either side is a string, an array or an object, else adds numbers. -/
spec_theorem bo_add {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11) (h12 : y 12 = x 12) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (arQ 8 (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop+0x304#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
