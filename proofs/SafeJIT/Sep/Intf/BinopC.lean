import SafeJIT.Holds
import SafeJIT.Sep.Intf.BinopE
import SafeJIT.Sep.Intf.BinopA

/-! The interface of `SafeJIT.Sep.BinopC`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

theorem valOk_open (v : BitVec 64) : valOk v ⊢
    ⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨ ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k := .rfl
set_option hygiene false in
/-- At `400094c0`: close via `bo_ret` with a boolean in `a0`. -/
macro "bo_cret" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (P := isBoolV) (by subst hv; sl_simp; try simp only [hy0]
                       unfold isBoolV; decide) $$ Hc [] Hm
  iapply special_valOk; subst hv; sl_simp
  try simp only [hy0]
  unfold IsSpecial ptrMask; decide))
section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `<`, `<=`, `>`, `>=`: strings compare by `memcmp`, everything else numerically. -/
spec_theorem bo_cmp {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ isBoolV -∗
      WP (AExpr.run ⟨&rt_binop+0x48#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
