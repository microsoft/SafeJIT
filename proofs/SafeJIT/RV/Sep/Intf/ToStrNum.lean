import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToStr
import SafeJIT.RV.Sep.Intf.Strtod

/-! The interface of `SafeJIT.Sep.ToStrNum`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## The number path (`number_to_cstr`, inlined into `to_string`) -/

set_option hygiene false in
/-- Repack `nmM` from `HA`, `HB`, `HF` and `HR`. -/
macro "nm_pack" : tactic => `(tactic| (
  isplitl [HA HB HF]
  · isplitl [HA]; · iexact HA
    isplitl [HB]; · iexact HB
    iexact HF
  iexact HR))
omit HG in
theorem rtCtx_sdRo {pm : Perm} : rtCtx pm ⊢ sdRo pm := by
  refine rtCtx_ro.trans ?_
  unfold roImg
  refine (bytesQ_split postText 0xae8 _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left (by decide)]
  refine (bytesQ_split _ 8 _).1.trans (sep_elim_left.trans ?_)
  rw [show (postText.drop 0xae8).take 8 = [73, 110, 102, 105, 110, 105, 116, 121] by decide +kernel]
  exact .rfl
section nm
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- The number path's entry at `&to_string+0xcc` (a finite double `a0`): save `s3`–`s6` and `fs0`, then
format. -/
spec_theorem tn_5c4 {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g)
    (hfin : ¬ (y 10 &&& 9218868437227405312#64 = 9218868437227405312#64)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0xcc#64, y, g⟩) {{ Φ }}

end nm
end SafeJIT.Sep
