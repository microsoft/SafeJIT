import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompTokIs
import SafeJIT.Sep.Model.CompPatch

/-! The interface of `SafeJIT.Sep.CompPatch`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `add_patch(&v, &n, &cap, at)`. -/
spec_theorem add_patch_spec (x f : Nat → BitVec 64) {pm : Perm} {ps : List (BitVec 32)} (Φ : Byte → IP)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) (h11 : x 11 = x 10 + 8#64) (h12 : x 12 = x 10 + 12#64)
    (hn : ps.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗ plAt (x 10) ps -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
        plAt (x 10) (ps ++ [(x 13).setWidth 32]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&add_patch#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
