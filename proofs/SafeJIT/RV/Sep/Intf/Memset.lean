import SafeJIT.Holds
import SafeJIT.RV.Sep.Tactic
import SafeJIT.RV.Prog.Spec

/-! The interface of `SafeJIT.Sep.Memset`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

spec_theorem memset_spec (x f : Nat → BitVec 64) (p : Perm) (hpr : p.r = true) (hpw : p.w = true)
    (bs : List Byte) (hlen : bs.length = (x 12).toNat) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesAt (x 10) p bs -∗
      (bytesAt (x 10) p (List.replicate bs.length ((x 11).extractLsb' 0 8)) -∗
        ∀ x', ⌜Clobbers x x' [11, 14, 15]⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memset#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
