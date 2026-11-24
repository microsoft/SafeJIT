import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.String

/-! The interface of `SafeJIT.Sep.StrEq`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strcmp(a, b)` reads the two C strings and returns `0` only if they are equal. -/
spec_theorem strcmp_eq_spec (x f : Nat → BitVec 64) (dqa dqb : DFrac) (pa pb : Perm) (hra : pa.r = true)
    (hrb : pb.r = true) (sa sb : List Byte) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
      (cstrQ (x 10) dqa pa sa -∗ cstrQ (x 11) dqb pb sb -∗
        ∀ x', ⌜Clobbers x x' cmpRegs ∧ (x' 10 = 0 → sa = sb)⌝ -∗
          WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strcmp#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
