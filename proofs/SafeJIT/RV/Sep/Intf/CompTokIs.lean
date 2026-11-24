import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompTok
import SafeJIT.Sep.Model.CompTokIs

/-! The interface of `SafeJIT.Sep.CompTokIs`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `tok_is(t, s)`: only reads the token, its source and `s`; the answer is unconstrained. -/
spec_theorem tok_is_spec (x f : Nat → BitVec 64) {src : Addr} {bs : List Byte} {t : Tok} {p : Perm}
    {s : List Byte} (hp : p.r = true) (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 32 ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&tok_is#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
