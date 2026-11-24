import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompParse

/-! The interface of `SafeJIT.Sep.CompPPAdv`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

/-- `40001864`: the inline `advance(c)`, up to `400018e4`. -/
spec_theorem pp_adv1864 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ w 10 = x 10 ∧ w 11 = v 18⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x1d8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x158#64, v, g⟩) {{ Φ }}

/-- `40001918`: the inline `advance(c)`, up to `4000199c`. -/
spec_theorem pp_adv1918 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: 18 :: callerSaved) ∧ FKeep g g' ∧ w 10 = x 10 ∧ w 11 = v 18 ∧ w 18 = 0⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x278#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x1f4#64, v, g⟩) {{ Φ }}

/-- `40001a24`: the inline `advance(c)`, up to `40001a98`. -/
spec_theorem pp_adv1a24 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ True⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x374#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x300#64, v, g⟩) {{ Φ }}

/-- `40001ae4`: the inline `advance(c)`, up to `400019a0`. -/
spec_theorem pp_adv1ae4 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ True⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x27c#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x3c0#64, v, g⟩) {{ Φ }}

/-- `40001b5c`: the inline `advance(c)`, up to `40001bdc`. -/
spec_theorem pp_adv1b5c {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ w 10 = x 10 ∧ w 11 = v 18⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x4b8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x438#64, v, g⟩) {{ Φ }}

/-- `40001c48`: the inline `advance(c)`, up to `400017b4`. -/
spec_theorem pp_adv1c48 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: 18 :: callerSaved) ∧ FKeep g g' ∧ w 18 = 3#64⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0xa8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x524#64, v, g⟩) {{ Φ }}

/-- `40001cc4`: the inline `advance(c)`, up to `40001d40`. -/
spec_theorem pp_adv1cc4 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (h10 : v 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ w 10 = v 18 ∧ w 11 = v 21⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x61c#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x5a0#64, v, g⟩) {{ Φ }}

/-- `40001d54`: the inline `advance(c)`, up to `40001dcc`. -/
spec_theorem pp_adv1d54 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (h10 : v 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ g' 10 = g 8⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&primary_postfix+0x6a8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x630#64, v, g⟩) {{ Φ }}

/-- `40002324`: `advance(c)` (out of line), then load the locals count. -/
spec_theorem pp_adv1ffc {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} {cnt : BitVec 32}
    (R : PPR x v) (hals : s.toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗
      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 24656#64) (.own 1) rwPerm 4 cnt -∗
      (∀ w g', ⌜Clobbers v w (1 :: 21 :: callerSaved) ∧ FKeep g g' ∧ w 21 = s ∧ w 15 = cnt.signExtend 64⌝ -∗ ppLo x n -∗
        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 24656#64) (.own 1) rwPerm 4 cnt -∗
        WP (AExpr.run ⟨&primary_postfix+0x8f8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix+0x8e0#64, v, g⟩) {{ Φ }}

end pp

end SafeJIT.Sep
