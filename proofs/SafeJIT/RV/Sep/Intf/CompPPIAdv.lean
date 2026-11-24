import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPPI

/-! The interface of `SafeJIT.Sep.CompPPIAdv`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

/-- `40002344`: the inline `advance(c)`, up to `400023b8`. -/
spec_theorem pi_adv2344 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PIR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ tokW (x 2 - 192) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ True⌝ -∗ piLo x n -∗
        tokW (x 2 - 192) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&parse_prec_inner+0x2a4#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x230#64, v, g⟩) {{ Φ }}

/-- `40002744`: the inline `advance(c)`, up to `400027b8`. -/
spec_theorem pi_adv2744 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PIR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ tokW (x 2 - 192) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ True⌝ -∗ piLo x n -∗
        tokW (x 2 - 192) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&parse_prec_inner+0x6a4#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x630#64, v, g⟩) {{ Φ }}

/-- `4000287c`: the inline `advance(c)`, up to `400028f4`. -/
spec_theorem pi_adv287c {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PIR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ tokW (x 2 - 192) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ w 10 = x 10⌝ -∗ piLo x n -∗
        tokW (x 2 - 192) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&parse_prec_inner+0x7e8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x770#64, v, g⟩) {{ Φ }}

/-- `40002988`: the inline `advance(c)`, up to `40002a10`. -/
spec_theorem pi_adv2988 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} {b56 : BitVec 64}
    (R : PIR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ tokW (x 2 - 192) -∗
      sv (x 2 - 136) b56 -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ 
      (∀ w g', ⌜Clobbers v w (1 :: 21 :: callerSaved) ∧ FKeep g g' ∧ w 10 = x 10 ∧ w 11 = b56 ∧ w 12 = v 9 ∧ w 13 = 0 ∧
        w 21 = (0x40019000#64 : Addr)⌝ -∗ piLo x n -∗
        tokW (x 2 - 192) -∗ sv (x 2 - 136) b56 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&parse_prec_inner+0x9c8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x940#64, v, g⟩) {{ Φ }}

end pi

end SafeJIT.Sep
