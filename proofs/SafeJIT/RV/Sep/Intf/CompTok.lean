import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompLexD
import SafeJIT.Sep.Model.CompTok

/-! The interface of `SafeJIT.Sep.CompTok`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem exF_img : (postText.drop 384).take (exF.length + 1) = exF ++ [0] := by
  decide +kernel
/-- The continuation of `accept(c, s)`/`expect(c, s)`. -/
abbrev tkK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗
    cpVarsF fa -∗ cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
section tok
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1616 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

/-- `accept(c, s)` (`400013bc`): if `cur` is the punctuator/identifier `s`, advance. -/
spec_theorem accept_spec {p : Perm} {s : List Byte} (hp : p.r = true) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tkK x f Φ fa src bs -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&accept#64, x, f⟩) {{ Φ }}

/-- `expect(c, s)` (`400014d8`): `cur` must be the punctuator/identifier `s`; advance. -/
spec_theorem expect_spec {p : Perm} {s : List Byte} (hp : p.r = true) (hs0 : x 11 ≠ 0)
    (hsl32 : s.length < 2 ^ 32) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tkK x f Φ fa src bs -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&expect#64, x, f⟩) {{ Φ }}

/-- `advance(c)` (`400009c4`, out of line): `cur = next; next = lex(c)`. -/
spec_theorem advance_spec {o : Nat} {ln : BitVec 32} {t2 : Tok} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ slots (x 2 - 1600) 200 -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗
      (∀ w g, ⌜Clobbers x w callerSaved ∧ FKeep f g⌝ -∗ slots (x 2 - 1600) 200 -∗ rtWorld -∗
        cpVarsF fa -∗ cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&advance#64, x, f⟩) {{ Φ }}

end tok

end SafeJIT.Sep
