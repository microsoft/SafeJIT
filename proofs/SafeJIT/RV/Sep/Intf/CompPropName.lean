import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompIdent
import SafeJIT.RV.Sep.Intf.PropIndex

/-! The interface of `SafeJIT.Sep.CompPropName`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The continuation of `prop_name(c)`: the interned property `i`. -/
abbrev pnK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' (i : Nat), ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = BitVec.ofNat 64 i⌝ -∗
    □ propName i -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗
    cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
section pnd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1616 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
  (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hbs hsrc

/-- `prop_name(c)` at `40000fd8`: on an identifier, its interned property index; otherwise a
syntax error. -/
spec_theorem prop_name_spec :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ pnK x f Φ fa src bs -∗
      slots (x 2 - 1616) 202 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&prop_name#64, x, f⟩) {{ Φ }}

end pnd

end SafeJIT.Sep
