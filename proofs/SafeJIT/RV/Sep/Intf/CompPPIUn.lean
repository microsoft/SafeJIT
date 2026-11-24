import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPPIScan

/-! The interface of `SafeJIT.Sep.CompPPIUn`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- `parse_prec_inner`'s frame after the prologue: `s2`-`s4`, `s7`-`s11` not yet saved. -/
abbrev piF0 (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ (∃ a, sv (x 2 - 80) a) ∗ (∃ a, sv (x 2 - 72) a) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ (∃ a, sv (x 2 - 48) a) ∗ (∃ a, sv (x 2 - 40) a) ∗
    (∃ a, sv (x 2 - 32) a) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
/-- The callee-saved registers the prologue does not save are unchanged. -/
def KeepS (x v : Nat → BitVec 64) : Prop :=
  v 18 = x 18 ∧ v 19 = x 19 ∧ v 20 = x 20 ∧ v 23 = x 23 ∧ v 24 = x 24 ∧ v 25 = x 25 ∧ v 26 = x 26 ∧
    v 27 = x 27
section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `4000229c`: set up the operator loop's registers and enter it. -/
spec_theorem pi_229c {v g : Nat → BitVec 64} {e' : Em} (R : PIR x v) (hF : FKeep f g)
    (h21 : v 21 = &puncts#64) (hok : ExprOk e e' opn 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x188#64, v, g⟩) {{ Φ }}

/-- `40002230`: `~`: the operand at precedence `13`, then the operator. -/
spec_theorem pi_tilde {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x11c#64, v, g⟩) {{ Φ }}

/-- `400026e8`: unary `+`: the operand at precedence `13`, then the operator. -/
spec_theorem pi_plus {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x5d4#64, v, g⟩) {{ Φ }}

/-- `400025f8`: `!`: the operand at precedence `13`, then the operator. -/
spec_theorem pi_bang {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x4e4#64, v, g⟩) {{ Φ }}

/-- `40002654`: unary `-`: of a number literal, the negated constant (`40002a20`); otherwise
`40002660`. -/
spec_theorem pi_minus {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x540#64, v, g⟩) {{ Φ }}

end pi

end SafeJIT.Sep
