import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPPLoop
import SafeJIT.RV.Sep.Intf.CompObjLit

/-! The interface of `SafeJIT.Sep.CompPPId`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `primary_postfix(c)` (`40001718`): parse a primary expression with its postfix operators
and emit code for it, returning the lvalue it denotes. -/
spec_theorem pp_spec (hinv : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppK x f Φ fa src bs s e opn ls n -∗
      WP (AExpr.run ⟨&primary_postfix#64, x, f⟩) {{ Φ }}

end pp

end SafeJIT.Sep
