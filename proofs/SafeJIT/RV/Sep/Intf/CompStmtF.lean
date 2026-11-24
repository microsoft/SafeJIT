import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompStmtE
import SafeJIT.RV.Sep.Intf.CompStmtD
import SafeJIT.Sep.Model.CompStmtF

/-! The interface of `SafeJIT.Sep.CompStmtF`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `statement_inner`: the `for` statement -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## The frame with `s2`–`s11` saved -/

section fr
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `40003a84`: the `for` statement after `for`: open a scope, save `s5`–`s11`, `(`, and the
init clause. -/
spec_theorem st_3a84 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (hF : FKeep f g)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    (h9 : v 9 = (0x40018000#64 : Addr)) (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr))
    (h20 : v 20 = (0x40018000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x564#64, v, g⟩) {{ Φ }}

end fr

end SafeJIT.Sep
