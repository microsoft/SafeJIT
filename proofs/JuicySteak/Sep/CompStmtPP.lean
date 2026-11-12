/-
`parse_prec(c, prec)` (`40002b9c`): `enter`, `parse_prec_inner`, `leave`.
-/
import JuicySteak.Sep.CompPPIEntry

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- `parse_prec(c, prec)` with the stack of `parse_prec_inner` at nesting `n`. -/
theorem pp_wrap_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {ls : List Loc} {n prec : Nat}
    (hE : pEnv x src bs s (ppW n)) (h11 : x 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn : n ≤ 1000)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      WP (AExpr.run ⟨&parse_prec#64, x, f⟩) {{ Φ }} := by
  have PI := ppi_spec (G := G) (HG := HG)
  iintro #HC #HΦ #Hb HS HW HG HV HP HN K
  ihave #HPI := PI
  iapply pp_wrap_gen (by have := ppW_succ hn; omega) hE h11 hp hn hI $$ HPI HC HΦ Hb HS HW HG HV HP HN K

end JuicySteak.Sep
