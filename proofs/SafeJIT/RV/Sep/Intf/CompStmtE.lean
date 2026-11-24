import SafeJIT.Holds
import SafeJIT.Sep.BootMem
import SafeJIT.RV.Sep.Intf.Memset
import SafeJIT.RV.Sep.Intf.CompStmtC
import SafeJIT.Sep.Model.CompStmtE

/-! The interface of `SafeJIT.Sep.CompStmtE`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `statement_inner`: `loop_body` and the `while` statement -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

section lb
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

/-- `loop_body(c, loop)` (`40004178`): push the loop, compile the body at nesting `n + 1`, pop
the loop. -/
spec_theorem st_lb {lp : Addr} (hp0 : lp ≠ 0) (hp8 : lp.toNat % 8 = 0) {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} {ct : Option Nat}
    (hy10 : y 10 = x 10) (hy11 : y 11 = lp)
    (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 (⟨lp, ct, [], []⟩ :: L1)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      tlAt s tb -∗ lpAt s L1 -∗ cxX (x 10) -∗ lpS (lp) ⟨lp, ct, [], []⟩ -∗
      (∀ w g' e2 ls' l' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧
          StE e1 e2 B1 (⟨lp, ct, [], []⟩ :: L1) (l' :: L2) ∧ (l'.ct.isSome → l'.co = [])⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗ lpS (lp) l' -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&loop_body#64, y, g⟩) {{ Φ }}

end lb

/-! ## Reading a patch list -/

/-! ## The `break` patching loop of `while` -/

/-! ## The `Loop` struct of `while` in the frame -/

omit G HG in
theorem ext32_ofNat (n : Nat) : (BitVec.ofNat 64 n).extractLsb' 0 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp
section wh
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `4000395c`: `while (cond) stmt`. -/
spec_theorem st_395c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x43c#64, v, g⟩) {{ Φ }}

end wh

end SafeJIT.Sep
