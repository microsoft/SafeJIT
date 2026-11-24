import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompStmtA
import SafeJIT.Sep.Model.CompStmtB

/-! The interface of `SafeJIT.Sep.CompStmtB`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `statement_inner`: pure lemmas and the saved-register state -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## The state with `s2`–`s4` saved -/

/-- The registers once `s2`, `s3`, `s4` are saved. -/
def SR3 (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ v 2 = x 2 - 416 ∧ v 8 = x 10
omit G HG in
theorem SR3.cs {x v w : Nat → BitVec 64} (h : SR3 x v) (hc : Clobbers v w callerSaved) : SR3 x w :=
  ⟨h.1.trans (hc.mono fun j hj => by simp [hj]), (hc 2 (by decide)).trans h.2.1,
    (hc 8 (by decide)).trans h.2.2⟩
/-- `stB` with `s2`–`s4` saved. -/
abbrev stB3 (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ slots (x 2 - 416) 46 ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗
    cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)
omit HG in
theorem st3_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ∗ (∃ a, sv (x 2 - 48) a) ∗ (∃ a, sv (x 2 - 40) a) ∗
      (∃ a, sv (x 2 - 32) a) ⊢ slots (x 2 - 416) 49 := by
  iintro ⟨H, A, B, C⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 48) 46 3 (by bv_omega)).2
  iframe H
  simp only [slots]
  rw [show x 2 - 48 + 8 = x 2 - 40 by bv_omega, show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  iframe
omit HG in
theorem st3_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 49 ⊢ slots (x 2 - 416) 46 ∗ (∃ a, sv (x 2 - 48) a) ∗
      (∃ a, sv (x 2 - 40) a) ∗ (∃ a, sv (x 2 - 32) a) := by
  iintro H
  ihave ⟨H, H3⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 48) 46 3 (by bv_omega)).1 $$ H
  iframe H
  simp only [slots]
  rw [show x 2 - 48 + 8 = x 2 - 40 by bv_omega, show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  ihave ⟨A, B, C, -⟩ := H3
  iframe
omit HG in
theorem st46_err {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ⊢ slots (x 2 - 416) 39 ∗ slots (x 2 - 104) 7 :=
  (slots_split (a := x 2 - 416) (b := x 2 - 104) 39 7 (by bv_omega)).1
section st3
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `400038e8`, `40004030`, `40004138`: spill `s5`–`s11` and call `syntax_error`. -/
spec_theorem st_err {y g : Nat → BitVec 64} (pc : BitVec 64) (j : Nat) (str : List Byte)
    (hc : (pc = &statement_inner+0x3c8#64 ∧ j = 372 ∧ str = cMsg "nesting too deep") ∨
      (pc = &statement_inner+0xb10#64 ∧ j = 916 ∧ str = cMsg "break outside loop") ∨
      (pc = &statement_inner+0xc18#64 ∧ j = 956 ∧ str = cMsg "continue outside loop"))
    (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ stLo x n tb -∗ rtWorld -∗ slots (x 2 - 104) 7 -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }}

end st3

section ap
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

end ap

section br
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `40004160`: an expression statement `parse_prec(c, 1); emit_pop(c);`. -/
spec_theorem st_dflt {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (h9 : v 9 = (0x40018000#64 : Addr))
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xc40#64, v, g⟩) {{ Φ }}

/-- `4000373c`: after `return`: an empty `return;` / `return }` pushes `undefined`. -/
spec_theorem st_373c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x21c#64, v, g⟩) {{ Φ }}

/-- `40003fc0`: `break`: a forward jump joins the innermost loop's `break` list. -/
spec_theorem st_3fc0 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xaa0#64, v, g⟩) {{ Φ }}

/-- `4000406c`: `continue`: a jump back to the innermost loop's `continue` target if it is
known, otherwise a forward jump joins its `continue` list. -/
spec_theorem st_406c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xb4c#64, v, g⟩) {{ Φ }}

end br

end SafeJIT.Sep
