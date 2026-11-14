import SafeJIT.Holds
import SafeJIT.Sep.CompFs

/-! The interface of `SafeJIT.Sep.CompFD`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `function_declaration(c)` (`400031f8`)

Entered by a tail call from `statement_inner` after `function`; `FD` is `STI` at `400031f8`.
The frame is `24864` bytes: `sp + 8` a spill slot, `sp + 16` a token, `sp + 72` the new
`FnState` (`3089` words), and the nine saved registers at the top. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

omit HG in
theorem fd_s1 {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  iintro H; iapply slots_succ.2; isplitl [H]
  · iexists _; iexact H
  · iempintro
omit HG in
theorem fd_s1e {a : Addr} : slots a 1 ⊢ ∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w := by
  iintro H; ihave ⟨H, -⟩ := slots_succ.1 $$ H; iexact H
section fd0
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb))
include hE

end fd0

section fd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} {ls : List Loc} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  (htb : tb ≠ 0)
include hE hn htb

end fd

section fd1
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} {ls : List Loc} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

/-- `function_declaration(c)` (`400031f8`), tail-called by `statement_inner` with its
precondition. -/
spec_theorem fd_spec (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗
      WP (AExpr.run ⟨&function_declaration#64, x, f⟩) {{ Φ }}

end fd1

end SafeJIT.Sep
