import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompStmtE
import SafeJIT.Sep.Intf.CompStmtD

/-! The interface of `SafeJIT.Sep.CompStmtF`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `statement_inner`: the `for` statement -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## The frame with `s2`–`s11` saved -/

theorem tokAt_tokW {a src : Addr} {bs : List Byte} {t : Tok} : tokAt a src bs t ⊢ tokW a := by
  iintro H
  ihave ⟨%ht, A0, A1, A2, A3, A4, A5, -⟩ := tokAt_eq.1 $$ H
  iexists _, _, _, _, _, _; iframe
theorem cTk_own {c src : Addr} {bs : List Byte} : cTk c src bs ⊢
    (∃ a : BitVec 64, ptsN (c + 8#64) (.own 1) rwPerm 8 a) ∗
    (∃ a : BitVec 32, ptsN (c + 24#64) (.own 1) rwPerm 4 a) ∗ tokW (c + 32#64) ∗ tokW (c + 80#64) := by
  iintro H
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ H
  ihave ⟨%h, L8, L24⟩ := lxAt_eq.1 $$ HL
  isplitl [L8]; · iexists _; iexact L8
  isplitl [L24]; · iexists _; iexact L24
  isplitl [T1]; · iapply tokAt_tokW $$ T1
  iapply tokAt_tokW $$ T2
omit G HG in
theorem sext_lo32F (a : BitVec 32) : (a.signExtend 64).extractLsb' 0 32 = a := by bv_decide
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
    (h9 : v 9 = (0x40010000#64 : Addr)) (h18 : v 18 = (0x40010000#64 : Addr)) (h19 : v 19 = (0x40010000#64 : Addr))
    (h20 : v 20 = (0x40010000#64 : Addr)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x564#64, v, g⟩) {{ Φ }}

end fr

end SafeJIT.Sep
