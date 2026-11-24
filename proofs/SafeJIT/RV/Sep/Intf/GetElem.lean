import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.UnOp
import SafeJIT.Sep.Model.GetElem

/-! The interface of `SafeJIT.Sep.GetElem`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The continuation of `rt_get_elem`: a valid value in `a0`. -/
abbrev geK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- Registers inside `rt_get_elem`'s frame. -/
def GE (x y : Nat → BitVec 64) : Prop := Clobbers x y (1 :: 2 :: 8 :: callerSaved) ∧ y 2 = x 2 - 16
omit G HG in
theorem geErr_img : (postText.drop 3040).take (geErrF.length + 1) = geErrF ++ [0] := by
  decide +kernel
section ge
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * geW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- Assemble `geM` from the frame pieces. -/
macro "ge_asm" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K))
set_option hygiene false in
/-- Close the array `y 8` opened by `rtWorld_arr`. -/
local macro "arr_close" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb]
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm))
/-- `FKeep` across `to_number` (`hf1`) and updates of `fa0`/`fa4`/`fa5`. -/
local macro "ge_fk" : tactic => `(tactic|
  repeat' (first | (apply FAgS.fkeep; assumption) | refine FKeep.updk ?_ _ (by decide) _))
end ge

/-- Resolve a branch on constants. -/
macro "ge_if" : tactic => `(tactic| first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
set_option hygiene false in
/-- Name the registers `y` inside the object branch: `GE x y`, `s0` the object. -/
macro "ge_regs" : tactic => `(tactic| (
  sl_regs y hy
  have hyG : GE x y := ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; bv_omega⟩
  have hy8 : y 8 = x 10 &&& ptrMask := by subst hy; sl_simp))
/-- `rt_get_elem(a, i)` (`40009abc`): for valid values `a` and `i`, return a valid value (or exit). -/
spec_theorem rt_get_elem_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * geW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) -∗ rtWorld -∗ joinSt nj -∗ geK x f nj Φ -∗
      WP (AExpr.run ⟨&rt_get_elem#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
