import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.GetElem
import SafeJIT.Sep.Model.SetElem

/-! The interface of `SafeJIT.Sep.SetElem`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The continuation of `rt_set_elem`: it returns the stored value. -/
abbrev seK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = x 12⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- Registers inside `rt_set_elem`'s frame: `s3` holds the value. -/
def SE (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 19 = x 12
theorem se_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * seW nj ≤ (x 2).toNat) :
    (word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
        word8 (x 2 - 8)) ∗ slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) 6 (b := x 2 - 48)
    (by unfold seW at hsl ⊢; bv_omega)
  rw [show tnW nj + 6 = seW nj from rfl] at e
  iintro ⟨⟨H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩⟩, Hl⟩
  iapply e.2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  simp only [slots]; iempintro
/-- Open the heap at the array `a`, also exposing the allocator's state. -/
theorem rtWorld_arrA {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ os vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ osIs os ∗
      stdStreams os ∗ errno ∗ allocInv ∗
      (arrBody a -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists os, vs; iframe Hr Hvs Hos HS He HA
  iintro Hb Hos HS He HA
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  unfold rtWorld; iexists os; iframe
section se
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * seW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- Close the unchanged array opened by `rtWorld_arrA`. -/
local macro "se_arr_close" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs] Hos HS He HA
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists cap, d, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm))
/-- `FKeep` across `to_number` (`hf1`) and updates of `fa0`/`fa4`/`fa5`. -/
local macro "se_fk" : tactic => `(tactic|
  repeat' (first | (apply FAgS.fkeep; assumption) | refine FKeep.updk ?_ _ (by decide) _))
set_option hygiene false in
/-- Assemble `seM` from the frame pieces. -/
local macro "se_asm" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [Hl]; · iexact Hl
  isplitl [HJ]; · iexact HJ
  iexact K))
end se

set_option hygiene false in
/-- Return `s3` (the value) from `rt_set_elem` on a non-array path. -/
local macro "se_ret0" : tactic => `(tactic| (
  sl_regs z hz
  iapply K $$ %z %f [] [H0 H1 H2 H3 H4 H5 Hl] HW HJ
  · have hzc : Clobbers x z (1 :: 2 :: 8 :: 19 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
    ipureintro; refine ⟨clob_fix (clob_fix (clob_fix (clob_fix hzc (by subst hz; sl_simp))
      (by subst hz; sl_simp; try bv_omega)) (by subst hz; sl_simp)) (by subst hz; sl_simp), hg,
      by subst hz; sl_simp⟩
  iapply se_close x nj hsl
  iframe Hl
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  isplitl [H4]; · first | iexact H4 | (iexists _; iexact H4)
  first | iexact H5 | (iexists _; iexact H5)))
set_option hygiene false in
/-- Name the registers `y` inside the array branch. -/
local macro "se_regs" : tactic => `(tactic| (
  sl_regs y hy
  have hyS : SE x y := ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; try bv_omega,
    by subst hy; sl_simp⟩
  have hy8 : y 8 = x 10 &&& ptrMask := by subst hy; sl_simp))
set_option hygiene false in
/-- Assemble `seM` from the frame pieces. -/
local macro "se_asm'" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [Hl]; · iexact Hl
  isplitl [HJ]; · iexact HJ
  iexact K))
/-- `rt_set_elem(a, i, v)` (`40009c44`): for valid values, store `v` into `a[i]` if `a` is an array
(growing it as needed) and return `v` (or exit with an error). -/
spec_theorem rt_set_elem_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * seW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗ seK x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
