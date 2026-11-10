/-
`rt_get_elem` (`40009abc`): `a[i]`.
-/
import JuicySteak.Sep.UnOp

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `rt_get_elem`'s stack: its 2-word frame above `to_number`'s. -/
def geW (nj : Nat) : Nat := tnW nj + 2

/-- The continuation of `rt_get_elem`: a valid value in `a0`. -/
abbrev geK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The state inside `rt_get_elem`'s frame. -/
abbrev geM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗ slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (tnW nj) ∗
    rtWorld ∗ joinSt nj ∗ geK x f nj Φ)

/-- Registers inside `rt_get_elem`'s frame. -/
def GE (x y : Nat → BitVec 64) : Prop := Clobbers x y (1 :: 2 :: 8 :: callerSaved) ∧ y 2 = x 2 - 16

theorem ge_open (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * geW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) ⊢
      (word8 (x 2 - 16) ∗ word8 (x 2 - 8)) ∗ slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (tnW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * geW nj)) (tnW nj) 2 (b := x 2 - 16)
    (by unfold geW at hsl ⊢; bv_omega)
  rw [show tnW nj + 2 = geW nj from rfl] at e
  iintro Hl
  ihave ⟨Hl, Hs⟩ := e.1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  iframe H0
  iexists _; iapply ptsN_mv (by bv_omega) $$ H1

theorem ge_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * geW nj ≤ (x 2).toNat) {c d : BitVec 64} :
    (sv (x 2 - 16) d ∗ sv (x 2 - 8) c) ∗ slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (tnW nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * geW nj)) (tnW nj) 2 (b := x 2 - 16)
    (by unfold geW at hsl ⊢; bv_omega)
  rw [show tnW nj + 2 = geW nj from rfl] at e
  iintro ⟨⟨H0, H1⟩, Hl⟩
  iapply e.2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  simp only [slots]; iempintro

/-- `"TypeError: Cannot read properties of "` -/
def geErrPre : List Byte := sb "TypeError: Cannot read properties of "
/-- `" (reading '"` -/
def geErrMid : List Byte := sb " (reading '"
/-- `"')"` -/
def geErrPost : List Byte := sb "')"

/-- The format string after its first `%s`. -/
def geErrT : List Byte := geErrMid ++ 37 :: 115 :: geErrPost

/-- The format string at `4000ec98`. -/
def geErrF : List Byte := geErrPre ++ 37 :: 115 :: geErrT

omit G HG in
theorem geErr_img : (postText.drop 3108).take (geErrF.length + 1) = geErrF ++ [0] := by
  decide +kernel

omit G in
theorem geErr_fmt (a b : Addr) (args : List (BitVec 64)) (s t : List Byte) {dq dq' : DFrac} {pm pm' : Perm}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpm : pm.r = true) (hpm' : pm'.r = true) (h0 : 0 ∉ s) (h0' : 0 ∉ t) :
    FmtS geErrF (a :: b :: args) [⟨a, dq, pm, s⟩, ⟨b, dq', pm', t⟩]
      (geErrPre.length + (s.length + (geErrMid.length + (t.length + (geErrPost.length + 0))))) := by
  have hp : parseDir ((115 : Byte) :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hq : parseDir (115#8 :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hp' : parseDir (115#8 :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold geErrF
  refine FmtS.lits geErrPre (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR), ⟨b, dq', pm', t⟩] = [⟨a, dq, pm, s⟩] ++ [⟨b, dq', pm', t⟩]
    from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, hq, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  simp only [hp, hq, Dir.hasArg, Dir.isInt, Dir.nargs]
  unfold geErrT
  refine FmtS.lits geErrMid (by decide +kernel) ?_
  refine (show [(⟨b, dq', pm', t⟩ : StrR)] = [⟨b, dq', pm', t⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp', Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm']
    exact ⟨hb, fun _ => h0'⟩
  · simp only [hp', Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.lits geErrPost (by decide +kernel) (FmtS.nil _)

omit G HG in
/-- The C string at the start of a NUL-terminated byte list. -/
theorem cstr_prefix : ∀ cs : List Byte, ∃ s t : List Byte, 0 ∉ s ∧ s.length ≤ cs.length ∧
    cs ++ [0] = (s ++ [0]) ++ t
  | [] => ⟨[], [], by simp, by simp, by simp⟩
  | c :: cs => by
    by_cases hc : c = 0
    · exact ⟨[], cs ++ [0], by simp, by simp, by simp [hc]⟩
    · obtain ⟨s, t, h0, hl, he⟩ := cstr_prefix cs
      refine ⟨c :: s, t, ?_, by simp; omega, by rw [List.cons_append, he]; simp⟩
      simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, h0⟩

omit HG in
theorem bytesQ_prefix {a : Addr} {dq : DFrac} {p : Perm} (s t : List Byte) :
    bytesQ a dq p (s ++ t) ⊢ bytesQ a dq p s := by
  iintro H
  ihave ⟨H, -⟩ := (bytesQ_append _ _ a).1 $$ H
  iexact H

section ge
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * geW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40009b00`: the epilogue, returning `a0`. -/
theorem ge_ret {y g : Nat → BitVec 64} (hy : GE x y) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ □ valOk (y 10) -∗ geM x f nj Φ -∗ WP (AExpr.run ⟨&rt_get_elem+0x44#64, y, g⟩) {{ Φ }} := by
  iintro #HC #Hv ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨by subst hz; restore_clob hyA, hg⟩
  · rw [show z 10 = y 10 by subst hz; sl_simp]; iexact Hv
  iapply ge_close x nj hsl
  iframe Hl
  isplitl [H0]; · iapply ptsN_mv (by bv_omega) $$ H0
  iapply ptsN_mv (by bv_omega) $$ H1

set_option maxHeartbeats 8000000 in
/-- `40009af4`: return `undefined`. -/
theorem ge_undef {y g : Nat → BitVec 64} (hy : GE x y) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ geM x f nj Φ -∗ WP (AExpr.run ⟨&rt_get_elem+0x38#64, y, g⟩) {{ Φ }} := by
  iintro #HC HM
  ihave #Hc := rtCtx_text $$ HC
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply ge_ret hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
    $$ HC [] HM
  iapply special_valOk; subst hz; sl_simp; unfold IsSpecial ptrMask; decide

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

set_option maxHeartbeats 8000000 in
/-- `40009be0`: bounds-check the index `a1` against the array `s0`, and load the element. -/
theorem ge_arr {y g : Nat → BitVec 64} (hy : GE x y) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ □ objAt (y 8) .arr -∗ geM x f nj Φ -∗ WP (AExpr.run ⟨&rt_get_elem+0x124#64, y, g⟩) {{ Φ }} := by
  iintro #HC #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  ihave ⟨%vs, Hraw, #Hvs, Hcl⟩ := rtWorld_arr $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock d (8 * acap) (wordsBytes vs ++ rest) ⊢
    iprop(⌜d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * acap < 2 ^ 64 ∧
      (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
      mpad d (8 * acap) ∗ bytesAt d rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
  ihave %hap := (show objAt (y 8) .arr ⊢ iprop(⌜(y 8).toNat % 16 = 0 ∧ 16 ≤ (y 8).toNat ∧
    (y 8).toNat < 2 ^ 38⌝) from by unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Ha
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · arr_close
    sl_regs z hz
    iapply ge_undef hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hyA, by subst hz; sl_simp; exact hy.2⟩ hg
      $$ HC [H0 H1 Hl HW HJ K]
    ge_asm
  have hlen : vs.length < 2 ^ 28 := by omega
  have hi : (y 11).toNat < vs.length := by
    have h1 : BitVec.ofNat 32 vs.length < 0x10000000#32 := by bv_omega
    have h2 : y 11 < (BitVec.ofNat 32 vs.length).setWidth 64 := by
      generalize BitVec.ofNat 32 vs.length = w at hb h1; bv_decide
    bv_omega
  ihave ⟨Hv, Hdb⟩ := arr_elem vs rest _ d hi $$ Hdb
  ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [show y 11 <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * (y 11).toNat) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]; omega]
  sl_step Hc
  sl_step Hc
  ihave Hdb := Hdb $$ Hv
  arr_close
  sl_regs z hz
  iapply ge_ret hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hyA, by subst hz; sl_simp; exact hy.2⟩ hg
    $$ HC [] [H0 H1 Hl HW HJ K]
  · rw [show z 10 = vs[(y 11).toNat] by subst hz; sl_simp]; iexact Hvi
  ge_asm

set_option maxHeartbeats 8000000 in
/-- `40009b6c`: bounds-check the index `a1` against the string `s0`, and make a one-character string. -/
theorem ge_str {y g : Nat → BitVec 64} {cs : List Byte} (hy : GE x y) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt (y 8) (.str cs) -∗ geM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_get_elem+0xb0#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hyA := hy.1
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  ihave %hap := objAt_pure $$ Ha
  ihave %hcs := objAt_str_len $$ Ha
  ihave ⟨%dq, HW, Ht0, Hn, Hb, Hret⟩ := rtWorld_borrow_str $$ HW Ha
  sl_step Hc with Hn
  sl_step Hc
  sl_cases hb
  · ihave HW := Hret $$ Ht0 Hn Hb HW
    sl_regs z hz
    iapply ge_undef hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hyA, by subst hz; sl_simp; exact hy.2⟩ hg
      $$ HC [H0 H1 Hl HW HJ K]
    ge_asm
  have hi : (y 11).toNat < cs.length := by
    have h1 : BitVec.ofNat 32 cs.length < 0x40000000#32 := by unfold maxStrLen at hcs; bv_omega
    have h2 : y 11 < (BitVec.ofNat 32 cs.length).setWidth 64 := by
      generalize BitVec.ofNat 32 cs.length = w at hb h1; bv_decide
    bv_omega
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_split (cs ++ [0]) (y 11).toNat (y 8 + 8#64)).1 $$ Hb
  ihave ⟨Hb3, Hb4⟩ := (bytesQ_split _ 1 _).1 $$ Hb2
  rw [Nat.min_eq_left (by simp; omega)]
  ihave ⟨Hl, Hs⟩ := (slots_split_top 174 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * geW nj)) (b := x 2 - 16 - 1392)
    (by unfold geW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iterate 6 sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hzA : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by subst hz; eclobu hyA
  have hz10 : z 10 = y 8 + 8#64 + BitVec.ofNat 64 (y 11).toNat := by
    subst hz; sl_simp
    have : y 11 < &__ehdr_start#64 := by unfold maxStrLen at hcs; bv_omega
    have e : y 11 <<< 32#6 >>> 32#6 = y 11 := by bv_decide
    rw [e]; simp
  iapply str_new_specL (x := z) (LS := [y 8]) (dq := dq) (ps := rwPerm)
    (bs := List.take 1 (List.drop (y 11).toNat (cs ++ [0]))) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold geW tnW tsW at hsl; bv_omega) rfl
    (by subst hz; sl_simp; simp; omega) $$ HC HΦ [Hs] HW [Hb3] [H0 H1 Hl HJ K Ht0 Hn Hb1 Hb4 Hret]
  · rw [hz2]; iexact Hs
  · rw [hz10]; iexact Hb3
  iintro %x1 %hc #Ho Hb3 Hs HW
  ihave Hb3 := (show bytesQ (z 10) dq rwPerm (List.take 1 (List.drop (y 11).toNat (cs ++ [0]))) ⊢
    bytesQ (y 8 + 8#64 + BitVec.ofNat 64 (y 11).toNat) dq rwPerm
      (List.take 1 (List.drop (y 11).toNat (cs ++ [0]))) from by rw [hz10]) $$ Hb3
  ihave Hb2 := (bytesQ_split (List.drop (y 11).toNat (cs ++ [0])) 1
    (y 8 + 8#64 + BitVec.ofNat 64 (y 11).toNat)).2 $$ [Hb3 Hb4]
  · iframe
  have hmin : min (y 11).toNat (cs ++ [0]).length = (y 11).toNat := Nat.min_eq_left (by simp; omega)
  ihave Hb := (bytesQ_split (dq := dq) (p := rwPerm) (cs ++ [0]) (y 11).toNat (y 8 + 8#64)).2 $$ [Hb1 Hb2]
  · simp only [hmin]; iframe
  ihave HW := Hret $$ Ht0 Hn Hb HW
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hzA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc 2 (by decide)]; exact hz2
  have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
  iterate 4 sl_step Hc
  sl_regs v hv
  ihave Hl := (slots_split_top 174 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * geW nj)) (b := x 2 - 16 - 1392)
    (by unfold geW tnW tsW at hsl ⊢; bv_omega)).2 $$ [Hl Hs]
  · iframe Hl; rw [hz2]; iexact Hs
  iapply ge_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hx1A, by subst hv; sl_simp; exact hx12⟩ hg
    $$ HC [] [H0 H1 Hl HW HJ K]
  · rw [show v 10 = objTag ||| x1 10 by subst hv; sl_simp; unfold objTag; bv_decide]
    iapply objAt_valOk $$ Ho
  ge_asm

/-- `FKeep` across `to_number` (`hf1`) and updates of `fa0`/`fa4`/`fa5`. -/
local macro "ge_fk" : tactic => `(tactic|
  repeat' (first | (apply FAgS.fkeep; assumption) | refine FKeep.updk ?_ _ (by decide) _))

set_option hygiene false in
/-- Return `undefined` from after `to_number`. -/
local macro "ge_un" : tactic => `(tactic| (
  sl_regs v hv
  sl_fregs gv hgv
  iapply ge_undef hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hx1A, by subst hv; sl_simp; exact hx12⟩
    (hg.trans (by subst hgv; ge_fk)) $$ HC [H0 H1 Hl HW HJ K]
  ge_asm))

set_option maxHeartbeats 16000000 in
/-- `40009bac`/`40009b38`: a non-`int32` index: `to_number`, then the range and integrality checks. -/
theorem ge_num {y g : Nat → BitVec 64} {pc q : Addr} {R : IP} (hnj : nj ≤ 1000) (hy : GE x y) (hg : FKeep f g)
    (h11 : y 11 = x 11)
    (hpc : (pc = &rt_get_elem+0xf0#64 ∧ q = &rt_get_elem+0x124#64) ∨ (pc = &rt_get_elem+0x7c#64 ∧ q = &rt_get_elem+0xb0#64))
    (NEXT : ∀ y' g', GE x y' → FKeep f g' → y' 8 = y 8 →
      ⊢ □ R -∗ geM x f nj Φ -∗ WP (AExpr.run ⟨q, y', g'⟩) {{ Φ }}) :
    ⊢ □ R -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ geM x f nj Φ -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HR #HC #HΦ #Hi ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  ihave ⟨%wa, #Hna⟩ := numRo_at &sdata+0x58#64 (by simp) $$ HN
  have hyA := hy.1
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have := tsW_ge nj
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
    have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
    have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
    have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h11
    have hz8 : z 8 = y 8 := by subst hz; sl_simp
    have hzA : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by subst hz; eclobu hyA
    iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
      (by rw [hz2]; unfold geW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 K]
    · rw [hz10]; iexact Hi
    · iapply slots_mv (by rw [hz2]; unfold geW; bv_omega) $$ Hl
    iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
    sl_ret hz
    have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
    have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
    have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
    have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
    have hx18 : x1 8 = y 8 := by rw [hc1 8 (by decide)]; exact hz8
    ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * geW nj)) (by rw [hz2]; unfold geW; bv_omega) $$ Hl
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases b1
    · ge_un
    sl_step Hc with Hna
    sl_step Hc
    sl_step Hc
    sl_cases b2
    · ge_un
    iterate 4 sl_step Hc
    sl_step Hc
    sl_cases b3
    · ge_un
    sl_regs v hv
    sl_fregs gv hgv
    iapply NEXT v gv ⟨by subst hv; eclobu hx1A, by subst hv; sl_simp; exact hx12⟩
      (hg.trans (by subst hgv; ge_fk)) (by subst hv; sl_simp; exact hx18) $$ HR [H0 H1 Hl HW HJ K]
    ge_asm

set_option maxHeartbeats 16000000 in
/-- `40009c18`: `null[i]` or `undefined[i]`: a `TypeError` naming the key. Never returns. -/
theorem ge_err {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : GE x y) (h8 : y 8 = x 10) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ geM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_get_elem+0x15c#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hi ⟨-, -, Hl, HW, HJ, -⟩
  ihave #Hc := rtCtx_text $$ HC
  have hyA := hy.1
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have := tsW_ge nj
  rw [show tnW nj = 6 + tsW nj by unfold tnW; omega]
  ihave ⟨-, Hl⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * geW nj))
    (b := x 2 - 16 - BitVec.ofNat 64 (8 * tsW nj)) 6 (tsW nj)
    (by unfold geW tnW at hsl ⊢; bv_omega)).1 $$ Hl
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h11
  have hz8 : z 8 = x 10 := by subst hz; sl_simp; exact h8
  iapply to_string_spec nj hnj z g Φ hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold geW tnW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ
  · rw [hz10]; iexact Hi
  · rw [hz2]; iexact Hl
  iintro %x1 %f1 %cs %⟨hc1, hf1⟩ #Hs Hl HW -
  sl_ret hz
  have hx10 : x1 0 = 0 := by rw [hc1 0 (by decide)]; exact hz0
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
  have hx13 : x1 3 = gpAddr := by rw [hc1 3 (by decide)]; exact hz3
  have hx18 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; exact hz8
  iterate 4 sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact hx10
  have hw10 : w 10 = x 10 := by subst hw; sl_simp; exact hx18
  have hwc : Clobbers x1 w (1 :: 8 :: callerSaved) := by subst hw; eclobu (fun _ _ => rfl)
  iapply type_name_spec (x := w) hw0 $$ HC [] HW
  · rw [hw10]; iexact Ha
  iintro %x2 %hc2 #HT HW
  sl_ret hw
  have hy20 : x2 0 = 0 := by rw [hc2 0 (by decide)]; exact hw0
  have hy22 : x2 2 = x 2 - 16 := by rw [hc2 2 (by decide), hwc 2 (by decide)]; exact hx12
  have hy23 : x2 3 = gpAddr := by rw [hc2 3 (by decide), hwc 3 (by decide)]; exact hx13
  have hy28 : x2 8 = x1 10 := by rw [hc2 8 (by decide)]; subst hw; sl_simp
  iterate 5 sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact hy20
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact hy23
  have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hy22
  have hv10 : v 10 = &_etext#64 + BitVec.ofNat 64 3108 := by subst hv; sl_simp
  have hv11 : v 11 = x2 10 := by subst hv; sl_simp
  have hv12 : v 12 = x1 10 + 8#64 := by subst hv; sl_simp; rw [hy28]
  ihave ⟨%s, %⟨ha, -, hsl'⟩, %h0s, HT⟩ := (show tyName pm (x2 10) ⊢ iprop(∃ s, ⌜x2 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x2 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  ihave %hp := objAt_pure $$ Hs
  ihave %hcs := objAt_str_len $$ Hs
  ihave ⟨%dq, HW, -, -, HB, -⟩ := rtWorld_borrow_str $$ HW Hs
  obtain ⟨k, t, h0k, hkl, hk⟩ := cstr_prefix cs
  rw [hk]
  ihave HB := bytesQ_prefix _ _ $$ HB
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave HM := roImg_str (pm := pm) 3108 _ geErr_img (by decide) $$ HI
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := (show rtWorldL [x1 10] ⊢ iprop(∃ os, osIs os ∗
    stdStreams os ∗ errno ∗ allocInv ∗ heapL [x1 10] ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  rw [hz2]
  ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold tsW; omega) (k := tsW nj)
    (a := x 2 - 16 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 16 - 1360)
    (by unfold geW tnW at hsl; unfold tsW at hsl ⊢; bv_omega)).1 $$ Hl
  have hne : x1 10 + 8#64 ≠ 0 := by bv_omega
  iapply js_error_spec (x := v) (ss := [⟨v 11, .discard, pm, s⟩, ⟨v 12, dq, rwPerm, k⟩]) (fs := geErrF)
    hv0 hv3 (by rw [hv2]; bv_omega) (by rw [hv2]; unfold geW tnW tsW at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    ⟨_, geErr_fmt _ _ _ s k (by rw [hv11]; exact ha) (by rw [hv12]; exact hne) hpm rfl h0s h0k, by
      unfold maxStrLen at hcs; simp only [geErrPre, geErrMid, geErrPost, sb]; simp; omega⟩
    $$ Hc HF HR [Hl] Hos HS [HM] [HT HB] Hbn Hd HΦ
  · rw [hv2]; iexact Hl
  · rw [hv10]; iexact HM
  · simp only [strsAt]; rw [hv11, hv12]
    isplitl [HT]; · iexact HT
    isplitl [HB]; · iexact HB
    iempintro

end ge

/-- Resolve a branch on constants. -/
macro "ge_if" : tactic => `(tactic| first | rw [if_pos (by decide)] | rw [if_neg (by decide)])

set_option hygiene false in
/-- Name the registers `y` inside the object branch: `GE x y`, `s0` the object. -/
macro "ge_regs" : tactic => `(tactic| (
  sl_regs y hy
  have hyG : GE x y := ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; bv_omega⟩
  have hy8 : y 8 = x 10 &&& ptrMask := by subst hy; sl_simp))

set_option maxHeartbeats 16000000 in
/-- `rt_get_elem(a, i)` (`40009abc`): for valid values `a` and `i`, return a valid value (or exit). -/
theorem rt_get_elem_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * geW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * geW nj)) (geW nj) -∗ rtWorld -∗ joinSt nj -∗ geK x f nj Φ -∗
      WP (AExpr.run ⟨&rt_get_elem#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hi Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨⟨⟨%w0, H0⟩, ⟨%w1, H1⟩⟩, Hl⟩ := ge_open x nj hsl $$ Hl
  have hg : FKeep f f := fun _ _ => rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H1
  iterate 4 sl_step Hc
  sl_cases ho
  · iterate 2 sl_step Hc
    ihave Hv' := (show valOk (x 10) ⊢ iprop(⌜IsNum (x 10)⌝ ∨ ⌜IsSpecial (x 10)⌝ ∨
      ∃ k, ⌜x 10 >>> 48 = 0xFFFC#64⌝ ∗ objAt (x 10 &&& ptrMask) k) from .rfl) $$ Ha
    icases Hv' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    have t5 : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
    ihave %hp := objAt_pure $$ Ho
    ihave ⟨%dqT, Ht, HretT⟩ := rtWorld_ty $$ HW Ho
    rw [t5]
    cases k <;> simp only [Kind.code]
    · -- a string
      rename_i cs
      sl_step Hc with Ht
      ihave HW := HretT $$ Ht
      sl_step Hc
      sl_step Hc
      ge_if
      sl_step Hc
      ge_if
      iterate 4 sl_step Hc
      sl_cases hi
      · sl_step Hc
        sl_step Hc
        sl_cases hs
        · ge_regs
          iapply ge_str hx0 hgp hsp hsl hyG hg $$ HC HΦ [] [H0 H1 Hl HW HJ K]
          · rw [hy8]; iexact Ho
          ge_asm
        · sl_step Hc
          ge_regs
          iapply ge_undef hx0 hgp hsp hsl hyG hg $$ HC [H0 H1 Hl HW HJ K]
          ge_asm
      · ge_regs
        iapply ge_num hx0 hgp hsp hsl (R := iprop(rtCtx pm ∗ Φ 1 ∗ objAt (x 10 &&& ptrMask) (.str cs))) hnj hyG hg
          (by subst hy; sl_simp) (Or.inr ⟨rfl, rfl⟩) (fun y' g' hy' hg' h8' => by
            iintro #⟨HC, HΦ, Ho⟩ HM
            iapply ge_str hx0 hgp hsp hsl hy' hg' $$ HC HΦ [] HM
            rw [h8', hy8]; iexact Ho) $$ [] HC HΦ Hi [H0 H1 Hl HW HJ K]
        · isplitl []; · iexact HC
          isplitl []; · iexact HΦ
          iexact Ho
        ge_asm
    · -- an array
      sl_step Hc with Ht
      ihave HW := HretT $$ Ht
      sl_step Hc
      sl_step Hc
      ge_if
      iterate 4 sl_step Hc
      sl_cases hi
      · sl_step Hc
        sl_step Hc
        sl_cases hs
        · ge_regs
          iapply ge_arr hx0 hgp hsp hsl hyG hg $$ HC [] [H0 H1 Hl HW HJ K]
          · rw [hy8]; iexact Ho
          ge_asm
        · sl_step Hc
          ge_regs
          iapply ge_undef hx0 hgp hsp hsl hyG hg $$ HC [H0 H1 Hl HW HJ K]
          ge_asm
      · ge_regs
        iapply ge_num hx0 hgp hsp hsl (R := iprop(rtCtx pm ∗ objAt (x 10 &&& ptrMask) .arr)) hnj hyG hg
          (by subst hy; sl_simp) (Or.inl ⟨rfl, rfl⟩) (fun y' g' hy' hg' h8' => by
            iintro #⟨HC, Ho⟩ HM
            iapply ge_arr hx0 hgp hsp hsl hy' hg' $$ HC [] HM
            rw [h8', hy8]; iexact Ho) $$ [] HC HΦ Hi [H0 H1 Hl HW HJ K]
        · isplitl []; · iexact HC
          iexact Ho
        ge_asm
    all_goals
      sl_step Hc with Ht
      ihave HW := HretT $$ Ht
      sl_step Hc
      sl_step Hc
      ge_if
      sl_step Hc
      ge_if
      ge_regs
      iapply ge_undef hx0 hgp hsp hsl hyG hg $$ HC [H0 H1 Hl HW HJ K]
      ge_asm
  · iterate 6 sl_step Hc
    sl_cases hn
    · sl_regs y hy
      iapply ge_err hx0 hgp hsp hsl (y := y) hnj ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; bv_omega⟩
        (by subst hy; sl_simp) (by subst hy; sl_simp) $$ HC HΦ Ha Hi [H0 H1 Hl HW HJ K]
      ge_asm
    · sl_regs y hy
      iapply ge_undef hx0 hgp hsp hsl (y := y) ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; bv_omega⟩ hg
        $$ HC [H0 H1 Hl HW HJ K]
      ge_asm

end JuicySteak.Sep
