/-
The natives: `fn(args, argc)` with `argc` valid values at `args`.
-/
import JuicySteak.Sep.SetElem

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- The continuation of a native called with the values `vs` at `x 10`, using `W` stack words. -/
abbrev natK (x f : Nat → BitVec 64) (nj : Nat) (dq : DFrac) (ps : Perm) (vs : List (BitVec 64)) (W : Nat)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗
    bytesQ (x 10) dq ps (wordsBytes vs) -∗ slots (x 2 - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
    joinSt nj -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- Argument `i` of a native. -/
theorem args_elem {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (i : Nat) (a : Addr) (h : i < vs.length) :
    bytesQ a dq p (wordsBytes vs) ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ a dq p (wordsBytes vs)) := by
  have e := arr_elem (dq := dq) (p := p) vs [] i a h
  simp only [List.append_nil] at e
  exact e

/-- The length field of a live array, with the rest of the world. -/
theorem rtWorld_arrLen {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ n : Nat, ⌜n < 2 ^ 28⌝ ∗ ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
      (ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨%os, %vs, Hr, Hvs, Hos, HS, He, HA, Hcl⟩ := rtWorld_arrA $$ Ho HW
  unfold arrRaw
  icases Hr with ⟨%cap, %d, %rest, %hc, Hlen, Hr⟩
  iexists vs.length
  isplitr; · ipureintro; omega
  iframe Hlen
  iintro Hlen
  iapply Hcl $$ [Hlen Hr Hvs] Hos HS He HA
  unfold arrBody arrRaw
  iexists vs; iframe Hvs
  iexists cap, d, rest; iframe
  ipureintro; exact hc

theorem num_valOk {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact h

theorem int_valOk {v : BitVec 64} (h : v >>> 48 = 0xFFF9#64) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact Or.inr h

omit G HG in
theorem mkInt_tag (n : BitVec 32) : (BitVec.setWidth 64 n ||| 18446744073709551609#64 <<< 48#6) >>> 48 = 0xFFF9#64 := by
  bv_decide

omit G HG in
theorem mkInt_tag0 (n : BitVec 32) :
    (BitVec.setWidth 64 n ||| (0 + 18446744073709551609#64) <<< 48#6) >>> 48 = 0xFFF9#64 := by
  bv_decide

/-- `"TypeError: push: not an array"` -/
def pushMsg : List Byte := sb "TypeError: push: not an array"

omit G HG in
theorem push_img : (postText.drop 3500).take (pushMsg.length + 1) = pushMsg ++ [0] := by
  decide +kernel

/-- `nat_push`'s stack: its 2-word frame above `rt_set_elem`'s. -/
def pushW (nj : Nat) : Nat := seW nj + 2

section push
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * pushW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40009e70`: `push` on a non-array: a `TypeError`. Never returns. -/
theorem push_err {y g : Nat → BitVec 64} (hyA : Clobbers x y (1 :: 2 :: 8 :: callerSaved))
    (hy2 : y 2 = x 2 - 16) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (seW nj) -∗ rtWorld -∗
      WP (AExpr.run ⟨&nat_push+0x3c#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold seW tnW tsW; omega) (k := seW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * pushW nj)) (b := x 2 - 16 - 1360)
    (by unfold pushW seW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave HM := roImg_str (pm := pm) 3500 _ push_img (by decide) $$ HI
  iterate 3 sl_step Hc
  sl_regs v hv
  iapply js_error_lit (x := v) (fs := pushMsg) (by subst hv; sl_simp; try exact hy0)
    (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; rw [hy2]; bv_omega)
    (by subst hv; sl_simp; rw [hy2]; unfold pushW seW tnW tsW at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
  · subst hv; sl_simp; rw [hy2]; iexact Hl
  · subst hv; sl_simp; iexact HM

omit hx0 hgp hsp in
theorem push_close : slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (seW nj) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (pushW nj) := by
  iintro ⟨Hl, ⟨%w0, H0⟩, ⟨%w1, H1⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (seW nj + 2) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (pushW nj) from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * pushW nj)) (b := x 2 - 16) (seW nj) 2
    (by unfold pushW at hsl ⊢; bv_omega)).2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  simp only [slots]; iempintro

end push

set_option hygiene false in
/-- `push` on a non-array. -/
local macro "push_e" : tactic => `(tactic| (
  sl_regs y hy
  iapply push_err hx0 hgp hsp hsl (y := y) (by subst hy; eclobu (fun _ _ => rfl)) (by subst hy; sl_simp; try bv_omega)
    $$ HC HΦ Hl HW))

set_option hygiene false in
/-- `40009ea4`: call `rt_set_elem(a, len, v)`, then return the new length. -/
local macro "push_call" : tactic => `(tactic| (
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: 8 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hy2 : y 2 = x 2 - 16 := by subst hy; sl_simp; bv_omega
  have hy8 : y 8 = vs[0] &&& ptrMask := by subst hy; sl_simp
  have hy1 : y 1 = &nat_push+0x74#64 := by subst hy; sl_simp
  iapply rt_set_elem_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
    ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold pushW at hsl; bv_omega) hnj
    $$ HC HΦ [] [] [] [Hl] HW HJ [H0 H1 Hb K]
  · subst hy; sl_simp; iexact Hv0
  · iapply int_valOk; subst hy; sl_simp; exact mkInt_tag _
  · subst hy; sl_simp; iexact Hw
  · iapply slots_mv (by rw [hy2]; unfold pushW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, -⟩ Hl HW HJ
  rw [hy1, show (&nat_push+0x74#64 &&& 18446744073709551614#64) = &nat_push+0x74#64 by decide]
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
  have hx18 : x1 8 = vs[0] &&& ptrMask := by rw [hc1 8 (by decide)]; exact hy8
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * pushW nj)) (by rw [hy2]; unfold pushW; bv_omega) $$ Hl
  ihave ⟨%n', %hn', Hn, HW⟩ := rtWorld_arrLen $$ Ho HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iterate 5 sl_step Hc
  ihave HW := HW $$ Hn
  sl_regs z hz
  iapply K $$ %z %f1 [] [] [Hb] [Hl H0 H1] HW HJ
  · have hzc : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by subst hz; eclobu hx1A
    ipureintro; refine ⟨clob_fix (clob_fix (clob_fix hzc (by subst hz; sl_simp))
      (by subst hz; sl_simp; rw [hx12]; bv_omega)) (by subst hz; sl_simp), hf1⟩
  · iapply int_valOk; subst hz; sl_simp; rw [(hx1A 0 (by decide)).trans hx0]; exact mkInt_tag0 _
  · iexact Hb
  · iapply push_close hsl; iframe Hl
    isplitl [H0]; · iexists _; iexact H0
    iexists _; iexact H1))

set_option maxHeartbeats 16000000 in
/-- `nat_push(args, argc)` (`40009e34`): `args[0].push(args[1])`; returns the new length. -/
theorem nat_push_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * pushW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (pushW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (pushW nj) Φ -∗
      WP (AExpr.run ⟨&nat_push#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (pushW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * pushW nj)) (seW nj + 2) from .rfl) $$ Hl
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * pushW nj)) (b := x 2 - 16) (seW nj) 2
    (by unfold pushW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hf
  ihave H1 := ptsN_mv (b := x 2 - 8) (by bv_omega) $$ H1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h0
  · push_e
  have hl0 : 0 < vs.length := by
    rw [hn] at h0
    cases hv : vs.length with
    | zero => rw [hv] at h0; exact absurd (by decide) h0
    | succ => omega
  ihave ⟨Ha0, Hb⟩ := args_elem vs 0 (x 10) hl0 $$ Hb
  ihave Ha0 := ptsN_mv (b := x 10) (by simp) $$ Ha0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases ht
  · push_e
  ihave #Hv0 := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl0)) $$ Hvs
  ihave Hv' := (show valOk vs[0] ⊢ iprop(⌜IsNum vs[0]⌝ ∨ ⌜IsSpecial vs[0]⌝ ∨
    ∃ k, ⌜vs[0] >>> 48 = 0xFFFC#64⌝ ∗ objAt (vs[0] &&& ptrMask) k) from .rfl) $$ Hv0
  icases Hv' with (%hn' | %hs | ⟨%k, %ht', #Ho⟩)
  · exfalso; unfold IsNum at hn'; rcases hn' with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  have t5 : vs[0] <<< 16#6 >>> 16#6 = vs[0] &&& ptrMask := by unfold ptrMask; bv_decide
  ihave %hp := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
  sl_step Hc
  sl_step Hc
  rw [t5]
  sl_step Hc with Ht
  ihave HW := Hret $$ Ht
  sl_step Hc
  sl_step Hc
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  cases k <;> simp only [Kind.code]
  all_goals try (ge_if; push_e)
  ge_if
  ihave ⟨%n, %hn28, Hn, HW⟩ := rtWorld_arrLen $$ Ho HW
  sl_step Hc
  sl_step Hc
  iterate 6 sl_step Hc
  ihave HW := HW $$ Hn
  sl_step Hc
  sl_cases h1
  · ihave #Hw := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 3#64)
      (by unfold IsSpecial ptrMask; decide)
    sl_step Hc
    push_call
  have hl1 : 1 < vs.length := by
    rw [hn] at h1
    cases hv : vs.length with
    | zero => omega
    | succ m => cases m with
      | zero => rw [hv] at h1; exact absurd rfl h1
      | succ => omega
  ihave ⟨Ha1, Hb⟩ := args_elem vs 1 (x 10) hl1 $$ Hb
  ihave #Hw := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl1)) $$ Hvs
  have ha1 : (x 10 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  ihave Ha1 := ptsN_mv (b := x 10 + 8#64) (by simp) $$ Ha1
  sl_step Hc
  ihave Hb := Hb $$ [Ha1]
  · iapply ptsN_mv (by simp) $$ Ha1
  sl_step Hc
  push_call

/-- `nat_floor`'s and `nat_sqrt`'s stack: a 2-word frame above `to_number`'s. -/
def flW (nj : Nat) : Nat := tnW nj + 2

section fl
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm} {dq : DFrac} {ps : Perm}
  {vs : List (BitVec 64)}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * flW nj ≤ (x 2).toNat)

include hsl in
omit hx0 hgp hsp in
theorem fl_open : slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro Hl
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj + 2) from .rfl) $$ Hl
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16) (tnW nj) 2
    (by unfold flW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨H0, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hf
  iframe Hl H0
  iexists _; iapply ptsN_mv (by bv_omega) $$ H1

include hsl in
omit hx0 hgp hsp in
theorem fl_close : slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) := by
  iintro ⟨Hl, ⟨%w0, H0⟩, ⟨%w1, H1⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj + 2) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16) (tnW nj) 2
    (by unfold flW at hsl ⊢; bv_omega)).2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  simp only [slots]; iempintro

end fl

set_option hygiene false in
/-- `nat_fk`: `FKeep` across float-register updates. -/
local macro "nat_fk" : tactic => `(tactic|
  repeat' (first | (apply FAgS.fkeep; assumption) | assumption | exact FKeep.rfl' |
    refine FKeep.updk ?_ _ (by decide) _))

set_option hygiene false in
/-- The common tail of `nat_floor` and `nat_sqrt`: restore `ra`, pop, `mk_number`, return.
Needs `hvA : Clobbers x v (1 :: 2 :: callerSaved)`, `hv2 : v 2 = x 2 - 16`, `hgk : FKeep f g`. -/
local macro "fl_tail" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply mk_number_spec (x := w) (pm := rwPerm) (by subst hw; sl_simp; exact (hvA 0 (by decide)).trans hx0) rfl
    $$ Hc HM
  iintro %x3 %f3 %⟨hc3, hf3, hn3⟩
  rw [show w 1 = x 1 by subst hw; sl_simp]
  iapply K $$ %x3 %f3 [] [] [Hb] [Hl H0 H1] HW HJ
  · ipureintro; refine ⟨?_, hgk.trans hf3⟩
    have hwc : Clobbers x w (1 :: 2 :: callerSaved) := by subst hw; eclobu hvA
    exact clob_fix (clob_fix (hwc.trans (hc3.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      (by rw [hc3 1 (by decide)]; subst hw; sl_simp))
      (by rw [hc3 2 (by decide)]; subst hw; sl_simp; rw [hv2]; bv_omega)
  · iapply num_valOk hn3
  · iexact Hb
  · iapply fl_close hsl; iframe Hl
    isplitl [H0]; · iexact H0
    iexists _; iexact H1))

set_option hygiene false in
/-- At `to_number(arg0)` in `nat_floor`: then `floor`, `mk_number` and return. -/
local macro "fl_call" : tactic => `(tactic| (
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hy2 : y 2 = x 2 - 16 := by subst hy; sl_simp; bv_omega
  iapply to_number_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
    ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold flW at hsl; bv_omega) hnj
    $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hb K]
  · subst hy; sl_simp; iexact Hv0
  · iapply slots_mv (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hy
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * flW nj)) (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  sl_step Hc
  sl_regs u hu
  have huA : Clobbers x u (1 :: 2 :: callerSaved) := by subst hu; eclobu hx1A
  iapply floor_spec u _ Φ ((huA 0 (by decide)).trans hx0) $$ Hc [H0 H1 Hl HW HJ Hb K]
  unfold mathK
  iintro %x2 %r2 %hc2
  sl_ret hu
  have hx2A : Clobbers x x2 (1 :: 2 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
  have hx22 : x2 2 = x 2 - 16 := by rw [hc2 2 (by decide)]; subst hu; sl_simp; exact hx12
  sl_regs v hv
  sl_fregs g hg
  have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx2A
  have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx22
  have hgk : FKeep f g := by subst hg; exact (FAgS.fkeep hf1).updk 10 (by decide) r2
  fl_tail))

set_option maxHeartbeats 16000000 in
/-- `nat_floor(args, argc)` (`40009298`): `floor(to_number(args[0]))`. -/
theorem nat_floor_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * flW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (flW nj) Φ -∗
      WP (AExpr.run ⟨&nat_floor#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h0
  · ihave #Hv0 := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 3#64)
      (by unfold IsSpecial ptrMask; decide)
    iterate 4 sl_step Hc
    fl_call
  have hl0 : 0 < vs.length := by
    rw [hn] at h0
    cases hv : vs.length with
    | zero => rw [hv] at h0; exact absurd (by decide) h0
    | succ => omega
  ihave ⟨Ha0, Hb⟩ := args_elem vs 0 (x 10) hl0 $$ Hb
  ihave #Hv0 := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl0)) $$ Hvs
  ihave Ha0 := ptsN_mv (b := x 10) (by simp) $$ Ha0
  sl_step Hc
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  sl_step Hc
  fl_call

set_option hygiene false in
/-- At `to_number(arg0)` in `nat_sqrt`: then `sqrt`, `mk_number` and return. -/
local macro "sq_call" : tactic => `(tactic| (
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hy2 : y 2 = x 2 - 16 := by subst hy; sl_simp; bv_omega
  iapply to_number_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
    ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold flW at hsl; bv_omega) hnj
    $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hb K]
  · subst hy; sl_simp; iexact Hv0
  · iapply slots_mv (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hy
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * flW nj)) (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  iterate 4 sl_step Hc
  sl_step Hc
  sl_cases hneg
  · sl_step Hc
    sl_regs u hu
    have huA : Clobbers x u (1 :: 2 :: callerSaved) := by subst hu; eclobu hx1A
    iapply sqrt_spec u _ Φ ((huA 0 (by decide)).trans hx0) $$ Hc [H0 H1 Hl HW HJ Hb K]
    unfold mathK
    iintro %x2 %r2 %hc2
    sl_ret hu
    have hx2A : Clobbers x x2 (1 :: 2 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
    have hx22 : x2 2 = x 2 - 16 := by rw [hc2 2 (by decide)]; subst hu; sl_simp; exact hx12
    sl_step Hc
    sl_regs v hv
    sl_fregs g hg
    have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx2A
    have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx22
    have hgk : FKeep f g := by subst hg; nat_fk
    fl_tail
  sl_step Hc
  sl_regs v hv
  sl_fregs g hg
  have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx1A
  have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx12
  have hgk : FKeep f g := by subst hg; nat_fk
  fl_tail))

set_option maxHeartbeats 16000000 in
/-- `nat_sqrt(args, argc)` (`400092dc`): `sqrt(to_number(args[0]))`. -/
theorem nat_sqrt_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * flW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (flW nj) Φ -∗
      WP (AExpr.run ⟨&nat_sqrt#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h0
  · ihave #Hv0 := special_valOk (v := 18446744073709551613#64 <<< 49#6 + 3#64)
      (by unfold IsSpecial ptrMask; decide)
    iterate 6 sl_step Hc
    sq_call
  have hl0 : 0 < vs.length := by
    rw [hn] at h0
    cases hv : vs.length with
    | zero => rw [hv] at h0; exact absurd (by decide) h0
    | succ => omega
  ihave ⟨Ha0, Hb⟩ := args_elem vs 0 (x 10) hl0 $$ Hb
  ihave #Hv0 := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl0)) $$ Hvs
  ihave Ha0 := ptsN_mv (b := x 10) (by simp) $$ Ha0
  sl_step Hc
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  sl_step Hc
  sl_step Hc
  sq_call

/-- `"RangeError: Invalid array length"` -/
def arrLenMsg : List Byte := sb "RangeError: Invalid array length"

omit G HG in
theorem arrLen_img : (postText.drop 3220).take (arrLenMsg.length + 1) = arrLenMsg ++ [0] := by
  decide +kernel

section na
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * flW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `nat_array+0x98`: a bad array length: a `RangeError`. Never returns. -/
theorem na_err {y g : Nat → BitVec 64} (hyA : Clobbers x y (1 :: 2 :: callerSaved))
    (hy2 : y 2 = x 2 - 16) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj) -∗
      rtWorld -∗ WP (AExpr.run ⟨&nat_array+0x98#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16 - 1360)
    (by unfold flW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave HM := roImg_str (pm := pm) 3220 _ arrLen_img (by decide) $$ HI
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  iapply js_error_lit (x := v) (fs := arrLenMsg) (by subst hv; sl_simp; try exact hy0)
    (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; rw [hy2]; bv_omega)
    (by subst hv; sl_simp; rw [hy2]; unfold flW tnW tsW at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
  · subst hv; sl_simp; rw [hy2]; iexact Hl
  · subst hv; sl_simp; iexact HM

end na

set_option hygiene false in
/-- `nat_array+0x50`: `gc_add(array_new(len))`, tag it, restore `s0` and return.
Needs `hvA`, `hv2`, `hv10`, `hgk` and `H0 : ptsN (x 2 - 16) _ _ 8 (x 8)`. -/
local macro "na_new" : tactic => `(tactic| (
  have := tsW_ge nj
  ihave ⟨Hl, Hs⟩ := (slots_split_top 20 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16 - 160)
    (by unfold flW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iapply array_new_spec (x := v) (f := g) (pm := pm) ((hvA 0 (by decide)).trans hx0)
    ((hvA 3 (by decide)).trans hgp) (by rw [hv2]; bv_omega) (by rw [hv2]; unfold flW tnW tsW at hsl; bv_omega)
    hv10 $$ HC HΦ [Hs] HW
  · iapply slots_mv (by rw [hv2]) $$ Hs
  iintro %x' %hc %hp Ht Ha HB Hs HW
  sl_ret hv
  have hx'2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide), hv2]
  have hx'A : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) := hvA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave HAb : arrBody (x' 10) $$ [Ha]
  · unfold arrBody; iexists _; iframe Ha; iapply valOks_undef
  ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm 4 1#32 ⊢
    ptsN (x' 10) (.own 1) rwPerm 4 Kind.arr.code from .rfl) $$ Ht
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have GA := gc_add_spec (LS := []) (x := w) (f := g) (Φ := Φ) (k := .arr) trivial
    (by subst hw; sl_simp; try exact (hx'A 0 (by decide)).trans hx0)
    (by subst hw; sl_simp; try exact (hx'A 3 (by decide)).trans hgp)
    (by subst hw; sl_simp; try exact hp)
  subst hw
  try simp (disch := decide) only [updX_same, updX_ne] at GA
  iapply GA $$ Hc HH Ht [] [HAb] HB
  · simp only [objRest]; iempintro
  · simp only [objBody]; iexact HAb
  iintro %y' %hcy HH #Ho
  rw [clobbers_eq hcy (by decide)]
  simp only [callerSaved, List.foldl]
  sl_simp
  sl_step Hc
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [Hb] [Hl Hs H0 H1] [Hos HS He HA HH Hbn Hd Hsd] HJ
  · have hzc : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by
      intro j hj
      rw [← hx'A j hj]
      subst hz
      unfold callerSaved at hj
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := hj
      simp only [updX, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, _root_.false_and,
        if_false]
    ipureintro; refine ⟨clob_fix (clob_fix (clob_fix hzc (by subst hz; sl_simp))
      (by subst hz; sl_simp; rw [hc 2 (by decide), hv2]; bv_omega)) (by subst hz; sl_simp), hgk⟩
  · ihave Hv := objAt_valOk $$ Ho
    rw [show z 10 = objTag ||| x' 10 by
      subst hz; sl_simp; rw [(hx'A 0 (by decide)).trans hx0]; exact objTag_or0 _]
    iexact Hv
  · iexact Hb
  · iapply fl_close hsl
    isplitl [Hl Hs]
    · iapply (slots_split_top 20 (by unfold tnW tsW; omega) (k := tnW nj)
        (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16 - 160)
        (by unfold flW tnW tsW at hsl ⊢; bv_omega)).2
      iframe Hl
      iapply slots_mv (by rw [hv2]) $$ Hs
    isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
    iexists _; iexact H1
  · iapply rtWorld_open.2; iexists os; iframe))

theorem objTag_or0 (p : BitVec 64) : p ||| (0 + 18446744073709551615#64) <<< 50#6 = objTag ||| p := by
  simp only [objTag]; bv_decide

theorem na_len0 {n : Nat} (h0 : (!BitVec.slt 0 (BitVec.ofNat 64 n)) = true) (hN : n < 2 ^ 31) :
    n = 0 := by
  have h1 : BitVec.ofNat 64 n < 2147483648#64 := by bv_omega
  have : BitVec.ofNat 64 n = 0 := by revert h0 h1; generalize BitVec.ofNat 64 n = y; bv_decide
  bv_omega

theorem na_le {y : BitVec 64} (h : ¬100000000#64 < y) : y.toNat ≤ 100000000 := by bv_omega

set_option hygiene false in
/-- `nat_array+0x18`: after `to_number`: the length checks, then `array_new`. -/
local macro "na_chk" : tactic => `(tactic| (
  have hx13 : x1 3 + 18446744073709549648#64 = 1073869520#64 := by
    rw [(hx1A 3 (by decide)).trans hgp]; decide
  iterate 5 sl_step Hc
  sl_cases c1
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ Hl HW
  sl_step Hc with Hnb
  sl_step Hc
  sl_step Hc
  sl_cases c2
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ Hl HW
  iterate 3 sl_step Hc
  sl_cases c3
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ Hl HW
  iterate 3 sl_step Hc
  sl_cases c4
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ Hl HW
  sl_step Hc
  sl_regs v hv
  sl_fregs g hg
  have hx1A' : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hx1A.mono fun j hj => by
    simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h <;> simp [h]
  have hvA : Clobbers x v (1 :: 2 :: 8 :: callerSaved) := by subst hv; eclobu hx1A'
  have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx12
  have hv10 : (v 10).toNat ≤ 100000000 := by subst hv; sl_simp; exact na_le c4
  have hgk : FKeep f g := by subst hg; nat_fk
  na_new))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- `nat_array(args, argc)`: `Array(n)`, a fresh array of `n` `undefined`s. -/
theorem nat_array_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * flW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (flW nj) Φ -∗
      WP (AExpr.run ⟨&nat_array#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  ihave ⟨%wb, #Hnb⟩ := numRo_at &sdata+0x50#64 (by simp) $$ HN
  ihave ⟨Hl, ⟨%w0, H0⟩, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc
  sl_cases h0
  · have hl : vs.length = 0 := na_len0 (by rw [← hn]; exact h0) hN
    iterate 5 sl_step Hc
    sl_regs y hy
    have hyA : Clobbers x y (1 :: 2 :: 8 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
    have hy2 : y 2 = x 2 - 16 := by subst hy; sl_simp; bv_omega
    have hy8 : y 8 = x 11 := by subst hy; sl_simp
    iapply to_number_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
      ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold flW at hsl; bv_omega) hnj
      $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hb K]
    · rw [show y 10 = undefV by subst hy; sl_simp; decide]
      imodintro; iapply special_valOk; unfold IsSpecial undefV ptrMask; decide
    · iapply slots_mv (by rw [hy2]; unfold flW; bv_omega) $$ Hl
    iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
    sl_ret hy
    have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
    have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
    have hx18 : x1 8 = 0 := by rw [hc1 8 (by decide), hy8, hn, hl]; rfl
    ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * flW nj)) (by rw [hy2]; unfold flW; bv_omega) $$ Hl
    sl_step Hc
    sl_step Hc
    sl_cases c1
    rotate_left
    · exact absurd (by rw [hx18, (hx1A 0 (by decide)).trans hx0]) c1
    sl_step Hc
    sl_regs v hv
    sl_fregs g hg
    have hvA : Clobbers x v (1 :: 2 :: 8 :: callerSaved) := by subst hv; eclobu hx1A
    have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx12
    have hv10 : (v 10).toNat ≤ 100000000 := by
      subst hv; sl_simp; rw [(hx1A 0 (by decide)).trans hx0]; decide
    have hgk : FKeep f g := by subst hg; exact FAgS.fkeep hf1
    na_new
  have hl0 : 0 < vs.length := by
    rw [hn] at h0
    cases hv : vs.length with
    | zero => rw [hv] at h0; exact absurd (by decide) h0
    | succ => omega
  ihave ⟨Ha0, Hb⟩ := args_elem vs 0 (x 10) hl0 $$ Hb
  ihave #Hv0 := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl0)) $$ Hvs
  ihave Ha0 := ptsN_mv (b := x 10) (by simp) $$ Ha0
  sl_step Hc with Ha0
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  sl_step Hc
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hy2 : y 2 = x 2 - 16 := by subst hy; sl_simp; bv_omega
  iapply to_number_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
    ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold flW at hsl; bv_omega) hnj
    $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hb K]
  · subst hy; sl_simp; iexact Hv0
  · iapply slots_mv (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hy
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * flW nj)) (by rw [hy2]; unfold flW; bv_omega) $$ Hl
  na_chk


omit G HG in
theorem bytesOf_16 (w : BitVec 128) :
    bytesOf 16 w = bytesOf 8 (w.extractLsb' 0 64) ++ bytesOf 8 (w.extractLsb' 64 64) := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

omit HG in
/-- A 16-byte buffer is two 8-byte words. -/
theorem ptsN_16_split {a : Addr} {dq : DFrac} {p : Perm} (w : BitVec (8 * 16)) :
    ptsN a dq p 16 w ⊣⊢ ptsN a dq p 8 (w.extractLsb' 0 64) ∗ ptsN (a + 8) dq p 8 (w.extractLsb' 64 64) := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  rw [bytesOf_16 w]
  exact (bytesQ_append _ _ _).trans (by simp only [bytesOf_length]; exact .rfl)

omit HG in
theorem ptsN_8_8 {a : Addr} {dq : DFrac} {p : Perm} (w0 w1 : BitVec 64) :
    ptsN a dq p 8 w0 ∗ ptsN (a + 8) dq p 8 w1 ⊢ ptsN a dq p 16 (w1 ++ w0) := by
  refine .trans ?_ (ptsN_16_split (w1 ++ w0)).2
  rw [show (w1 ++ w0).extractLsb' 0 64 = w0 by bv_decide,
    show (w1 ++ w0).extractLsb' 64 64 = w1 by bv_decide]

/-- `nat_clock`'s stack: its 4-word frame. -/
def clkW : Nat := 4

set_option maxHeartbeats 4000000 in
/-- `nat_clock(args, argc)` (`400083e0`): milliseconds of `CLOCK_MONOTONIC`, a number. -/
theorem nat_clock_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * clkW ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * clkW)) clkW -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs clkW Φ -∗
      WP (AExpr.run ⟨&nat_clock#64, x, f⟩) {{ Φ }} := by
  iintro #HC Hb Hl HW HJ K
  have hsl' : 32 ≤ (x 2).toNat := hsl
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave #HN := rtCtx_num $$ HC
  ihave ⟨%c1, #Hc1⟩ := numRo_at &sdata+0x10#64 (by simp) $$ HN
  ihave ⟨%c2, #Hc2⟩ := numRo_at &sdata+0x18#64 (by simp) $$ HN
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * clkW)) clkW ⊢ slots (x 2 - 32) 4 from .rfl) $$ Hl
  ihave ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, H2, ⟨%w3, H3⟩⟩ := slots_four (x 2 - 32) $$ Hl
  ihave H3 := ptsN_mv (b := x 2 - 8) (by bv_omega) $$ H3
  ihave Hts := ptsN_8_8 w0 w1 $$ [H0 H1]
  · iframe H0; iapply ptsN_mv (by bv_omega) $$ H1
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hy2 : y 2 = x 2 - 32 := by subst hy; sl_simp; bv_omega
  ihave Hts := ptsN_mv (b := y 11) (by subst hy; sl_simp; bv_omega) $$ Hts
  iapply clock_gettime_spec y f os rwPerm _ ((hyA 0 (by decide)).trans hx0) ((hyA 3 (by decide)).trans hgp)
    rfl Φ $$ Hc Hos He Hts
  iintro %w' %x' %⟨hc, -⟩ Hts Hos He
  sl_ret hy
  have hx'A : Clobbers x x' (1 :: 2 :: callerSaved) := hyA.trans (hc.mono
    (by unfold callerSaved; decide : ∀ j ∈ [10, 12, 13, 14, 15, 17], j ∈ 1 :: 2 :: callerSaved))
  have hx'2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide), hy2]
  have hx'3 : x' 3 + 18446744073709549584#64 = 1073869456#64 := by
    rw [(hx'A 3 (by decide)).trans hgp]; decide
  have hx'3' : x' 3 + 18446744073709549592#64 = 1073869464#64 := by
    rw [(hx'A 3 (by decide)).trans hgp]; decide
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
  · iapply rtWorld_open.2; iexists os; iframe
  ihave ⟨H0, H1⟩ := (ptsN_16_split w').1 $$ Hts
  ihave H0 := ptsN_mv (b := x' 2) (by rw [hx'2, ← hy2]; subst hy; sl_simp) $$ H0
  ihave H1 := ptsN_mv (b := x' 2 + 8) (by rw [hx'2, ← hy2]; subst hy; sl_simp) $$ H1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hc1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hc2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  sl_fregs g hg
  have hgk : FKeep f g := by subst hg; nat_fk
  iapply mk_number_spec (x := w) (pm := rwPerm) (by subst hw; sl_simp; exact (hx'A 0 (by decide)).trans hx0) rfl
    $$ Hc HM
  iintro %x3 %f3 %⟨hc3, hf3, hn3⟩
  rw [show w 1 = x 1 by subst hw; sl_simp]
  iapply K $$ %x3 %f3 [] [] [Hb] [H0 H1 H2 H3] HW HJ
  · ipureintro; refine ⟨?_, hgk.trans hf3⟩
    have hwc : Clobbers x w (1 :: 2 :: callerSaved) := by subst hw; eclobu hx'A
    exact clob_fix (clob_fix (hwc.trans (hc3.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      (by rw [hc3 1 (by decide)]; subst hw; sl_simp))
      (by rw [hc3 2 (by decide)]; subst hw; sl_simp; rw [hx'2]; bv_omega)
  · iapply num_valOk hn3
  · iexact Hb
  · iapply (show slots (x 2 - 32) 4 ⊢ slots (x 2 - BitVec.ofNat 64 (8 * clkW)) clkW from .rfl)
    iapply slots_four_close
    isplitl [H0]; · iexists _; iapply ptsN_mv (by rw [hx'2]) $$ H0
    isplitl [H1]; · iexists _; iapply ptsN_mv (by rw [hx'2]) $$ H1
    iframe H2
    iexists _; iapply ptsN_mv (by bv_omega) $$ H3

/-- `stdout` out of the world, with the wand putting it back after writes. -/
theorem rtWorld_out : rtWorld ⊢ ∃ os po fo uo ao qo, osIs os ∗ ptsN &stdout#64 (.own 1) rwPerm 8 po ∗
    fileAt po fo uo ao qo ∗ ⌜OutFd os fo⌝ ∗
    (∀ os' q', ⌜SameFds os os'⌝ -∗ osIs os' -∗ ptsN &stdout#64 (.own 1) rwPerm 8 po -∗
      fileAt po fo uo ao q' -∗ rtWorld) := by
  iintro HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  iexists os, po, fo, uo, ao, qo
  iframe Hos Hpo HFo
  isplitr; · ipureintro; exact ho
  iintro %os' %q' %hs Hos Hpo HFo
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, q', qe; iframe
  ipureintro; exact ⟨ho.of_same hs, he.of_same hs, hpo, hpe⟩

/-- `rtWorld_out`, also reading the string `p`. -/
theorem rtWorld_out_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ os po fo uo ao qo dq, osIs os ∗ ptsN &stdout#64 (.own 1) rwPerm 8 po ∗
      fileAt po fo uo ao qo ∗ ⌜OutFd os fo⌝ ∗ ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (∀ os' q', ⌜SameFds os os'⌝ -∗ osIs os' -∗ ptsN &stdout#64 (.own 1) rwPerm 8 po -∗
        fileAt po fo uo ao q' -∗ ptsN p dq rwPerm 4 0 -∗
        ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗
        rtWorld) := by
  iintro HW #Ho
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨%dq, Ht, Hl, Hb, Hret⟩ := heap_str $$ HH Ho
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  iexists os, po, fo, uo, ao, qo, dq
  iframe Hos Hpo HFo Ht Hl Hb
  isplitr; · ipureintro; exact ho
  iintro %os' %q' %hs Hos Hpo HFo Ht Hl Hb
  ihave HH := Hret $$ Ht Hl Hb
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, q', qe; iframe
  ipureintro; exact ⟨ho.of_same hs, he.of_same hs, hpo, hpe⟩

/-- `nat_print`'s stack: its 6-word frame above `to_string`'s. -/
def prW (nj : Nat) : Nat := tsW nj + 6

omit G in
theorem addiw_succ {i : Nat} (h : i + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 1#64)) = BitVec.ofNat 64 (i + 1) := by
  have key : ∀ w : BitVec 64, w < 2147483647#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 1#64)) = w + 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.lt_def]; simp; omega)]; bv_omega

section pr
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm} {dq : DFrac} {ps : Perm}
  {vs : List (BitVec 64)}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * prW nj ≤ (x 2).toNat)

include hsl in
omit hx0 hgp hsp in
theorem pr_open : slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (prW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj) ∗ word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗
      word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro Hl
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (prW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj + 6) from .rfl) $$ Hl
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48) (tsW nj) 6
    (by unfold prW at hsl ⊢; bv_omega)).1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, H4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hf
  iframe H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iexists _; iapply ptsN_mv (by bv_omega) $$ H5

include hsl in
omit hx0 hgp hsp in
theorem pr_close : slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj) ∗ word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗
      word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (prW nj) := by
  iintro ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj + 6) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (prW nj) from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48) (tsW nj) 6
    (by unfold prW at hsl ⊢; bv_omega)).2
  iframe Hl
  iapply slots_succ.2; iframe H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  simp only [slots]; iempintro

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `40008ce0`: `fputc('\n', stdout)`, restore `s3`, `ra` and return `undefined`. -/
theorem pr_tail {z g : Nat → BitVec 64} (hzA : Clobbers x z (1 :: 2 :: callerSaved)) (hz2 : z 2 = x 2 - 48)
    (hgk : FKeep f g) :
    ⊢ □ rtCtx pm -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj) -∗ word8 (x 2 - 48) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ word8 (x 2 - 32) -∗ word8 (x 2 - 24) -∗ word8 (x 2 - 16) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (prW nj) Φ -∗
      WP (AExpr.run ⟨&nat_print+0x84#64, z, g⟩) {{ Φ }} := by
  iintro #HC Hb Hl H0 H1 H2 H3 H4 H5 HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  have := tsW_ge nj
  have hz3 : z 3 + 18446744073709549680#64 = &stdout+0x0#64 := by
    rw [(hzA 3 (by decide)).trans hgp]; decide
  ihave ⟨%os, %po, %fo, %uo, %ao, %qo, Hos, Hpo, HF, %ho, HWc⟩ := rtWorld_out $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: callerSaved) := by subst hy; eclobu hzA
  have hy2 : y 2 = x 2 - 48 := by subst hy; sl_simp; exact hz2
  ihave ⟨Hl, HT⟩ := (slots_split_top 18 (by unfold tsW; omega) (k := tsW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 144)
    (by unfold prW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iapply fputc_spec (fd := fo) ((hyA 0 (by decide)).trans hx0) (by rw [hy2]; bv_omega) ho $$ Hc [HT] Hos [HF]
  · iapply slots_mv (by rw [hy2]) $$ HT
  · rw [show y 11 = po by subst hy; sl_simp]; iexact HF
  iintro %os' %x' %pos' %⟨hc, hs⟩ HT Hos HF
  sl_ret hy
  have hx'A : Clobbers x x' (1 :: 2 :: callerSaved) := hyA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx'2 : x' 2 = x 2 - 48 := by rw [hc 2 (by decide), hy2]
  ihave HW := HWc $$ %os' %pos' %hs Hos Hpo [HF]
  · rw [show y 11 = po by subst hy; sl_simp]; iexact HF
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply K $$ %w %g [] [] [Hb] [Hl HT H0 H1 H2 H3 H4 H5] HW HJ
  · ipureintro; refine ⟨?_, hgk⟩
    have hx'B : Clobbers x x' (1 :: 2 :: 19 :: callerSaved) :=
      hx'A.mono fun j hj => by
        simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h <;> simp [h]
    have hwc : Clobbers x w (1 :: 2 :: 19 :: callerSaved) := by subst hw; eclobu hx'B
    exact clob_fix (clob_fix (clob_fix hwc (by subst hw; sl_simp))
      (by subst hw; sl_simp; rw [hx'2]; bv_omega)) (by subst hw; sl_simp)
  · rw [show w 10 = undefV by subst hw; sl_simp; rw [(hx'A 0 (by decide)).trans hx0]; decide]
    imodintro; iapply special_valOk; unfold IsSpecial undefV ptrMask; decide
  · iexact Hb
  · iapply pr_close hsl
    isplitl [Hl HT]
    · iapply (slots_split_top 18 (by unfold tsW; omega) (k := tsW nj)
        (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 144)
        (by unfold prW tsW at hsl ⊢; bv_omega)).2
      iframe Hl; iapply slots_mv (by rw [hy2]; try bv_omega) $$ HT
    iframe H0 H2 H3 H4
    isplitl [H1]; · iexists _; iexact H1
    iexists _; iexact H5

omit G HG in
theorem pr_cs {a b : Nat → BitVec 64} (h : Clobbers a b callerSaved) :
    Clobbers a b (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) :=
  h.mono fun _ hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))))

set_option hygiene false in
/-- `40008cb0`: `fwrite(s->chars, 1, s->len, stdout)`, `s2++`, `s1 += 8`, up to the `bne`. -/
local macro "pr_fw" : tactic => `(tactic| (
  ihave #Hc := rtCtx_text $$ HC
  have := tsW_ge nj
  have hz3 : z 3 + 18446744073709549680#64 = &stdout+0x0#64 := by
    rw [(hzA 3 (by decide)).trans hgp]; decide
  ihave ⟨%hp, %hcs⟩ := objAt_str_open $$ Ho
  ihave ⟨%os, %po, %fo, %uo, %ao, %qo, %dq0, Hos, Hpo, HF, %ho, Ht0, Hlen, Hbs, HWc⟩ := rtWorld_out_str $$ HW Ho
  ihave ⟨Hcs, Hz0⟩ := (bytesQ_append _ _ _).1 $$ Hbs
  sl_step Hc with Hpo
  sl_step Hc with Hlen
  iterate 4 sl_step Hc
  sl_regs y hy
  have hyA : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := by subst hy; eclobu hzA
  have hy2 : y 2 = x 2 - 48 := by subst hy; sl_simp; exact hz2
  ihave ⟨Hl, HT⟩ := (slots_split_top 16 (by unfold tsW; omega) (k := tsW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 128)
    (by unfold prW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iapply fwrite_spec (bs := cs) (fd := fo) (dq := dq0) (p := rwPerm) ((hyA 0 (by decide)).trans hx0)
    (by rw [hy2]; bv_omega) ho
    (by subst hy; sl_simp; rw [(hzA 0 (by decide)).trans hx0]; unfold maxStrLen at hcs; simp; omega) rfl $$ Hc [HT] Hos [HF] [Hcs]
  · iapply slots_mv (by rw [hy2]) $$ HT
  · rw [show y 13 = po by subst hy; sl_simp]; iexact HF
  · rw [show y 10 = z 8 + 8#64 by subst hy; sl_simp]; iexact Hcs
  iintro %os' %x' %pos' %⟨hc, hs⟩ HT Hos HF Hcs
  sl_ret hy
  have hx'A : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := hyA.trans (pr_cs hc)
  have hx'2 : x' 2 = x 2 - 48 := by rw [hc 2 (by decide), hy2]
  have hx'20 : x' 20 = x 11 := by rw [hc 20 (by decide)]; subst hy; sl_simp; exact hz20
  have hx'18 : x' 18 = BitVec.ofNat 64 (i + 1) := by
    rw [hc 18 (by decide)]; subst hy; sl_simp; rw [hz18]; exact addiw_succ (by omega)
  have hx'9 : x' 9 = x 10 + BitVec.ofNat 64 (8 * i) := by rw [hc 9 (by decide)]; subst hy; sl_simp; exact hz9
  have hx'8 : x' 8 = z 8 := by rw [hc 8 (by decide)]; subst hy; sl_simp
  ihave HW := HWc $$ %os' %pos' %hs Hos Hpo [HF] Ht0 Hlen [Hcs Hz0]
  · rw [show y 13 = po by subst hy; sl_simp]; iexact HF
  · iapply (bytesQ_append _ _ _).2; iframe Hz0
    rw [show y 10 = z 8 + 8#64 by subst hy; sl_simp]; iexact Hcs
  ihave Hl := (slots_split_top 16 (by unfold tsW; omega) (k := tsW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 128)
    (by unfold prW tsW at hsl ⊢; bv_omega)).2 $$ [Hl HT]
  · iframe Hl; iapply slots_mv (by rw [hy2]; try bv_omega) $$ HT
  sl_step Hc))

include hx0 hgp hsp hsl in
set_option maxHeartbeats 16000000 in
/-- The `nat_print` loop at `40008cb0`, `s0` the string of argument `i`, `k + 1` arguments left. -/
theorem pr_loop (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) (k : Nat) :
    ∀ (i : Nat) (z g : Nat → BitVec 64) (cs : List Byte), vs.length = i + k + 1 →
    Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) → z 2 = x 2 - 48 →
    z 9 = x 10 + BitVec.ofNat 64 (8 * i) → z 18 = BitVec.ofNat 64 i → z 20 = x 11 → FKeep f g →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ objAt (z 8) (.str cs) -∗
      bytesQ (x 10) dq ps (wordsBytes vs) -∗ slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (tsW nj) -∗
      ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗
      ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      rtWorld -∗ joinSt nj -∗ natK x f nj dq ps vs (prW nj) Φ -∗
      WP (AExpr.run ⟨&nat_print+0x54#64, z, g⟩) {{ Φ }} := by
  induction k with
  | zero =>
    intro i z g cs hik hzA hz2 hz9 hz18 hz20 hgk
    iintro #HC #HΦ #Hvs #Ho Hb Hl H0 H1 H2 H3 H4 H5 HW HJ K
    pr_fw
    have hne : x' 20 = x' 18 := by rw [hx'20, hx'18, hn, hik]
    sl_step Hc
    sl_cases h
    · exact absurd hne h
    sl_step Hc with H4
    sl_step Hc with H3
    sl_step Hc with H2
    sl_step Hc with H0
    sl_regs w hw
    have h1 : Clobbers x w (8 :: 9 :: 18 :: 20 :: 1 :: 2 :: callerSaved) := by
      subst hw
      eclobu (hx'A.mono fun j hj => by
        simp only [List.mem_cons] at hj ⊢
        rcases hj with h|h|h|h|h|h|h <;> simp only [h, _root_.true_or, _root_.or_true])
    have hwA : Clobbers x w (1 :: 2 :: callerSaved) :=
      clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hw; sl_simp)) (by subst hw; sl_simp))
        (by subst hw; sl_simp)) (by subst hw; sl_simp)
    have hw2 : w 2 = x 2 - 48 := by subst hw; sl_simp; exact hx'2
    iapply pr_tail hx0 hgp hsp hsl hwA hw2 hgk $$ HC Hb Hl [H0] H1 [H2] [H3] [H4] H5 HW HJ K
    all_goals (iexists _; iassumption)
  | succ k IH =>
    intro i z g cs hik hzA hz2 hz9 hz18 hz20 hgk
    iintro #HC #HΦ #Hvs #Ho Hb Hl H0 H1 H2 H3 H4 H5 HW HJ K
    pr_fw
    have hne : ¬ x' 20 = x' 18 := by
      rw [hx'20, hx'18, hn]; intro e
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    sl_step Hc
    sl_cases h
    rotate_left
    · exact absurd hne h
    have hl1 : i + 1 < vs.length := by omega
    ihave ⟨Ha, Hbk⟩ := args_elem vs (i + 1) (x 10) hl1 $$ Hb
    ihave Ha := ptsN_mv (b := x' 9 + 8#64) (by rw [hx'9]; bv_omega) $$ Ha
    have hal : (x' 9 + 8#64).toNat % 8 = 0 := by rw [hx'9]; bv_omega
    ihave #Hv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl1)) $$ Hvs
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hu0 : u 0 = 0 := by subst hu; sl_simp; exact (hx'A 0 (by decide)).trans hx0
    have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact (hx'A 3 (by decide)).trans hgp
    have hu2 : u 2 = x 2 - 48 := by subst hu; sl_simp; exact hx'2
    have hu10 : u 10 = vs[i + 1] := by subst hu; sl_simp
    have huA : Clobbers x u (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := by subst hu; eclobu hx'A
    have hu9 : u 9 = x 10 + BitVec.ofNat 64 (8 * (i + 1)) := by subst hu; sl_simp; rw [hx'9]; bv_omega
    have hu18 : u 18 = BitVec.ofNat 64 (i + 1) := by subst hu; sl_simp; exact hx'18
    have hu20 : u 20 = x 11 := by subst hu; sl_simp; exact hx'20
    iapply to_string_spec (pm := pm) nj hnj u g Φ hu0 hu3 (by rw [hu2]; bv_omega)
      (by rw [hu2]; unfold prW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ
      [Ha Hbk H0 H1 H2 H3 H4 H5 K]
    · rw [hu10]; iexact Hv
    · iapply slots_mv (by rw [hu2]; unfold prW; bv_omega) $$ Hl
    iintro %x1 %f1 %cs1 %⟨hc1, hf1⟩ #Ho1 Hl HW HJ
    sl_ret hu
    ihave Hb := Hbk $$ [Ha]
    · iapply ptsN_mv (by rw [hx'9]; bv_omega) $$ Ha
    have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := huA.trans (pr_cs hc1)
    have hx12 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide), hu2]
    have hx13 : x1 3 + 18446744073709549680#64 = &stdout+0x0#64 := by
      rw [(hx1A 3 (by decide)).trans hgp]; decide
    ihave ⟨%os, %po, %fo, %uo, %ao, %qo, Hos, Hpo, HF, %ho, HWc⟩ := rtWorld_out $$ HW
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2'
    have hy2A : Clobbers x y2 (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := by subst hy2'; eclobu hx1A
    have hy22 : y2 2 = x 2 - 48 := by subst hy2'; sl_simp; exact hx12
    ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * prW nj)) (by rw [hu2]; unfold prW; bv_omega) $$ Hl
    ihave ⟨Hl, HT⟩ := (slots_split_top 18 (by unfold tsW; omega) (k := tsW nj)
      (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 144)
      (by unfold prW tsW at hsl ⊢; bv_omega)).1 $$ Hl
    iapply fputc_spec (fd := fo) ((hy2A 0 (by decide)).trans hx0) (by rw [hy22]; bv_omega) ho $$ Hc [HT] Hos [HF]
    · iapply slots_mv (by rw [hy22]) $$ HT
    · rw [show y2 11 = po by subst hy2'; sl_simp]; iexact HF
    iintro %os' %x2 %pos' %⟨hc, hs⟩ HT Hos HF
    sl_ret hy2'
    ihave HW := HWc $$ %os' %pos' %hs Hos Hpo [HF]
    · rw [show y2 11 = po by subst hy2'; sl_simp]; iexact HF
    ihave Hl := (slots_split_top 18 (by unfold tsW; omega) (k := tsW nj)
      (a := x 2 - BitVec.ofNat 64 (8 * prW nj)) (b := x 2 - 48 - 144)
      (by unfold prW tsW at hsl ⊢; bv_omega)).2 $$ [Hl HT]
    · iframe Hl; iapply slots_mv (by rw [hy22]; try bv_omega) $$ HT
    iapply IH (i + 1) x2 f1 cs1 (by omega) (hy2A.trans (pr_cs hc))
      (by rw [hc 2 (by decide), hy22])
      (by rw [hc 9 (by decide)]; subst hy2'; sl_simp; rw [hc1 9 (by decide)]; exact hu9)
      (by rw [hc 18 (by decide)]; subst hy2'; sl_simp; rw [hc1 18 (by decide)]; exact hu18)
      (by rw [hc 20 (by decide)]; subst hy2'; sl_simp; rw [hc1 20 (by decide)]; exact hu20)
      (hgk.trans hf1.fkeep) $$ HC HΦ Hvs [] Hb Hl H0 H1 H2 H3 H4 H5 HW HJ K
    rw [show x2 8 = x1 10 by rw [hc 8 (by decide)]; subst hy2'; sl_simp]; iexact Ho1

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `print(...)` at `40008c5c`: prints its arguments separated by spaces, then a newline. -/
theorem nat_print_spec (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * prW nj)) (prW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (prW nj) Φ -∗
      WP (AExpr.run ⟨&nat_print#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  have := tsW_ge nj
  ihave ⟨Hl, ⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩⟩ := pr_open hsl $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h0
  · sl_regs z hz
    iapply pr_tail hx0 hgp hsp hsl (z := z) (by subst hz; eclobu (fun _ _ => rfl)) (by subst hz; sl_simp; try bv_omega)
      FKeep.rfl' $$ HC Hb Hl [H0] H1 [H2] [H3] [H4] H5 HW HJ K
    all_goals (iexists _; iassumption)
  have hl0 : 0 < vs.length := by
    rw [hn] at h0
    cases hv : vs.length with
    | zero => rw [hv] at h0; exact absurd (by decide) h0
    | succ => omega
  ihave ⟨Ha0, Hbk⟩ := args_elem vs 0 (x 10) hl0 $$ Hb
  ihave Ha0 := ptsN_mv (b := x 10) (by simp) $$ Ha0
  ihave #Hv0 := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl0)) $$ Hvs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; try exact hx0
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact hgp
  have hu2 : u 2 = x 2 - 48 := by subst hu; sl_simp; try bv_omega
  have hu10 : u 10 = vs[0] := by subst hu; sl_simp
  have huA : Clobbers x u (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: callerSaved) := by subst hu; eclobu (fun _ _ => rfl)
  have hu9 : u 9 = x 10 := by subst hu; sl_simp
  have hu18 : u 18 = x 18 := by subst hu; sl_simp
  have hu20 : u 20 = x 11 := by subst hu; sl_simp
  iapply to_string_spec (pm := pm) nj hnj u f Φ hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold prW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ
    [Ha0 Hbk H0 H1 H2 H3 H4 H5 K]
  · rw [hu10]; iexact Hv0
  · iapply slots_mv (by rw [hu2]; unfold prW; bv_omega) $$ Hl
  iintro %x1 %f1 %cs1 %⟨hc1, hf1⟩ #Ho1 Hl HW HJ
  sl_ret hu
  ihave Hb := Hbk $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * prW nj)) (by rw [hu2]; unfold prW; bv_omega) $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply pr_loop hx0 hgp hsp hsl hnj hN hn ha hps (vs.length - 1) 0 z f1 cs1 (by omega)
    (by subst hz; eclobu (huA.trans (pr_cs hc1)))
    (by subst hz; sl_simp; rw [hc1 2 (by decide), hu2])
    (by subst hz; sl_simp; rw [hc1 9 (by decide), hu9]; simp)
    (by subst hz; sl_simp; rw [hc1 0 (by decide), hu0]; rfl)
    (by subst hz; sl_simp; rw [hc1 20 (by decide), hu20])
    hf1.fkeep $$ HC HΦ Hvs [] Hb Hl H0 H1 H2 H3 H4 H5 HW HJ K
  rw [show z 8 = x1 10 by subst hz; sl_simp]; iexact Ho1

end pr

/-! ## A uniform specification of the natives -/

/-- A stack frame large enough for every native. -/
def natW (nj : Nat) : Nat := pushW nj + flW nj + prW nj + clkW

/-- The function pointer `fp` behaves as a native: called with the values `vs` at `x 10`,
it returns a valid value to `x 1`, keeping the callee-saved registers. -/
def NatSpec (fp : Addr) : Prop :=
  ∀ {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac} {vs : List (BitVec 64)},
    x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → 8 * natW nj ≤ (x 2).toNat →
    nj ≤ 1000 → vs.length < 2 ^ 31 → x 11 = BitVec.ofNat 64 vs.length →
    (x 10).toNat % 8 = 0 → ps.r = true →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * natW nj)) (natW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (natW nj) Φ -∗
      WP (AExpr.run ⟨fp, x, f⟩) {{ Φ }}

/-- A native using `W ≤ V` stack words runs in a frame of `V` words. -/
theorem nat_frame {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)} {W V : Nat} (hWV : W ≤ V) (hsl : 8 * V ≤ (x 2).toNat) :
    ⊢ slots (x 2 - BitVec.ofNat 64 (8 * V)) V -∗ natK x f nj dq ps vs V Φ -∗
      slots (x 2 - BitVec.ofNat 64 (8 * W)) W ∗ natK x f nj dq ps vs W Φ := by
  have e := slots_split_top W hWV (k := V) (a := x 2 - BitVec.ofNat 64 (8 * V))
    (b := x 2 - BitVec.ofNat 64 (8 * W)) (by bv_omega)
  iintro Hl K
  ihave ⟨Hlo, Hl⟩ := e.1 $$ Hl
  iframe Hl
  iintro %x' %f' %h #Hv Hb Hl HW HJ
  iapply K $$ %x' %f' %h Hv Hb [Hlo Hl] HW HJ
  iapply e.2; iframe

set_option hygiene false in
local macro "ns_pre" W:term:max : tactic => `(tactic| (
  intro x f nj Φ pm ps dq vs hx0 hgp hsp hsl hnj hN hn ha hps
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave ⟨Hl, K⟩ := nat_frame (W := $W) (by unfold natW; omega) hsl $$ Hl K
  have hsl' : 8 * $W ≤ (x 2).toNat := by unfold natW at hsl; omega))

theorem print_ns : NatSpec &nat_print#64 := by
  ns_pre (prW nj)
  iapply nat_print_spec hx0 hgp hsp hsl' hnj hN hn ha hps $$ HC HΦ Hvs Hb Hl HW HJ K
theorem sqrt_ns : NatSpec &nat_sqrt#64 := by
  ns_pre (flW nj)
  iapply nat_sqrt_spec hx0 hgp hsp hsl' hnj hN hn ha hps $$ HC HΦ Hvs Hb Hl HW HJ K
theorem floor_ns : NatSpec &nat_floor#64 := by
  ns_pre (flW nj)
  iapply nat_floor_spec hx0 hgp hsp hsl' hnj hN hn ha hps $$ HC HΦ Hvs Hb Hl HW HJ K
theorem array_ns : NatSpec &nat_array#64 := by
  ns_pre (flW nj)
  iapply nat_array_spec hx0 hgp hsp hsl' hnj hN hn ha hps $$ HC HΦ Hvs Hb Hl HW HJ K
theorem push_ns : NatSpec &nat_push#64 := by
  ns_pre (pushW nj)
  iapply nat_push_spec hx0 hgp hsp hsl' hnj hN hn ha hps $$ HC HΦ Hvs Hb Hl HW HJ K
theorem clock_ns : NatSpec &nat_clock#64 := by
  ns_pre clkW
  iapply nat_clock_spec hx0 hgp hsp hsl' $$ HC Hb Hl HW HJ K

/-- Every native function pointer meets `NatSpec`. -/
theorem nativeFns_spec {fp : Addr} (h : fp ∈ nativeFns) : NatSpec fp := by
  simp only [nativeFns, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact print_ns
  · exact sqrt_ns
  · exact floor_ns
  · exact array_ns
  · exact push_ns
  · exact clock_ns

end JuicySteak.Sep
