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
theorem push_img : (postText.drop 3284).take (pushMsg.length + 1) = pushMsg ++ [0] := by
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
      WP (AExpr.run ⟨0x40009e70#64, y, g⟩) {{ Φ }} := by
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
  ihave HM := roImg_str (pm := pm) 3284 _ push_img (by decide) $$ HI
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
  have hy1 : y 1 = 0x40009ea8#64 := by subst hy; sl_simp
  iapply rt_set_elem_spec (x := y) (f := f) (nj := nj) (pm := pm) ((hyA 0 (by decide)).trans hx0)
    ((hyA 3 (by decide)).trans hgp) (by rw [hy2]; bv_omega) (by rw [hy2]; unfold pushW at hsl; bv_omega) hnj
    $$ HC HΦ [] [] [] [Hl] HW HJ [H0 H1 Hb K]
  · subst hy; sl_simp; iexact Hv0
  · iapply int_valOk; subst hy; sl_simp; exact mkInt_tag _
  · subst hy; sl_simp; iexact Hw
  · iapply slots_mv (by rw [hy2]; unfold pushW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, -⟩ Hl HW HJ
  rw [hy1, show (0x40009ea8#64 &&& 18446744073709551614#64) = 0x40009ea8#64 by decide]
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hyA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hy2
  have hx18 : x1 8 = vs[0] &&& ptrMask := by rw [hc1 8 (by decide)]; exact hy8
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * pushW nj)) (by rw [hy2]; unfold pushW; bv_omega) $$ Hl
  ihave ⟨%n', %hn', Hn, HW⟩ := rtWorld_arrLen $$ Ho HW
  sl_step Hc with Hn
  sl_step Hc with H1
  sl_step Hc with H0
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
      WP (AExpr.run ⟨0x40009e34#64, x, f⟩) {{ Φ }} := by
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
  sl_step Hc with H1
  sl_step Hc with H0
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
  sl_step Hc with Ha0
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
  ihave ⟨%hp, -, #Ht, -⟩ := (show objAt (vs[0] &&& ptrMask) k ⊢ iprop(⌜(vs[0] &&& ptrMask).toNat % 16 = 0 ∧
    16 ≤ (vs[0] &&& ptrMask).toNat ∧ (vs[0] &&& ptrMask).toNat < 2 ^ 38⌝ ∗ tyIs _ k ∗
    ptsN (vs[0] &&& ptrMask) .discard rwPerm 4 k.code ∗ objRest _ k) from .rfl) $$ Ho
  sl_step Hc
  sl_step Hc
  rw [t5]
  sl_step Hc with Ht
  sl_step Hc
  sl_step Hc
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  cases k <;> simp only [Kind.code]
  all_goals try (ge_if; push_e)
  ge_if
  ihave ⟨%n, %hn28, Hn, HW⟩ := rtWorld_arrLen $$ Ho HW
  sl_step Hc
  sl_step Hc with Hn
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
  sl_step Hc with Ha1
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
  repeat' (first | (apply FAgS.fkeep; assumption) | assumption | refine FKeep.updk ?_ _ (by decide) _))

set_option hygiene false in
/-- The common tail of `nat_floor` and `nat_sqrt`: restore `ra`, pop, `mk_number`, return.
Needs `hvA : Clobbers x v (1 :: 2 :: callerSaved)`, `hv2 : v 2 = x 2 - 16`, `hgk : FKeep f g`. -/
local macro "fl_tail" : tactic => `(tactic| (
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply mk_number_spec (x := w) (pm := pm) (by subst hw; sl_simp; exact (hvA 0 (by decide)).trans hx0) hpm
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
      WP (AExpr.run ⟨0x40009298#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc with H1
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
  sl_step Hc with Ha0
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
      WP (AExpr.run ⟨0x400092dc#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc with H1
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
  sl_step Hc with Ha0
  ihave Hb := Hb $$ [Ha0]
  · iapply ptsN_mv (by simp) $$ Ha0
  sl_step Hc
  sl_step Hc
  sq_call

/-- Register a fresh array built by `array_new` in the heap. -/
theorem arr_reg {p : Addr} {n : Nat} (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38) :
    ⊢ ptsN p (.own 1) rwPerm 4 1#32 -∗ arrRaw p (List.replicate n undefV) -∗ rtWorld ==∗
      objAt p .arr ∗ rtWorld := by
  iintro Ht Ha HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave HB : arrBody p $$ [Ha]
  · unfold arrBody; iexists _; iframe Ha; iapply valOks_undef n
  ihave Ht := (show ptsN p (.own 1) rwPerm 4 1#32 ⊢ ptsN p (.own 1) rwPerm 4 Kind.arr.code from .rfl) $$ Ht
  imod heap_alloc (k := .arr) hp $$ HH Ht [] [HB] with ⟨HH, #Ho⟩
  · simp only [objRest]; iempintro
  · simp only [objBody]; iexact HB
  imodintro
  iframe Ho
  unfold rtWorld; iexists os; iframe

/-- `"RangeError: Invalid array length"` -/
def arrLenMsg : List Byte := sb "RangeError: Invalid array length"

omit G HG in
theorem arrLen_img : (postText.drop 3004).take (arrLenMsg.length + 1) = arrLenMsg ++ [0] := by
  decide +kernel

section na
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * flW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40009288`: a bad array length: a `RangeError`. Never returns. -/
theorem na_err {y g : Nat → BitVec 64} (hyA : Clobbers x y (1 :: 2 :: callerSaved))
    (hy2 : y 2 = x 2 - 16) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ word8 (x 2 - 16) -∗ slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (tnW nj) -∗
      rtWorld -∗ WP (AExpr.run ⟨0x40009288#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ ⟨%w0, H0⟩ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16 - 1360)
    (by unfold flW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave HM := roImg_str (pm := pm) 3004 _ arrLen_img (by decide) $$ HI
  sl_step Hc
  sl_step Hc
  sl_step Hc with H0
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
/-- `40009224`/`40009264`: `array_new(len)`, tag it and return. Needs `hvA`, `hv2`, `hv10`, `hgk`. -/
local macro "na_new" : tactic => `(tactic| (
  have := tsW_ge nj
  ihave ⟨Hl, Hs⟩ := (slots_split_top 20 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * flW nj)) (b := x 2 - 16 - 160)
    (by unfold flW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iapply array_new_spec (x := v) (f := g) (pm := pm) ((hvA 0 (by decide)).trans hx0)
    ((hvA 3 (by decide)).trans hgp) (by rw [hv2]; bv_omega) (by rw [hv2]; unfold flW tnW tsW at hsl; bv_omega)
    hv10 $$ HC HΦ [Hs] HW
  · iapply slots_mv (by rw [hv2]) $$ Hs
  iintro %x' %hc %hp Ht Ha Hs HW
  imod arr_reg hp $$ Ht Ha HW with ⟨#Ho, HW⟩
  sl_ret hv
  have hx'2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide), hv2]
  have hx'A : Clobbers x x' (1 :: 2 :: callerSaved) := hvA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  sl_step Hc with H1
  iterate 5 sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [Hb] [Hl Hs H0 H1] HW HJ
  · have hzc : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu hx'A
    ipureintro; refine ⟨clob_fix (clob_fix hzc (by subst hz; sl_simp))
      (by subst hz; sl_simp; rw [hc 2 (by decide), hv2]; bv_omega), hgk⟩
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
    iexists _; iexact H1))

theorem objTag_or0 (p : BitVec 64) : p ||| (0 + 18446744073709551615#64) <<< 50#6 = objTag ||| p := by
  simp only [objTag]; bv_decide

theorem na_len0 {n : Nat} (h0 : (!BitVec.slt 0 (BitVec.ofNat 64 n)) = true) (hN : n < 2 ^ 31) :
    n = 0 := by
  have h1 : BitVec.ofNat 64 n < 2147483648#64 := by bv_omega
  have : BitVec.ofNat 64 n = 0 := by revert h0 h1; generalize BitVec.ofNat 64 n = y; bv_decide
  bv_omega

theorem na_le {y : BitVec 64} (h : ¬100000000#64 < y) : y.toNat ≤ 100000000 := by bv_omega

set_option hygiene false in
/-- `400091ec`: after `to_number`: the length checks, then `array_new`. -/
local macro "na_chk" : tactic => `(tactic| (
  have hx13 : x1 3 + 18446744073709549648#64 = 1073865400#64 := by
    rw [(hx1A 3 (by decide)).trans hgp]; decide
  iterate 5 sl_step Hc
  sl_cases c1
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ [H0] Hl HW
    first | iexact H0 | (iexists _; iexact H0)
  sl_step Hc with Hnb
  sl_step Hc
  sl_step Hc
  sl_cases c2
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ [H0] Hl HW
    first | iexact H0 | (iexists _; iexact H0)
  iterate 3 sl_step Hc
  sl_cases c3
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ [H0] Hl HW
    first | iexact H0 | (iexists _; iexact H0)
  iterate 3 sl_step Hc
  sl_cases c4
  · sl_regs v hv
    iapply na_err hx0 hgp hsp hsl (y := v) (by subst hv; eclobu hx1A) (by subst hv; sl_simp; exact hx12)
      $$ HC HΦ [H0] Hl HW
    first | iexact H0 | (iexists _; iexact H0)
  sl_step Hc
  sl_regs v hv
  sl_fregs g hg
  have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx1A
  have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; exact hx12
  have hv10 : (v 10).toNat ≤ 100000000 := by subst hv; sl_simp; exact na_le c4
  have hgk : FKeep f g := by subst hg; nat_fk
  na_new))

set_option maxHeartbeats 16000000 in
/-- `nat_array(args, argc)` (`400091d8`): `Array(n)`, a fresh array of `n` `undefined`s. -/
theorem nat_array_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * flW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) (hN : vs.length < 2 ^ 31) (hn : x 11 = BitVec.ofNat 64 vs.length)
    (ha : (x 10).toNat % 8 = 0) (hps : ps.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (x 10) dq ps (wordsBytes vs) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * flW nj)) (flW nj) -∗ rtWorld -∗ joinSt nj -∗
      natK x f nj dq ps vs (flW nj) Φ -∗
      WP (AExpr.run ⟨0x400091d8#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hvs Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  ihave ⟨%wb, #Hnb⟩ := numRo_at 0x4001e2b8#64 (by simp) $$ HN
  ihave ⟨Hl, H0, ⟨%w1, H1⟩⟩ := fl_open hsl $$ Hl
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_cases h0
  · have hl : vs.length = 0 := na_len0 (by rw [← hn]; exact h0) hN
    iterate 3 sl_step Hc
    icases H0 with ⟨%w0, H0⟩
    sl_step Hc with H0
    sl_step Hc
    sl_step Hc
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
    · exact absurd (by rw [hx18, (hx1A 0 (by decide)).trans hx0]) c1
    sl_step Hc with H0
    sl_step Hc
    sl_regs v hv
    sl_fregs g hg
    have hx1B : Clobbers x x1 (8 :: 1 :: 2 :: callerSaved) :=
      hx1A.mono fun j hj => by
        simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h | h <;> simp only [h, true_or, or_true]
    have hvA : Clobbers x v (1 :: 2 :: callerSaved) :=
      clob_fix (j := 8) (by subst hv; eclobu hx1B) (by subst hv; sl_simp)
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

end JuicySteak.Sep
