import SafeJIT.Holds
import SafeJIT.Sep.Intf.SetElem

/-! The interface of `SafeJIT.Sep.Natives`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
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
/-- `nat_push`'s stack: its 2-word frame above `rt_set_elem`'s. -/
def pushW (nj : Nat) : Nat := seW nj + 2
section push
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * pushW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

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
/-- `nat_floor`'s and `nat_sqrt`'s stack: a 2-word frame above `to_number`'s. -/
def flW (nj : Nat) : Nat := tnW nj + 2
section fl
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm} {dq : DFrac} {ps : Perm}
  {vs : List (BitVec 64)}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * flW nj ≤ (x 2).toNat)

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
section na
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * flW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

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
/-- `nat_clock`'s stack: its 4-word frame. -/
def clkW : Nat := 4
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
/-- `stderr`'s pointer, which never changes. -/
theorem rtWorld_errP : rtWorld ⊢ ∃ pe : Addr, ptsN &stderr#64 .discard rwPerm 8 pe ∗ rtWorld := by
  iintro HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hs⟩
  iexists pe; iframe Hpe
  iapply rtWorld_open.2; iexists os; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe; iframe; iframe Hpe; ipureintro; exact hs
/-- `stderr` (whose pointer is `pe`) out of the world, with `printf`'s scratch, and the wand
putting them back after writes. -/
theorem rtWorld_err {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗
      (∀ os' q', ⌜SameFds os os'⌝ -∗ osIs os' -∗ fileAt pe fe ue ae q' -∗ bnAt eBn -∗
        anyBytes eDig 780 -∗ rtWorld) := by
  iintro #Hp HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %q' %hs Hos HFe Hbn Hd
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, q'; iframe; iframe Hp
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
/-- Every native function pointer meets `NatSpec`. -/
spec_theorem nativeFns_spec {fp : Addr} (h : fp ∈ nativeFns) : NatSpec fp

end SafeJIT.Sep
