/-
`prop_name` (`40000fd8`): a property name after `.`, interned by `prop_index`.
-/
import JuicySteak.Sep.CompIdent
import JuicySteak.Sep.PropIndex

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

def pnA : List Byte := cMsg "expected property name but got '"
/-- The format at `4000f180`: `"expected property name but got '%.*s'"`. -/
def pnF : List Byte := pnA ++ 37 :: 46 :: 42 :: 115 :: [39]

omit G HG in
theorem pnF_img : (postText.drop 204).take (pnF.length + 1) = pnF ++ [0] := by
  decide +kernel

omit G HG in
theorem pnF_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0) (h0' : 0 ∉ t)
    (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS pnF (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits pnA (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [pnA, cMsg]; omega

/-- The continuation of `prop_name(c)`: the interned property `i`. -/
abbrev pnK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' (i : Nat), ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = BitVec.ofNat 64 i⌝ -∗
    □ propName i -∗ slots (x 2 - 1616) 202 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗
    cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

omit HG in
theorem pn_unframe (s : Addr) : slots (s - 1616) 202 ⊢
    slots (s - 1616) 192 ∗ tokW (s - 80) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨Hs, H⟩ := (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 80) (b := s - 32) 6 4 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe Hs; iframe H6
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, -⟩ := H
  iframe

omit HG in
theorem pn_frame (s : Addr) (b c d : BitVec 64) :
    slots (s - 1616) 192 ∗ tokW (s - 80) ∗ (∃ a, sv (s - 32) a) ∗ sv (s - 24) b ∗ sv (s - 16) c ∗
      sv (s - 8) d ⊢ slots (s - 1616) 202 := by
  iintro ⟨Hs, H6, ⟨%a, H0⟩, H1, H2, H3⟩
  iapply (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := s - 80) (b := s - 32) 6 4 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  iempintro

/-- `prop_name`'s clobbered registers before it restores the callee-saved ones. -/
abbrev pnL : List Nat := 1 :: 2 :: 8 :: 9 :: callerSaved

section pnd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1616 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
  (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hbs hsrc

set_option maxHeartbeats 16000000 in
/-- `400010b8`: `syntax_error("expected property name but got '%.*s'", cur.len, cur.start)`. -/
theorem pn_err {y g : Nat → BitVec 64} {t1 : Tok}
    (hy : Clobbers x y pnL) (h2 : y 2 = x 2 - 80) (h10 : y 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - 1616) 192 -∗ cpVarsF fa -∗ rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗
      WP (AExpr.run ⟨&prop_name+0xe0#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb Hs HV HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 204 _ pnF_img (by unfold postTextLen; omega) $$ HI
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave #Hd := cstr_dropQ t1.off (by omega) $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm (bs.drop t1.off) ⊢
    iprop(⌜0 ∉ bs.drop t1.off⌝ ∗ bytesQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm
      (bs.drop t1.off ++ [0])) from .rfl) $$ Hd
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [h10]; bv_omega)
  sl_step Hc
  all_goals try (rw [h10]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  ihave ⟨Hs0, Hs⟩ := (slots_split (a := x 2 - 1616) (b := x 2 - 1520) 12 180 (by bv_omega)).1 $$ Hs
  have v12 : v 12 = src + BitVec.ofNat 64 t1.off := by rw [← hv]; sl_simp
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := pnF)
    (ss := [StrR.mk (v 12) .discard rwPerm (bs.drop t1.off)])
    (by rw [← hv]; sl_simp; try exact hy0) (by rw [← hv]; sl_simp; exact hy3)
    (by rw [← hv]; sl_simp; rw [h2]; bv_omega) (by rw [← hv]; sl_simp; rw [h2]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (pnF_fmt _ _ _ _ (by rw [v12]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
    $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [← hv]; sl_simp; rw [h2, show x 2 - 80 - 1440 = x 2 - 1520 by bv_omega]; iexact Hs
  · rw [show v 10 = &_etext#64 + BitVec.ofNat 64 204 by rw [← hv]; sl_simp; try rfl]
    try rw [show (1073803648#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 204 by decide]
    iexact HM
  · simp only [strsAt]; rw [v12]
    isplitl []; · iexact Hdb
    iempintro

/-- `prop_name`'s frame: the callees' stack, the scratch token, a pad word and the saved registers. -/
abbrev pnFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1616) 192 ∗ tokW (x 2 - 80) ∗ (∃ a, sv (x 2 - 32) a) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

set_option maxHeartbeats 32000000 in
/-- `40000ff8`: `tok_name(&c->cur)`, `prop_index`, then the inline `advance(c)`. -/
theorem pn_ok {y : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok}
    (hy : Clobbers x y pnL) (h2 : y 2 = x 2 - 80) (h8 : y 8 = x 10) (h10 : y 10 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ pnK x f Φ fa src bs -∗ pnFr x -∗
      rtWorld -∗ cpVarsF fa -∗ propsInv -∗ lxAt (x 10) src bs o ln -∗ tokAt (x 10 + 32#64) src bs t1 -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ WP (AExpr.run ⟨&prop_name+0x20#64, y, f⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb K ⟨Hs, H6, A32, S9, S8, S1⟩ HW HV HPo HL H1 HN
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  have hl30 : t1.len ≤ 2 ^ 30 := by omega
  ihave ⟨Hs, H18⟩ := (slots_split (a := x 2 - 1616) (b := x 2 - 224) 174 18 (by bv_omega)).1 $$ Hs
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [h10]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have z2 : z 2 = x 2 - 80 := by rw [← hz]; sl_simp; exact h2
  have zA : Clobbers x z pnL := by rw [← hz]; eclobu hy
  have hxs : xmSize (z 10) = t1.len + 1 := by
    have : z 10 = BitVec.ofNat 64 (t1.len + 1) := by
      rw [← hz]; sl_simp; rw [ei_lo32, ei_sx (by omega), ← BitVec.ofNat_add, ei_sx1 (by omega)]
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; simp; omega
  iapply xmalloc_spec (x := z) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hz]; sl_simp; try exact hy0) (by rw [← hz]; sl_simp; exact hy3) (by rw [z2]; bv_omega)
    hpm $$ Hc HRo HΦ [H18] Hos HSt He HA
  · iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [show z 1 &&& 18446744073709551614#64 = &prop_name+0x2c#64 by rw [← hz]; sl_simp; try rfl, hxs]
  have e2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide), z2]
  have e8 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; rw [← hz]; sl_simp; exact h8
  have eA : Clobbers x x1 pnL := zA.trans (hc1.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  ihave Hs := (slots_split (a := x 2 - 1616) (b := x 2 - 224) 174 18 (by bv_omega)).2 $$ [Hs H18]
  · iframe Hs; iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave HB := (show bytesAt (x1 10) rwPerm (List.replicate (t1.len + 1) 0) ⊢
    bytesAt (x1 10) rwPerm (List.replicate t1.len 0 ++ [0]) by
      rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave #HT := cstr_sub t1.off t1.len (by omega) $$ Hb
  iapply memcpy_spec w f .discard rwPerm rwPerm rfl rfl rfl ((bs.drop t1.off).take t1.len)
    (List.replicate t1.len 0) (by simp; omega) (by simp; omega)
    (by rw [← hw]; sl_simp; rw [ei_lo32, ei_sx (by omega), List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
    (by rw [← hw]; sl_simp; rw [hc1 0 (by decide)]; rw [← hz]; sl_simp; try exact hy0) Φ $$ Hc [] [HB] [-]
  · rw [show w 11 = src + BitVec.ofNat 64 t1.off by rw [← hw]; sl_simp]; iexact HT
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact HB
  iintro - HB %x5 %hc5
  rw [show w 1 &&& ~~~1#64 = &prop_name+0x3c#64 by rw [← hw]; sl_simp; try rfl]
  rw [show w 10 = x1 10 by rw [← hw]; sl_simp]
  have wA : Clobbers x w pnL := by rw [← hw]; eclobu eA
  have fA : Clobbers x x5 pnL := wA.trans (hc5.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have f2 : x5 2 = x 2 - 80 := by rw [hc5 2 (by decide)]; rw [← hw]; sl_simp; exact e2
  have f8 : x5 8 = x 10 := by rw [hc5 8 (by decide)]; rw [← hw]; sl_simp; exact e8
  have f9 : x5 9 = x1 10 := by rw [hc5 9 (by decide)]; rw [← hw]; sl_simp
  have f0 : x5 0 = 0 := (fA 0 (by decide)).trans hx0
  have f3 : x5 3 = gpAddr := (fA 3 (by decide)).trans hgp
  rw [List.length_replicate]
  ihave HZ := (show bytesAt (x1 10 + BitVec.ofNat 64 t1.len) rwPerm [0] ⊢
    ptsN (x1 10 + BitVec.ofNat 64 t1.len) (.own 1) rwPerm 1 0#8 by rw [ptsN_eq_bytes]; rfl) $$ HZ
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HZ
  all_goals try (rw [f9, ei_lo32, ei_sx (by omega)])
  all_goals try (rw [f9]; bv_omega)
  sl_step Hc
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · rw [ei_lo32]; iframe
  have hnl : ((bs.drop t1.off).take t1.len).length = t1.len := by simp; omega
  ihave HZ := (show ptsN (x1 10 + BitVec.ofNat 64 t1.len) (.own 1) rwPerm 1 0#8 ⊢
    bytesAt (x1 10 + BitVec.ofNat 64 ((bs.drop t1.off).take t1.len).length) rwPerm [0] by
      rw [hnl, ptsN_eq_bytes]; rfl) $$ HZ
  ihave HB := (bytesQ_append ((bs.drop t1.off).take t1.len) [0] (x1 10)).2 $$ [HB HZ]
  · iframe
  imod bytesQ_persist _ _ _ $$ HB with #HB
  ihave %h0b := (show cstrQ src .discard rwPerm bs ⊢ ⌜0 ∉ bs⌝ by
    unfold cstrQ; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Hb
  sl_regs v hv
  have v0 : v 0 = 0 := by rw [← hv]; sl_simp <;> exact f0
  have v3 : v 3 = gpAddr := by rw [← hv]; sl_simp <;> exact f3
  have v2 : v 2 = x 2 - 80 := by rw [← hv]; sl_simp <;> exact f2
  have v10 : v 10 = x1 10 := by rw [← hv]; sl_simp <;> exact f9
  have v8 : v 8 = x 10 := by rw [← hv]; sl_simp <;> exact f8
  have v1 : v 1 = &prop_name+0x50#64 := by rw [← hv]; sl_simp
  have vA : Clobbers x v pnL := by rw [← hv]; eclobu fA
  ihave ⟨Hs, H178⟩ := (slots_split (a := x 2 - 1616) (b := x 2 - 1504) 14 178 (by bv_omega)).1 $$ Hs
  iapply prop_index_spec (x := v) (f := f) (Φ := Φ) (pm := pm) v0 v3 (by rw [v2]; bv_omega)
    (by rw [v2]; unfold giW; bv_omega) $$ HR HΦ [] [H178] HPo HW
  · rw [v10]; unfold gName; iexists rwPerm, (bs.drop t1.off).take t1.len
    isplitr; · ipureintro; rfl
    unfold cstrQ; isplitr
    · ipureintro; exact fun h => h0b (List.mem_of_mem_drop (List.mem_of_mem_take h))
    iexact HB
  · rw [show giW = 178 from rfl, v2, show x 2 - 80 - BitVec.ofNat 64 (8 * 178) = x 2 - 1504 by bv_omega]
    iexact H178
  simp only [pixK]
  rw [show giW = 178 from rfl, v1, v2, show x 2 - 80 - BitVec.ofNat 64 (8 * 178) = x 2 - 1504 by bv_omega]
  iintro %x6 %i %⟨hc6, h6i⟩ #HPn H178 HPo HW
  rw [show (&prop_name+0x50#64 &&& 18446744073709551614#64 : BitVec 64) = &prop_name+0x50#64 by decide]
  ihave Hs := (slots_split (a := x 2 - 1616) (b := x 2 - 1504) 14 178 (by bv_omega)).2 $$ [Hs H178]
  · iframe
  have gA : Clobbers x x6 pnL := vA.trans (hc6.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have g2 : x6 2 = x 2 - 80 := by rw [hc6 2 (by decide), v2]
  have g8 : x6 8 = x 10 := by rw [hc6 8 (by decide), v8]
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp <;> exact (gA 0 (by decide)).trans hx0
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp <;> exact (gA 3 (by decide)).trans hgp
  have u2 : u 2 = x 2 - 80 := by rw [← hu]; sl_simp <;> exact g2
  have u10 : u 10 = x 2 - 80 := by rw [← hu]; sl_simp <;> exact g2
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp <;> exact g8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp <;> exact g8
  have u9 : u 9 = BitVec.ofNat 64 i := by rw [← hu]; sl_simp; exact h6i
  have u1 : u 1 = &prop_name+0x90#64 := by rw [← hu]; sl_simp
  have uA : Clobbers x u pnL := by rw [← hu]; eclobu gA
  iapply lex_spec (x := u) (f := f) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K A32 S9 S8 S1 K0 K1 K2 K3 K4 K5 N0 N1 N2 N3 N4 N5 ND HPo] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 80 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have e9 : x' 9 = BitVec.ofNat 64 i := by rw [hc' 9 (by decide), u9]
  have eA : Clobbers x x' pnL :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&prop_name+0x90#64 &&& 18446744073709551614#64 : BitVec 64) = &prop_name+0x90#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_step Hc with S9
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w pnL := by rw [← hw]; eclobu eA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp)
  iapply K $$ %w %f' %i %⟨hC, hf', by rw [← hw]; sl_simp; exact e9⟩ HPn
    [Hs A32 T0 T1 T2 T3 T4 T5 S9 S8 S1] HW HPo [Hfa Hl]
    [HL K0 K1 K2 K3 K4 K5 N0 N1 N2 N3 N4 N5 ND TD]
  · iapply pn_frame; iframe Hs
    isplitl [T0 T1 T2 T3 T4 T5]
    · iexists _, _, _, _, _, _; iframe
    iframe
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  unfold cTk; iexists o', ln', t2, tk
  iframe HL
  isplitl [K0 K1 K2 K3 K4 K5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe

set_option maxHeartbeats 16000000 in
/-- `prop_name(c)` at `40000fd8`: on an identifier, its interned property index; otherwise a
syntax error. -/
theorem prop_name_spec :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ pnK x f Φ fa src bs -∗
      slots (x 2 - 1616) 202 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&prop_name#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb K Hsl HW HPo HV HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨Hs, H6, A32, ⟨%a2, S9⟩, ⟨%a3, S8⟩, ⟨%a4, S1⟩⟩ := pn_unframe (x 2) $$ Hsl
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    iapply pn_err hx0 hgp hsp hsl hal hbs hsrc (y := w) (t1 := t1)
      (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x pnL))
      (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp) $$ HC HΦ Hb Hs HV HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  sl_regs w hw
  iapply pn_ok hx0 hgp hsp hsl hal hbs hsrc (y := w) (o := o) (ln := ln) (t1 := t1) (t2 := t2)
    (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x pnL)) (by rw [← hw]; sl_simp; bv_omega)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    $$ HC HΦ Hb K [Hs H6 A32 S9 S8 S1] HW HV HPo HL [K0 K1 K2 K3 K4 K5 KD] H2
  · simp only [pnFr]; iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
  iframe

end pnd

end JuicySteak.Sep
