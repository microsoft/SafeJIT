/-
`expect_ident` (`40000e28`): the keyword scan, `tok_name` and the inline `advance`.
-/
import JuicySteak.Sep.CompTok

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

def eiA : List Byte := cMsg "expected identifier but got '"
/-- The format at `4000e118`: `"expected identifier but got '%.*s'"`. -/
def eiF : List Byte := eiA ++ 37 :: 46 :: 42 :: 115 :: [39]

omit G HG in
theorem eiF_img : (postText.drop 164).take (eiF.length + 1) = eiF ++ [0] := by
  decide +kernel

/-- The keywords, in the order of the table `keywords` at `4000f760`. -/
def kwS : List (List Byte) := ["var", "let", "const", "function", "return", "if", "else", "while",
  "for", "break", "continue", "true", "false", "null", "undefined"].map cMsg

/-- The table's entries (the last one is the terminating `NULL`). -/
def kwPL : List Nat := [&"var", &"let", &"const", &"function", &"return", &"if",
  &"else", &"while", &"for", &"break", &"continue", &"true", &"false", &"null",
  &"undefined", 0]

def kwP (i : Nat) : Addr := BitVec.ofNat 64 (kwPL.getD i 0)
def kw (i : Nat) : List Byte := kwS.getD i []

omit G HG in
theorem kw_tbl_img : ∀ i < 16, (postText.drop (5868 + 8 * i)).take 8 = bytesOf 8 (kwP i) := by
  decide +kernel

omit G HG in
theorem kw_str_img : ∀ i < 15, (postText.drop (kwPL.getD i 0 - &_etext)).take ((kw i).length + 1) =
    kw i ++ [0] := by
  decide +kernel

omit G HG in
theorem kw_facts : ∀ i < 15, &_etext ≤ kwPL.getD i 0 ∧ kwPL.getD i 0 - &_etext ≤ 18560 ∧
    0 ∉ kw i ∧ (kw i).length < 16 ∧ kwPL.getD i 0 < 2 ^ 64 ∧ kwP i ≠ 0 := by
  decide +kernel

omit G HG in
theorem kwP_15 : kwP 15 = 0 := rfl

omit HG in
theorem kw_tbl {pm : Perm} (i : Nat) (hi : i < 16) :
    roImg pm ⊢ ptsN (&keywords#64 + BitVec.ofNat 64 (8 * i)) .discard pm 8 (kwP i) := by
  refine (roImg_bytes (5868 + 8 * i) (bytesOf 8 (kwP i)) (by rw [bytesOf_length]; exact kw_tbl_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (5868 + 8 * i)) =
    &keywords#64 + BitVec.ofNat 64 (8 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem kw_str {pm : Perm} (i : Nat) (hi : i < 15) :
    roImg pm ⊢ cstrQ (kwP i) .discard pm (kw i) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := kw_facts i hi
  have ha : (&_etext#64 + BitVec.ofNat 64 (kwPL.getD i 0 - &_etext)) = kwP i := by
    unfold kwP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (kw_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize kw i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H

omit G HG in
theorem eiF_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0) (h0' : 0 ∉ t)
    (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS eiF (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits eiA (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [eiA, cMsg]; omega

/-- The continuation of `expect_ident(c)`: the name is a fresh (leaked, read-only) string. -/
abbrev eiK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' nm, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ nm.length ≤ bs.length ∧ x' 10 ≠ 0⌝ -∗
    cstrQ (x' 10) .discard rwPerm nm -∗ slots (x 2 - 1632) 204 -∗ rtWorld -∗ cpVarsF fa -∗
    cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `expect_ident`'s frame: the callees' stack, the scratch token, a pad word and the saved registers. -/
abbrev eiFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1632) 192 ∗ tokW (x 2 - 96) ∗ (∃ a, sv (x 2 - 48) a) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

omit HG in
theorem ei_unframe (s : Addr) : slots (s - 1632) 204 ⊢
    slots (s - 1632) 192 ∗ tokW (s - 96) ∗ (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗
      (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨Hs, H⟩ := (slots_split (a := s - 1632) (b := s - 96) 192 12 (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 96) (b := s - 48) 6 6 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe Hs; iframe H6
  simp only [slots]
  rw [show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, H4, H5, -⟩ := H
  iframe

omit HG in
theorem ei_frame (s : Addr) (b c d e g : BitVec 64) :
    slots (s - 1632) 192 ∗ tokW (s - 96) ∗ (∃ a, sv (s - 48) a) ∗ sv (s - 40) b ∗ sv (s - 32) c ∗
      sv (s - 24) d ∗ sv (s - 16) e ∗ sv (s - 8) g ⊢ slots (s - 1632) 204 := by
  iintro ⟨Hs, H6, ⟨%a, H0⟩, H1, H2, H3, H4, H5⟩
  iapply (slots_split (a := s - 1632) (b := s - 96) 192 12 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := s - 96) (b := s - 48) 6 6 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  simp only [slots]
  rw [show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  iempintro

/-- `expect_ident`'s clobbered registers before it restores the callee-saved ones. -/
abbrev eiL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved

omit G HG in
theorem ei_sx {n : Nat} (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 32 n < 0x80000000#32 := by bv_omega
  have h2 : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [← h2]
  generalize BitVec.ofNat 32 n = w at *
  bv_decide

omit G HG in
theorem ei_sx1 {m : Nat} (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m by
    apply BitVec.eq_of_toNat_eq; simp <;> omega, ei_sx h]

omit G HG in
theorem ei_lo32 (a b : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32#6) = a := by
  bv_decide

omit HG in
/-- A token's text, as part of the (read-only) source. -/
theorem cstr_sub {a : Addr} {p : Perm} {s : List Byte} (o n : Nat) (h : o + n ≤ s.length) :
    cstrQ a .discard p s ⊢ bytesQ (a + BitVec.ofNat 64 o) .discard p ((s.drop o).take n) := by
  refine (cstr_dropQ o (by omega)).trans ?_
  unfold cstrQ; iintro ⟨-, H⟩
  ihave ⟨H, -⟩ := (bytesQ_split (s.drop o ++ [0]) n _).1 $$ H
  rw [List.take_append_of_le_length (by simp; omega)]; iexact H

/-- `expect_ident`'s resources while it scans the keywords. -/
abbrev eiR (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (o : Nat)
    (ln : BitVec 32) (t1 t2 : Tok) : IP :=
  iprop(eiK x f Φ fa src bs ∗ eiFr x ∗ rtWorld ∗ cpVarsF fa ∗ lxAt (x 10) src bs o ln ∗
    tokAt (x 10 + 32#64) src bs t1 ∗ tokAt (x 10 + 80#64) src bs t2)

/-- The pure part of `expect_ident`'s keyword-scan invariant, at keyword `i`. -/
def eiC (x y : Nat → BitVec 64) (t1 : Tok) (i : Nat) : Prop :=
  Clobbers x y eiL ∧ y 2 = x 2 - 96 ∧ y 8 = x 10 ∧
  y 19 = (BitVec.ofNat 32 t1.len).signExtend 64 ∧ y 9 = kwP i ∧
  y 18 = &keywords+0x8#64 + BitVec.ofNat 64 (8 * i)

section eid
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1632 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
  (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hbs hsrc

set_option maxHeartbeats 16000000 in
/-- `40000e9c`: `syntax_error("expected identifier but got '%.*s'", cur.len, cur.start)`. -/
theorem ei_err {y g : Nat → BitVec 64} {t1 : Tok}
    (hy : Clobbers x y eiL) (h2 : y 2 = x 2 - 96) (h8 : y 8 = x 10) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - 1632) 192 -∗ cpVarsF fa -∗ rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗
      WP (AExpr.run ⟨&expect_ident+0x74#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb Hs HV HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 164 _ eiF_img (by omega) $$ HI
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave #Hd := cstr_dropQ t1.off (by omega) $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm (bs.drop t1.off) ⊢
    iprop(⌜0 ∉ bs.drop t1.off⌝ ∗ bytesQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm
      (bs.drop t1.off ++ [0])) from .rfl) $$ Hd
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K2a
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  ihave ⟨Hs0, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1536) 12 180 (by bv_omega)).1 $$ Hs
  have v12 : v 12 = src + BitVec.ofNat 64 t1.off := by rw [← hv]; sl_simp
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := eiF)
    (ss := [StrR.mk (v 12) .discard rwPerm (bs.drop t1.off)])
    (by rw [← hv]; sl_simp; try exact hy0) (by rw [← hv]; sl_simp; exact hy3)
    (by rw [← hv]; sl_simp; rw [h2]; bv_omega) (by rw [← hv]; sl_simp; rw [h2]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (eiF_fmt _ _ _ _ (by rw [v12]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
    $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [← hv]; sl_simp; rw [h2, show x 2 - 96 - 1440 = x 2 - 1536 by bv_omega]; iexact Hs
  · rw [show v 10 = 1073799448#64 by rw [← hv]; sl_simp; try rfl]
    iexact HM
  · simp only [strsAt]; rw [v12]
    isplitl []; · iexact Hdb
    iempintro

set_option maxHeartbeats 32000000 in
/-- `40000eb0`: not a keyword — `tok_name(&c->cur)`, then the inline `advance(c)`. -/
theorem ei_ok {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok}
    (hy : Clobbers x y eiL) (h2 : y 2 = x 2 - 96) (h8 : y 8 = x 10)
    (h19 : y 19 = (BitVec.ofNat 32 t1.len).signExtend 64) (hg : FKeep f g) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
      WP (AExpr.run ⟨&expect_ident+0x88#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb ⟨K, ⟨Hs, H6, A48, S19, S18, S9, S8, S1⟩, HW, HV, HL, H1, HN⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  have hl30 : t1.len ≤ 2 ^ 30 := by omega
  ihave ⟨Hs, H18⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 240) 174 18 (by bv_omega)).1 $$ Hs
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have z2 : z 2 = x 2 - 96 := by rw [← hz]; sl_simp; exact h2
  have zA : Clobbers x z eiL := by rw [← hz]; eclobu hy
  have hxs : xmSize (z 10) = t1.len + 1 := by
    have : z 10 = BitVec.ofNat 64 (t1.len + 1) := by
      rw [← hz]; sl_simp; rw [h19, ei_sx (by omega), ← BitVec.ofNat_add, ei_sx1 (by omega)]
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; simp; omega
  iapply xmalloc_spec (x := z) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hz]; sl_simp; try exact hy0) (by rw [← hz]; sl_simp; exact hy3) (by rw [z2]; bv_omega)
    hpm $$ Hc HRo HΦ [H18] Hos HSt He HA
  · iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [show z 1 &&& 18446744073709551614#64 = &expect_ident+0x90#64 by rw [← hz]; sl_simp; try rfl, hxs]
  have e2 : x1 2 = x 2 - 96 := by rw [hc1 2 (by decide), z2]
  have e8 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; rw [← hz]; sl_simp; exact h8
  have e19 : x1 19 = y 19 := by rw [hc1 19 (by decide)]; rw [← hz]; sl_simp
  have eA : Clobbers x x1 eiL := zA.trans (hc1.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  ihave Hs := (slots_split (a := x 2 - 1632) (b := x 2 - 240) 174 18 (by bv_omega)).2 $$ [Hs H18]
  · iframe Hs; iapply slots_mv (by rw [z2]; bv_omega) $$ H18
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave HB := (show bytesAt (x1 10) rwPerm (List.replicate (t1.len + 1) 0) ⊢
    bytesAt (x1 10) rwPerm (List.replicate t1.len 0 ++ [0]) by
      rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with K1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave #HT := cstr_sub t1.off t1.len (by omega) $$ Hb
  iapply memcpy_spec w g .discard rwPerm rwPerm rfl rfl rfl ((bs.drop t1.off).take t1.len)
    (List.replicate t1.len 0) (by simp; omega) (by simp; omega)
    (by rw [← hw]; sl_simp; rw [ei_lo32, ei_sx (by omega), List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
    (by rw [← hw]; sl_simp; rw [hc1 0 (by decide)]; rw [← hz]; sl_simp; try exact hy0) Φ $$ Hc [] [HB] [-]
  · rw [show w 11 = src + BitVec.ofNat 64 t1.off by rw [← hw]; sl_simp]; iexact HT
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact HB
  iintro - HB %x5 %hc5
  rw [show w 1 &&& ~~~1#64 = &expect_ident+0xa0#64 by rw [← hw]; sl_simp; try rfl]
  rw [show w 10 = x1 10 by rw [← hw]; sl_simp]
  have wA : Clobbers x w eiL := by rw [← hw]; eclobu eA
  have fA : Clobbers x x5 eiL := wA.trans (hc5.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have f2 : x5 2 = x 2 - 96 := by rw [hc5 2 (by decide)]; rw [← hw]; sl_simp; exact e2
  have f8 : x5 8 = x 10 := by rw [hc5 8 (by decide)]; rw [← hw]; sl_simp; exact e8
  have f9 : x5 9 = x1 10 := by rw [hc5 9 (by decide)]; rw [← hw]; sl_simp
  have f0 : x5 0 = 0 := (fA 0 (by decide)).trans hx0
  have f3 : x5 3 = gpAddr := (fA 3 (by decide)).trans hgp
  rw [List.length_replicate]
  ihave HZ := (show bytesAt (x1 10 + BitVec.ofNat 64 t1.len) rwPerm [0] ⊢
    ptsN (x1 10 + BitVec.ofNat 64 t1.len) (.own 1) rwPerm 1 0#8 by rw [ptsN_eq_bytes]; rfl) $$ HZ
  sl_step Hc with K2a
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HZ
  all_goals try (rw [f9, ei_lo32, ei_sx (by omega)])
  all_goals try (rw [f9]; bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · rw [ei_lo32]; iframe
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc with N1
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with N0
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K1
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K2
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K3
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K4
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K5
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc with K0
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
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
  have v2 : v 2 = x 2 - 96 := by rw [← hv]; sl_simp <;> exact f2
  have v10 : v 10 = x 2 - 96 := by rw [← hv]; sl_simp <;> exact f2
  have v11 : v 11 = x 10 := by rw [← hv]; sl_simp <;> exact f8
  have v8 : v 8 = x 10 := by rw [← hv]; sl_simp <;> exact f8
  have v9 : v 9 = x1 10 := by rw [← hv]; sl_simp; exact f9
  have v1 : v 1 = &expect_ident+0xe8#64 := by rw [← hv]; sl_simp
  have vA : Clobbers x v eiL := by rw [← hv]; eclobu fA
  iapply lex_spec (x := v) (f := g) v0 v3 (by rw [v2]; bv_omega) (by rw [v2]; bv_omega)
    (by rw [v10]; bv_omega) (by rw [v11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K A48 S19 S18 S9 S8 S1 K0 K1 K2 K3 K4 K5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [v2, show x 2 - 96 - 1536 = x 2 - 1632 by bv_omega]; iexact Hs
  · rw [v10]; iexact H6
  · rw [v11]; iexact HL
  simp only [lexK]
  rw [v1, v10, v11, v2, show x 2 - 96 - 1536 = x 2 - 1632 by bv_omega]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 96 := by rw [hc' 2 (by decide), v2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), v8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), v3]
  have e9 : x' 9 = x1 10 := by rw [hc' 9 (by decide), v9]
  have eA : Clobbers x x' eiL :=
    vA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&expect_ident+0xe8#64 &&& 18446744073709551614#64 : BitVec 64) = &expect_ident+0xe8#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc with T1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T0
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2b
  all_goals try (rw [e8]; bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc with N1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with N0
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc with S18
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc with S9
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w eiL := by rw [← hw]; eclobu eA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp)
  iapply K $$ %w %f' %((bs.drop t1.off).take t1.len)
    %⟨hC, FKeep.trans hg hf', by simp; omega, by
      rw [show w 10 = x1 10 by rw [← hw]; sl_simp; exact e9]; intro h0
      have := hmb.2.1; rw [h0] at this; simp at this⟩ []
    [Hs A48 T0 T1 T2 T3 T4 T5 S19 S18 S9 S8 S1] HW [Hfa Hl]
    [HL K0 K1 K2 K3 K4 K5 N0 N1 N2 N3 N4 N5 ND TD]
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp; exact e9]
    unfold cstrQ; isplitr
    · ipureintro; exact fun h => h0b (List.mem_of_mem_drop (List.mem_of_mem_take h))
    iexact HB
  · iapply ei_frame; iframe Hs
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
/-- `40000e6c`: load the next keyword pointer; at the null sentinel, `ei_ok`. -/
theorem ei_e6c {g y : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} {i : Nat}
    (hi : i < 15) (hg : FKeep f g) (hc : eiC x y t1 i)
    (IH : i + 1 < 15 → ∀ y', eiC x y' t1 (i + 1) →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
        WP (AExpr.run ⟨&expect_ident+0x58#64, y', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
      WP (AExpr.run ⟨&expect_ident+0x44#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, h2, h8, h19, h9, h18⟩ := hc
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb HR'
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  have ha : &keywords#64 + BitVec.ofNat 64 (8 * (i + 1)) = y 18 := by
    rw [h18]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  ihave #HE := (show roImg pm ⊢ ptsN (y 18) .discard pm 8 (kwP (i + 1)) from
    ha ▸ kw_tbl (i + 1) (by omega)) $$ HI
  sl_step Hc with HE
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · have hi14 : i = 14 := by
      rcases Nat.lt_or_ge (i + 1) 15 with h | h
      · exact absurd e0 (kw_facts (i + 1) h).2.2.2.2.2
      · omega
    sl_regs w hw
    iapply ei_ok hx0 hgp hsp hsl hal hbs hsrc (y := w) (o := o) (ln := ln) (t1 := t1) (t2 := t2)
      (by rw [← hw]; eclobu hy) (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; exact h8)
      (by rw [← hw]; sl_simp; exact h19) hg $$ HC HΦ Hb HR'
  have hi1 : i + 1 < 15 := by
    rcases Nat.lt_or_ge (i + 1) 15 with h | h
    · exact h
    · exact absurd (by rw [show i + 1 = 15 by omega]; rfl) e0
  ihave #HS := kw_str (pm := pm) (i + 1) hi1 $$ HI
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers x u eiL := by rw [← hu]; eclobu hy
  iapply strlen_spec u g .discard pm hpm (kw (i + 1)) (by rw [← hu]; sl_simp; try exact hy0) Φ $$ Hc [] [-]
  · rw [show u 10 = kwP (i + 1) by rw [← hu]; sl_simp]; iexact HS
  iintro - %x3 %⟨hc3, -⟩
  rw [show u 1 &&& ~~~1#64 = &expect_ident+0x58#64 by rw [← hu]; sl_simp; try rfl]
  iapply IH hi1 x3 ⟨uA.trans (hc3.mono fun j hj => by
      simp only [eiL, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega),
    by rw [hc3 2 (by decide), ← hu]; sl_simp; exact h2,
    by rw [hc3 8 (by decide), ← hu]; sl_simp; exact h8,
    by rw [hc3 19 (by decide), ← hu]; sl_simp; exact h19,
    by rw [hc3 9 (by decide), ← hu]; sl_simp,
    by rw [hc3 18 (by decide), ← hu]; sl_simp; rw [h18]; apply BitVec.eq_of_toNat_eq
       simp [BitVec.toNat_add]; omega⟩ $$ HC HΦ Hb HR'

set_option maxHeartbeats 16000000 in
/-- `40000e80`: compare the identifier with keyword `i`. -/
theorem ei_e80 {g y : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} {i : Nat}
    (hi : i < 15) (hc : eiC x y t1 i)
    (H6 : ∀ y', eiC x y' t1 i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
        WP (AExpr.run ⟨&expect_ident+0x44#64, y', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
      WP (AExpr.run ⟨&expect_ident+0x58#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, h2, h8, h19, h9, h18⟩ := hc
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb HR'
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HS := kw_str (pm := pm) i hi $$ HI
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    iapply H6 w ⟨by rw [← hw]; eclobu hy, by rw [← hw]; sl_simp; exact h2,
      by rw [← hw]; sl_simp; exact h8, by rw [← hw]; sl_simp; exact h19,
      by rw [← hw]; sl_simp; exact h9, by rw [← hw]; sl_simp; exact h18⟩ $$ HC HΦ Hb HR'
  ihave ⟨K, F, HW, HV, HL, H1, H2⟩ := HR'
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  sl_step Hc with K1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave H1 := tokAt_eq.2 $$ [K0 K1 K2 K3 K4 K5 KD]
  · isplitr; · ipureintro; exact ht1
    iframe
  sl_regs z hz
  have zA : Clobbers x z eiL := by rw [← hz]; eclobu hy
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop t1.off) (kw i)
    (by rw [← hz]; sl_simp; try exact hy0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 t1.off by rw [← hz]; sl_simp]
    iapply cstr_dropQ t1.off (by omega); iexact Hb
  · rw [show z 11 = kwP i by rw [← hz]; sl_simp; exact h9]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &expect_ident+0x70#64 by rw [← hz]; sl_simp; try rfl]
  have fA : Clobbers x x4 eiL := zA.trans (hc4.mono fun j hj => by
    simp only [eiL, cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have f2 : x4 2 = x 2 - 96 := by rw [hc4 2 (by decide), ← hz]; sl_simp; exact h2
  have f8 : x4 8 = x 10 := by rw [hc4 8 (by decide), ← hz]; sl_simp; exact h8
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    iapply H6 w ⟨by rw [← hw]; eclobu fA, by rw [← hw]; sl_simp; exact f2,
      by rw [← hw]; sl_simp; exact f8,
      by rw [← hw]; sl_simp; rw [hc4 19 (by decide), ← hz]; sl_simp; exact h19,
      by rw [← hw]; sl_simp; rw [hc4 9 (by decide), ← hz]; sl_simp; exact h9,
      by rw [← hw]; sl_simp; rw [hc4 18 (by decide), ← hz]; sl_simp; exact h18⟩
      $$ HC HΦ Hb [K F HW HV HL H1 H2]
    · simp only [eiR]; iframe
  sl_regs w hw
  ihave ⟨Hs, -⟩ := F
  iapply ei_err hx0 hgp hsp hsl hal hbs hsrc (y := w) (by rw [← hw]; eclobu fA)
    (by rw [← hw]; sl_simp; exact f2) (by rw [← hw]; sl_simp; exact f8) $$ HC HΦ Hb Hs HV HW H1

/-- The keyword scan, from keyword `i`. -/
theorem ei_loop {g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} (hg : FKeep f g) :
    ∀ k i y, i + k = 14 → eiC x y t1 i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiR x f Φ fa src bs o ln t1 t2 -∗
        WP (AExpr.run ⟨&expect_ident+0x58#64, y, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i y hk hc
    exact ei_e80 hx0 hgp hsp hsl hal hbs hsrc (by omega) hc fun y' hc' =>
      ei_e6c hx0 hgp hsp hsl hal hbs hsrc (by omega) hg hc' fun h => absurd h (by omega)
  | succ k ih =>
    intro i y hk hc
    exact ei_e80 hx0 hgp hsp hsl hal hbs hsrc (by omega) hc fun y' hc' =>
      ei_e6c hx0 hgp hsp hsl hal hbs hsrc (by omega) hg hc' fun _ y2 => ih (i + 1) y2 (by omega)

set_option maxHeartbeats 16000000 in
/-- `expect_ident(c)` at `40000e28`: on an identifier, a fresh copy of its name; otherwise a
syntax error. -/
theorem expect_ident_spec :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiK x f Φ fa src bs -∗
      slots (x 2 - 1632) 204 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&expect_ident#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb K Hsl HW HV HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨Hs, H6, A48, ⟨%a0, S19⟩, ⟨%a1, S18⟩, ⟨%a2, S9⟩, ⟨%a3, S8⟩, ⟨%a4, S1⟩⟩ := ei_unframe (x 2) $$ Hsl
  sl_step Hc with K0a
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc with S18
  all_goals try bv_omega
  sl_step Hc with S19
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    iapply ei_err hx0 hgp hsp hsl hal hbs hsrc (y := w) (t1 := t1)
      (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x eiL))
      (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp) $$ HC HΦ Hb Hs HV HW [K0 K1 K2 K3 K4 K5 KD]
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  sl_step Hc
  sl_step Hc with K2a
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_regs w hw
  iapply ei_loop hx0 hgp hsp hsl hal hbs hsrc (o := o) (ln := ln) (t1 := t1) (t2 := t2) FKeep.rfl' 14 0 w rfl
    ⟨by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x eiL), by rw [← hw]; sl_simp; bv_omega,
     by rw [← hw]; sl_simp, by rw [← hw]; sl_simp; rw [ei_lo32], by rw [← hw]; sl_simp; rfl,
     by rw [← hw]; sl_simp; rfl⟩ $$ HC HΦ Hb [K Hs H6 A48 S19 S18 S9 S8 S1 HW HV HL K0 K1 K2 K3 K4 K5 KD H2]
  simp only [eiR, eiFr]; iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
  iframe

end eid

end JuicySteak.Sep
