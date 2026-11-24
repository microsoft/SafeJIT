/-
`primary_postfix`'s identifier atoms (`40001f64`): the keyword scan, the `function` check,
local resolution and the global fallback.
-/
import SafeJIT.RV.Sep.Intf.CompPPId
import SafeJIT.RV.Sep.Intf.CompPPLoop
import SafeJIT.RV.Sep.Intf.CompObjLit

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.global_index_spec.Stmt]
variable [Holds SafeJIT.Sep.memcpy_spec.Stmt]
variable [Holds SafeJIT.Sep.object_literal_spec.Stmt]
variable [Holds SafeJIT.Sep.pp_acc.Stmt]
variable [Holds SafeJIT.Sep.pp_adv1ffc.Stmt]
variable [Holds SafeJIT.Sep.pp_arr.Stmt]
variable [Holds SafeJIT.Sep.pp_false.Stmt]
variable [Holds SafeJIT.Sep.pp_join.Stmt]
variable [Holds SafeJIT.Sep.pp_none.Stmt]
variable [Holds SafeJIT.Sep.pp_null.Stmt]
variable [Holds SafeJIT.Sep.pp_num.Stmt]
variable [Holds SafeJIT.Sep.pp_paren.Stmt]
variable [Holds SafeJIT.Sep.pp_se_lit.Stmt]
variable [Holds SafeJIT.Sep.pp_se_un.Stmt]
variable [Holds SafeJIT.Sep.pp_str.Stmt]
variable [Holds SafeJIT.Sep.pp_true.Stmt]
variable [Holds SafeJIT.Sep.pp_undef.Stmt]
variable [Holds SafeJIT.Sep.strlen_spec.Stmt]
variable [Holds SafeJIT.Sep.strncmp_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
open Em

omit G HG in
theorem fnE_img : (postText.drop 600).take
    ((cMsg "function expressions / closures are not supported").length + 1) =
    cMsg "function expressions / closures are not supported" ++ [0] := by
  decide +kernel

/-- The registers while `primary_postfix` scans the keywords: `s1` holds keyword `i` and `s2`
the next table entry; `s3`/`s4` are the token's length and start. -/
def KWI (x f v g : Nat → BitVec 64) (src : Addr) (off ln i : Nat) : Prop :=
  PPR x v ∧ FB f g ∧ v 19 = (BitVec.ofNat 32 ln).signExtend 64 ∧ v 20 = src + BitVec.ofNat 64 off ∧
    v 9 = kwP i ∧ v 18 = &keywords+0x8#64 + BitVec.ofNat 64 (8 * i)

omit HG in
theorem locArr_get (s : Addr) : ∀ (ls : List Loc) (i j : Nat) (hj : j < ls.length),
    locArr s i ls ⊢ entAt (lcE s (i + j)) ls[j] ∗ (entAt (lcE s (i + j)) ls[j] -∗ locArr s i ls)
  | [], _, _, hj => absurd hj (by simp)
  | l :: ls, i, 0, _ => by
    simp only [locArr, List.getElem_cons_zero, Nat.add_zero]
    iintro ⟨H1, H2⟩; iframe H1; iintro H1; iframe
  | l :: ls, i, j + 1, hj => by
    simp only [locArr, List.getElem_cons_succ]
    rw [show i + (j + 1) = (i + 1) + j by omega]
    iintro ⟨H1, H2⟩
    ihave ⟨H, K⟩ := locArr_get s ls (i + 1) j (by simp at hj; omega) $$ H2
    iframe H; iintro H; iframe H1; iapply K; iexact H

/-- Local `j` of the parser state, to read. -/
theorem pSt_loc {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} (j : Nat)
    (hj : j < ls.length) :
    pSt c src bs s e ls ⊢ ⌜LocOk ls e.nlocals⌝ ∗ entAt (lcE s j) ls[j] ∗
      □ cstrQ ls[j].p .discard rwPerm ls[j].name ∗ (entAt (lcE s j) ls[j] -∗ pSt c src bs s e ls) := by
  refine pSt_eq.1.trans ?_
  simp only [psRest, lcAt]
  iintro ⟨HT, Hfs, HE, Hcs, %hok, HA, HSl, HC1, HC2, HSd, #HN⟩
  ihave ⟨H, K⟩ := locArr_get s ls 0 j hj $$ HA
  rw [Nat.zero_add]
  ihave #Hn := (BigSepL.bigSepL_lookup (Φ := fun _ l => cstrQ l.p .discard rwPerm l.name)
    (List.getElem?_eq_getElem hj)) $$ HN
  isplitr; · ipureintro; exact hok
  iframe H
  isplitr; · imodintro; iexact Hn
  iintro H
  iapply pSt_eq.2; simp only [psRest, lcAt]
  ihave HA := K $$ H
  iframe
  isplitr
  · ipureintro; exact hok
  iexact HN

omit G HG in
theorem dec_j {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ 1024) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 j + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (j - 1) := by
  rw [show BitVec.ofNat 64 j + 0xffffffffffffffff#64 = BitVec.ofNat 64 (j - 1) by bv_omega,
    ei_sx1 (by omega)]

/-- The registers while `primary_postfix` scans the locals from the top: `s2 = j`, `s1` points
to local `j`, `s5 = fs`, `s6 = -1`. -/
def LRI (x f v g : Nat → BitVec 64) (src s : Addr) (off ln j : Nat) : Prop :=
  PPR x v ∧ FB f g ∧ v 19 = (BitVec.ofNat 32 ln).signExtend 64 ∧ v 20 = src + BitVec.ofNat 64 off ∧
    v 21 = s ∧ v 22 = 0xffffffffffffffff#64 ∧ v 18 = BitVec.ofNat 64 j ∧ v 9 = lcE s j

omit G HG in
theorem ex_sw (y : BitVec 32) : (y.setWidth 64).extractLsb' 0 32 = y := by bv_decide

omit G HG in
theorem ex_sw2 (a b : BitVec 32) : (a.setWidth 64 ||| b.setWidth 64 <<< 32#6).extractLsb' 0 32 = a := by
  bv_decide

omit HG in
theorem entAt_eq (a : Addr) (l : Loc) : entAt a l ⊣⊢
    ptsN a (.own 1) rwPerm 8 l.p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.name.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 l.slot) ∗ (ptsN (a + 16#64) (.own 1) rwPerm 4 l.dep ∗
    ∃ w : BitVec 32, ptsN (a + 20#64) (.own 1) rwPerm 4 w) := .rfl

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40001f74`: `syntax_error("unexpected '%.*s'", len, start)`. -/
theorem pp_e1f74 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ WP (AExpr.run ⟨&primary_postfix+0x84c#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb ⟨Hlo, -, HW, -, HV, -, -⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [1, 10, 11, 12] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12])
  iapply pp_se_un hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) (off := off)
    (by rw [wA 2 (by decide)]; exact R.2.1) (by rw [wA 0 (by decide)]; exact hv0)
    (by rw [wA 3 (by decide)]; exact hv3) (by rw [← hw]; sl_simp; try rfl)
    (by rw [← hw]; sl_simp; exact h20) hoff $$ HC HΦ Hb HV Hlo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40001fd0`: a token `function` is rejected; anything else is unexpected. -/
theorem pp_fn1fd0 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ WP (AExpr.run ⟨&primary_postfix+0x8b4#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb HB
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HS := kw_str (pm := pm) 3 (by decide) $$ HI
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pp_e1f74 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide))
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff $$ HC HΦ Hb HB
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z [1, 10, 11, 12, 15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12, 15])
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop off) (kw 3)
    (by rw [zA 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 off by rw [← hz]; sl_simp; exact h20]
    iapply cstr_dropQ off hoff; iexact Hb
  · rw [show z 11 = kwP 3 by rw [← hz]; sl_simp; rfl]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &primary_postfix+0x8d0#64 by rw [← hz]; sl_simp; try rfl]
  have fA : Clobbers v x4 (1 :: callerSaved) := (zA.mono (by decide)).trans (hc4.mono (by decide))
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
    iapply pp_e1f74 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide))
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff $$ HC HΦ Hb HB
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
  ihave ⟨Hlo, -, HW, -, HV, -, -⟩ := HB
  iapply pp_se_lit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) 600 _
    (by rw [wA 2 (by decide)]; exact R.2.1) (by rw [wA 0 (by decide)]; exact hv0)
    (by rw [wA 3 (by decide)]; exact hv3) (by rw [← hw]; sl_simp; try rfl) fnE_img (by unfold postTextLen; omega)
    (by decide) (by decide) (by decide) $$ HC HΦ HV Hlo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400020e0`: not a local — copy the name and look it up as a global. -/
theorem pp_glob {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x958#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hl30 : ln ≤ 2 ^ 30 := by omega
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨Hlo, Hs⟩ := (pp_carve 178 (by omega) hsl).1 $$ Hlo
  ihave ⟨Hs, H18⟩ := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * 178)) (b := x 2 - 160 - 144) 160 18
    (by bv_omega)).1 $$ Hs
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have z2 : z 2 = x 2 - 160 := by rw [← hz]; sl_simp; exact R.2.1
  have zA : Clobbers v z [1, 10] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10])
  have hxs : xmSize (z 10) = ln + 1 := by
    have : z 10 = BitVec.ofNat 64 (ln + 1) := by
      rw [← hz]; sl_simp; rw [h19, ei_sx (by omega), ← BitVec.ofNat_add, ei_sx1 (by omega)]
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; simp; omega
  iapply xmalloc_spec (x := z) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by rw [zA 0 (by decide)]; exact hv0) (by rw [zA 3 (by decide)]; exact hv3) (by rw [z2]; bv_omega)
    hpm $$ Hc HRo HΦ [H18] Hos HSt He HA
  · iapply slots_mv (by rw [z2]) $$ H18
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [show z 1 &&& 18446744073709551614#64 = &primary_postfix+0x960#64 by rw [← hz]; sl_simp; try rfl, hxs]
  have eA : Clobbers v x1 (1 :: callerSaved) := (zA.mono (by decide)).trans (hc1.mono (by decide))
  ihave Hs := (slots_split (a := x 2 - 160 - BitVec.ofNat 64 (8 * 178)) (b := x 2 - 160 - 144) 160 18
    (by bv_omega)).2 $$ [Hs H18]
  · iframe Hs; iapply slots_mv (by rw [z2]) $$ H18
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave HB := (show bytesAt (x1 10) rwPerm (List.replicate (ln + 1) 0) ⊢
    bytesAt (x1 10) rwPerm (List.replicate ln 0 ++ [0]) by
      rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave #HT := cstr_sub off ln (by omega) $$ Hb
  have hnl : ((bs.drop off).take ln).length = ln := by simp; omega
  iapply memcpy_spec w g .discard rwPerm rwPerm rfl rfl rfl ((bs.drop off).take ln)
    (List.replicate ln 0) (by simp; omega) (by simp; omega)
    (by rw [← hw]; sl_simp; rw [eA 19 (by decide), h19, ei_sx (by omega), hnl])
    (by rw [← hw]; sl_simp; rw [eA 0 (by decide)]; exact hv0) Φ $$ Hc [] [HB] [-]
  · rw [show w 11 = src + BitVec.ofNat 64 off by rw [← hw]; sl_simp; rw [eA 20 (by decide)]; exact h20]
    iexact HT
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact HB
  iintro - HB %x5 %hc5
  rw [show w 1 &&& ~~~1#64 = &primary_postfix+0x970#64 by rw [← hw]; sl_simp; try rfl]
  rw [show w 10 = x1 10 by rw [← hw]; sl_simp]
  have wA : Clobbers v w (1 :: 9 :: callerSaved) := by rw [← hw]; eclobu (eA.mono (by decide))
  have fA : Clobbers v x5 (1 :: 9 :: callerSaved) := wA.trans (hc5.mono (by decide))
  have f9 : x5 9 = x1 10 := by rw [hc5 9 (by decide)]; rw [← hw]; sl_simp
  have f19 : x5 19 = BitVec.ofNat 64 ln := by rw [fA 19 (by decide), h19, ei_sx (by omega)]
  rw [List.length_replicate]
  ihave HZ := (show bytesAt (x1 10 + BitVec.ofNat 64 ln) rwPerm [0] ⊢
    ptsN (x1 10 + BitVec.ofNat 64 ln) (.own 1) rwPerm 1 0#8 by rw [ptsN_eq_bytes]; rfl) $$ HZ
  sl_step Hc
  sl_step Hc with HZ
  all_goals try (rw [f9, f19])
  sl_step Hc
  sl_step Hc
  rw [show BitVec.extractLsb' 0 8 (x5 0) = 0#8 by rw [fA 0 (by decide), hv0]; rfl]
  ihave HZ := (show ptsN (x1 10 + BitVec.ofNat 64 ln) (.own 1) rwPerm 1 0#8 ⊢
    bytesAt (x1 10 + BitVec.ofNat 64 ((bs.drop off).take ln).length) rwPerm [0] by
      rw [hnl, ptsN_eq_bytes]; rfl) $$ HZ
  ihave HB := (bytesQ_append ((bs.drop off).take ln) [0] (x1 10)).2 $$ [HB HZ]
  · iframe
  imod bytesQ_persist _ _ _ $$ HB with #HB
  ihave %h0b := (show cstrQ src .discard rwPerm bs ⊢ ⌜0 ∉ bs⌝ by
    unfold cstrQ; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Hb
  sl_regs y hy
  have yA : Clobbers v y (1 :: 9 :: 19 :: callerSaved) := by rw [← hy]; eclobu (fA.mono (by decide))
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  iapply global_index_spec (x := y) (f := g) (Φ := Φ) (pm := pm)
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3)
    (by rw [y2]; bv_omega) (by rw [y2]; unfold giW; bv_omega) $$ HR HΦ [] [Hs] HG HW [-]
  · rw [show y 10 = x1 10 by rw [← hy]; sl_simp; exact f9]
    unfold gName; iexists rwPerm, (bs.drop off).take ln
    isplitr; · ipureintro; rfl
    unfold cstrQ; isplitr
    · ipureintro; exact fun h => h0b (List.mem_of_mem_drop (List.mem_of_mem_take h))
    iexact HB
  · rw [y2]; unfold giW; iexact Hs
  simp only [giK]
  iintro %x' %i %⟨hc', h10', hi⟩ Hs HG HW
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x980#64 by rw [← hy]; sl_simp; try rfl]
  have gA : Clobbers v x' (1 :: 9 :: 19 :: callerSaved) := yA.trans (hc'.mono (by decide))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: 9 :: 18 :: 19 :: 21 :: callerSaved) := by
    rw [← hu]; eclobu (gA.mono (by decide))
  iapply pp_join hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (kd := 2#32) (i := i)
    (ppr_cl R uA (by decide)) hF (by rw [← hu]; sl_simp; rw [gA 0 (by decide), hv0]; rfl) (by rw [← hu]; sl_simp; exact h10')
    (by rw [show lvW 2#32 = 0 by decide]; exact ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩)
    ⟨by omega, Or.inr (Or.inr (Or.inl rfl)), fun h => absurd h (by decide), fun _ => hi⟩ (by decide)
    $$ HC HΦ Hb HPI [Hlo Hs HFr HW HG HV HN K] HP
  simp only [ppBd]; iframe
  iapply (pp_carve 178 (by omega) hsl).2; iframe Hlo
  rw [y2]; unfold giW; iexact Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400020c8`: local `j` matches — load its slot. -/
theorem pp_lf {v g : Nat → BitVec 64} {off ln j : Nat} (hc : LRI x f v g src s off ln j)
    (hj : j < ls.length) (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x940#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h19, h20, h21, h22, h18, h9⟩ := hc
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%hok, HE, -, KP⟩ := pSt_loc j hj $$ HP
  have hsl' : ls[j].slot < e.nlocals := (hok.2.2 _ (List.getElem_mem hj)).1
  have hj' : ls.length ≤ 1024 := hok.1
  have hnl := hok.2.1
  ihave ⟨E0, E1, E2, E3⟩ := (entAt_eq (lcE s j) ls[j]).1 $$ HE
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with E2
  all_goals try (rw [h21, h18, R.r0 hx0, show (0 : BitVec 64) + 24#64 = 24#64 from rfl]; bv_omega)
  ihave HP := KP $$ [E0 E1 E2 E3]
  · iapply (entAt_eq _ _).2; iframe
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [15, 18, 21] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15, 18, 21])
    iapply pp_join hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (kd := 1#32) (i := ls[j].slot)
      (ppr_cl R wA (by decide)) hF (by rw [← hw]; sl_simp; try (rw [R.r0 hx0]; rfl))
      (by rw [← hw]; sl_simp; rw [ei_sx (by omega)])
      (by rw [show lvW 1#32 = 0 by decide]; exact ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩)
      ⟨by omega, Or.inr (Or.inl rfl), fun _ => hsl', fun h => absurd h (by decide)⟩ (by decide)
      $$ HC HΦ Hb HPI HB HP
  sl_regs w hw
  have wA : Clobbers v w [15, 18, 21] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15, 18, 21])
  iapply pp_glob hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hinv
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
    $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400020a0`: step to the previous local; past the first, the global fallback. -/
theorem pp_ldec {v g : Nat → BitVec 64} {off ln j : Nat} (hc : LRI x f v g src s off ln j)
    (hj : j < ls.length) (hj' : ls.length ≤ 1024) (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length)
    (IH : 0 < j → ∀ v', LRI x f v' g src s off ln (j - 1) →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x924#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x918#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h19, h20, h21, h22, h18, h9⟩ := hc
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [9, 18] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18])
    iapply pp_glob hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI HB HP
  have hj0 : 0 < j := by
    refine Nat.pos_of_ne_zero fun h0 => e0 ?_
    subst h0; rw [h18, h22]; decide
  sl_regs w hw
  have wA : Clobbers v w [9, 18] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18])
  iapply IH hj0 w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
    by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21,
    by rw [wA 22 (by decide)]; exact h22, by rw [← hw]; sl_simp; rw [h18, dec_j hj0 (by omega)],
    by rw [← hw]; sl_simp; rw [h9]; bv_omega⟩ $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400020ac`: compare the identifier with local `j`. -/
theorem pp_lh {v g : Nat → BitVec 64} {off ln j : Nat} (hc : LRI x f v g src s off ln j)
    (hj : j < ls.length) (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length)
    (D : ∀ v', LRI x f v' g src s off ln j →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x918#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x924#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h19, h20, h21, h22, h18, h9⟩ := id hc
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%hok, HE, #HN, KP⟩ := pSt_loc j hj $$ HP
  ihave ⟨E0, E1, E2, E3⟩ := (entAt_eq (lcE s j) ls[j]).1 $$ HE
  sl_step Hc
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc
  sl_cases e0
  · ihave HP := KP $$ [E0 E1 E2 E3]
    · iapply (entAt_eq _ _).2; iframe
    sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply D w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21,
      by rw [wA 22 (by decide)]; exact h22, by rw [wA 18 (by decide)]; exact h18,
      by rw [wA 9 (by decide)]; exact h9⟩ $$ HC HΦ Hb HPI HB HP
  sl_step Hc
  all_goals try (rw [h9]; bv_omega)
  ihave HP := KP $$ [E0 E1 E2 E3]
  · iapply (entAt_eq _ _).2; iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z [1, 10, 11, 12, 15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12, 15])
  iapply strncmp_spec z g .discard .discard rwPerm rwPerm rfl rfl ls[j].name (bs.drop off)
    (by rw [zA 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = ls[j].p by rw [← hz]; sl_simp]; iexact HN
  · rw [show z 11 = src + BitVec.ofNat 64 off by rw [← hz]; sl_simp; exact h20]
    iapply cstr_dropQ off (by omega); iexact Hb
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &primary_postfix+0x93c#64 by rw [← hz]; sl_simp; try rfl]
  have fA : Clobbers v x4 (1 :: callerSaved) := (zA.mono (by decide)).trans (hc4.mono (by decide))
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
    iapply D w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21,
      by rw [wA 22 (by decide)]; exact h22, by rw [wA 18 (by decide)]; exact h18,
      by rw [wA 9 (by decide)]; exact h9⟩ $$ HC HΦ Hb HPI HB HP
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
  iapply pp_lf hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) ⟨ppr_cl R wA (by decide), hF,
      by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21,
      by rw [wA 22 (by decide)]; exact h22, by rw [wA 18 (by decide)]; exact h18,
      by rw [wA 9 (by decide)]; exact h9⟩ hj hinv hoff $$ HC HΦ Hb HPI HB HP

/-- The locals scan, from local `j` down. -/
theorem pp_lloop {g : Nat → BitVec 64} {off ln : Nat} (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length)
    (hj' : ls.length ≤ 1024) :
    ∀ j v, j < ls.length → LRI x f v g src s off ln j →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x924#64, v, g⟩) {{ Φ }} := by
  intro j
  induction j with
  | zero =>
    intro v hj hc
    exact pp_lh hx0 hgp hsp hsl hal hals hbs hsrc hn hc hj hinv hoff fun v' hc' =>
      pp_ldec hx0 hgp hsp hsl hal hals hbs hsrc hn hc' hj hj' hinv hoff fun h => absurd h (by omega)
  | succ j ih =>
    intro v hj hc
    exact pp_lh hx0 hgp hsp hsl hal hals hbs hsrc hn hc hj hinv hoff fun v' hc' =>
      pp_ldec hx0 hgp hsp hsl hal hals hbs hsrc hn hc' hj hj' hinv hoff fun _ v2 => ih v2 (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40002080`: start the locals scan at the last one (`a5 = nnames`, `s5 = fs`). -/
theorem pp_l2080 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (h21 : v 21 = s) (h15 : v 15 = (BitVec.ofNat 32 ls.length).signExtend 64)
    (hj' : ls.length ≤ 1024) (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x8f8#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [18] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [18])
    iapply pp_glob hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI HB HP
  have hL : 0 < ls.length := by
    refine Nat.pos_of_ne_zero fun h0 => e0 ?_
    rw [h15, h0]; decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 14, 18, 22] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 14, 18, 22])
  iapply pp_lloop hx0 hgp hsp hsl hal hals hbs hsrc hn hinv hoff hj' (ls.length - 1) w (by omega)
    ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 21 (by decide)]; exact h21,
      by rw [← hw]; sl_simp; try (rw [hv0]; rfl),
      by rw [← hw]; sl_simp; rw [h15, ei_sx (by omega), dec_j hL hj'],
      by rw [← hw]; sl_simp; rw [h21, h15, ei_sx (by omega)]; bv_omega⟩ $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001ffc`: an identifier — a local, else a global. -/
theorem pp_id {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x8e0#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, ⟨H6, HSp, HFr⟩, HW, HG, HV, HN, K⟩ HP
  ihave ⟨HT, Hfs, HE, Hcs, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hok, HA, HSl, HCnt, HX⟩ := (show lcAt s ls e.nlocals ⊢ iprop(⌜LocOk ls e.nlocals⌝ ∗
    locArr s 0 ls ∗ slots (lcE s ls.length) (3 * (1024 - ls.length)) ∗
    ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
    (ptsN (s + 24660#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.nlocals) ∗
    (∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd) ∗
    □ ([∗list] l ∈ ls, cstrQ l.p .discard rwPerm l.name))) from .rfl) $$ HX
  ihave ⟨%o, %ln', %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, -⟩ := tokAt_eq.1 $$ H1
  iapply pp_adv1ffc hx0 hgp hsp hsl hal hbs R hals (cnt := BitVec.ofNat 32 ls.length)
    $$ HC HΦ Hb Hlo H6 HSp HW HV HL [K0 K1 K2 K3 K4 K5] H2 Hfs HCnt
  · iexists _, _, _, _, _, _; iframe
  iintro %w %g1 %⟨hw, hg1, hw21, hw15⟩ Hlo H6 HSp HW HV HT Hfs HCnt
  iapply pp_l2080 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R hw (by decide))
    (hF.keep hg1) hinv (by rw [hw 19 (by decide)]; exact h19) (by rw [hw 20 (by decide)]; exact h20)
    hw21 hw15 hok.1 hoff $$ HC HΦ Hb HPI [Hlo H6 HSp HFr HW HG HV HN K] [HT Hfs HE Hcs HA HSl HCnt HX]
  · simp only [ppBd, ppFr]; iframe
  iapply pSt_eq.2; iframe HT; simp only [psRest, lcAt]; iframe
  ipureintro; exact hok

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001f9c`: load the next keyword pointer; at the null sentinel, `pp_id`. -/
theorem pp_kw9c {v g : Nat → BitVec 64} {off ln i : Nat} (hi : i < 15) (hc : KWI x f v g src off ln i)
    (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length)
    (IH : i + 1 < 15 → ∀ v', KWI x f v' g src off ln (i + 1) →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x898#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x880#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h19, h20, h9, h18⟩ := hc
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  have ha : &keywords#64 + BitVec.ofNat 64 (8 * (i + 1)) = v 18 := by
    rw [h18]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  ihave #HE := (show roImg pm ⊢ ptsN (v 18) .discard pm 8 (kwP (i + 1)) from
    ha ▸ kw_tbl (i + 1) (by omega)) $$ HI
  sl_step Hc with HE
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [9, 18] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18])
    iapply pp_id hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide)) hF hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI HB HP
  have hi1 : i + 1 < 15 := by
    rcases Nat.lt_or_ge (i + 1) 15 with h | h
    · exact h
    · exact absurd (by rw [show i + 1 = 15 by omega]; rfl) e0
  ihave #HS := kw_str (pm := pm) (i + 1) hi1 $$ HI
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u [1, 9, 10, 18] := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v [1, 9, 10, 18])
  iapply strlen_spec u g .discard pm hpm (kw (i + 1)) (by rw [uA 0 (by decide)]; exact hv0) Φ $$ Hc [] [-]
  · rw [show u 10 = kwP (i + 1) by rw [← hu]; sl_simp]; iexact HS
  iintro - %x3 %⟨hc3, -⟩
  rw [show u 1 &&& ~~~1#64 = &primary_postfix+0x894#64 by rw [← hu]; sl_simp; try rfl]
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: 9 :: 18 :: callerSaved) :=
    by rw [← hw]; eclobu ((uA.mono (by decide)).trans (hc3.mono (by decide)) : Clobbers v x3 (1 :: 9 :: 18 :: callerSaved))
  iapply IH hi1 w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
    by rw [wA 20 (by decide)]; exact h20,
    by rw [← hw]; sl_simp; rw [hc3 9 (by decide), ← hu]; sl_simp,
    by rw [← hw]; sl_simp; rw [hc3 18 (by decide), ← hu]; sl_simp; rw [h18]; apply BitVec.eq_of_toNat_eq
       simp [BitVec.toNat_add]; omega⟩ $$ HC HΦ Hb HPI HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001fb4`: compare the identifier with keyword `i`. -/
theorem pp_kwb4 {v g : Nat → BitVec 64} {off ln i : Nat} (hi : i < 15) (hc : KWI x f v g src off ln i)
    (hoff : off + ln ≤ bs.length)
    (H9c : ∀ v', KWI x f v' g src off ln i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x880#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x898#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h19, h20, h9, h18⟩ := id hc
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HS := kw_str (pm := pm) i hi $$ HI
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply H9c w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 9 (by decide)]; exact h9,
      by rw [wA 18 (by decide)]; exact h18⟩ $$ HC HΦ Hb HPI HB HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z [1, 10, 11, 12, 15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12, 15])
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop off) (kw i)
    (by rw [zA 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 off by rw [← hz]; sl_simp; exact h20]
    iapply cstr_dropQ off (by omega); iexact Hb
  · rw [show z 11 = kwP i by rw [← hz]; sl_simp; exact h9]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &primary_postfix+0x8b0#64 by rw [← hz]; sl_simp; try rfl]
  have fA : Clobbers v x4 (1 :: callerSaved) := (zA.mono (by decide)).trans (hc4.mono (by decide))
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
    iapply H9c w ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
      by rw [wA 20 (by decide)]; exact h20, by rw [wA 9 (by decide)]; exact h9,
      by rw [wA 18 (by decide)]; exact h18⟩ $$ HC HΦ Hb HPI HB HP
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu fA
  iapply pp_fn1fd0 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide))
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) (by omega) $$ HC HΦ Hb HB

/-- The keyword scan, from keyword `i`. -/
theorem pp_kwloop {g : Nat → BitVec 64} {off ln : Nat} (hinv : e.Inv opn) (hoff : off + ln ≤ bs.length) :
    ∀ k i v, i + k = 14 → KWI x f v g src off ln i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
        WP (AExpr.run ⟨&primary_postfix+0x898#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i v hk hc
    exact pp_kwb4 hx0 hgp hsp hsl hal hals hbs hsrc hn (by omega) hc hoff fun v' hc' =>
      pp_kw9c hx0 hgp hsp hsl hal hals hbs hsrc hn (by omega) hc' hinv hoff fun h => absurd h (by omega)
  | succ k ih =>
    intro i v hk hc
    exact pp_kwb4 hx0 hgp hsp hsl hal hals hbs hsrc hn (by omega) hc hoff fun v' hc' =>
      pp_kw9c hx0 hgp hsp hsl hal hals hbs hsrc hn (by omega) hc' hinv hoff fun _ v2 => ih (i + 1) v2 (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001f64`: not a literal or bracket — an identifier, `function`, or an error. -/
theorem pp_1f64 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x83c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have wA : Clobbers v w [9, 15, 18] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 15, 18])
    iapply pp_kwloop hx0 hgp hsp hsl hal hals hbs hsrc hn hinv hoff 14 0 w rfl
      ⟨ppr_cl R wA (by decide), hF, by rw [wA 19 (by decide)]; exact h19,
       by rw [wA 20 (by decide)]; exact h20, by rw [← hw]; sl_simp; rfl,
       by rw [← hw]; sl_simp; rfl⟩ $$ HC HΦ Hb HPI HB HP
  sl_step Hc
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pp_fn1fd0 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide))
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) (by omega) $$ HC HΦ Hb HB
  sl_regs w hw
  have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
  iapply pp_e1f74 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (ppr_cl R wA (by decide))
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) (by omega) $$ HC HΦ Hb HB

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x828`: `{` (object literal) or identifier. -/
theorem pp_obj828 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x828#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 552 _ lbrace_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x838#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · -- the object literal `{k: v, ...}`
    have h1 := ppW_ge n
    have h2 := ppW_le n
    have hW := ppW_succ hn
    have Rw := ppr_cl R wA (by decide)
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu wA
    have Ry := ppr_cl R yA (by decide)
    have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact Rw.2.2
    iapply object_literal_spec (x := y) (f := g2) (n := n) (Ry.r0 hx0) (Ry.r3 hgp)
      (by rw [Ry.2.1]; bv_omega) (by rw [Ry.2.1]; bv_omega) (by rw [y10]; exact hal) hals hbs hsrc hn
      hinv $$ HPI HC HΦ Hb [Hlo] HW HG HV [HT HX] [HN] [HFr K]
    · iapply slots_mvk (by rw [Ry.2.1]; bv_omega) (by omega) $$ Hlo
    · rw [y10]; iapply pSt_eq.2; iframe
    · rw [y10]; iexact HN
    simp only [ppwK]
    rw [y10, Ry.2.1, show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x994#64 by
      rw [← hy]; sl_simp]
    iintro %x' %f' %e' %⟨hx', hf', hok⟩ Hs HW HG HV HP HN
    sl_step Hc
    have xA : Clobbers v x' (1 :: callerSaved) := pp_cl_ext yA hx' (by decide)
    iapply pp_none hx0 hgp hsp hsl hal hals hbs hsrc hn (v := x') (g := f') (ppr_cl R xA (by decide))
      (hF.keep (hg2.trans hf')) hok $$ HC HΦ Hb HPI [Hs HFr HW HG HV HN K] HP
    simp only [ppBd]; iframe
    iapply slots_mvk (by bv_omega) (by omega) $$ Hs
  iapply pp_1f64 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x75c`: `[` (array literal) or identifier. -/
theorem pp_d1e8c {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x75c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 528 _ lbrk_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x76c#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_regs u hu
    have uA : Clobbers v u (1 :: 18 :: callerSaved) := by rw [← hu]; eclobu (wA.mono (by decide))
    iapply pp_obj828 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g2) (ppr_cl R uA (by decide)) (hF.keep hg2) hinv
      (by rw [uA 19 (by decide)]; exact h19) (by rw [uA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  sl_regs u hu
  have uA : Clobbers v u (1 :: 18 :: callerSaved) := by rw [← hu]; eclobu (wA.mono (by decide))
  iapply pp_arr hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g2) (ppr_cl R uA (by decide)) (hF.keep hg2) hinv
    (by rw [← hu]; sl_simp; (try rw [wA 0 (by decide), R.r0 hx0]); try rfl)
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x6e4`: `(` or the rest. -/
theorem pp_d1e08 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6e4#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 488 _ lpar_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x6f4#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · iapply pp_d1e8c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply pp_paren hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x6d0`: `undefined` or the rest. -/
theorem pp_d1df4 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x6d0#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 472 _ undef_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x6e0#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · iapply pp_undef hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply pp_d1e08 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x10c`: `null` or the rest. -/
theorem pp_d1810 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x10c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 464 _ null_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x11c#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · iapply pp_d1df4 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply pp_null hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0xf8`: `false` or the rest. -/
theorem pp_d17fc {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0xf8#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 456 _ false_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact R.2.2) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x108#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · iapply pp_false hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply pp_d1810 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `&primary_postfix+0x5c`: `true` or the rest (non-literal tokens). -/
theorem pp_d1770 {v g : Nat → BitVec 64} {off ln : Nat} (R : PPR x v) (hF : FB f g) (hinv : e.Inv opn) (h10 : v 10 = x 10)
    (h19 : v 19 = (BitVec.ofNat 32 ln).signExtend 64) (h20 : v 20 = src + BitVec.ofNat 64 off)
    (hoff : off + ln ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&primary_postfix+0x5c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  iapply pp_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 448 _ true_img (by unfold postTextLen; omega) (by decide)
    (ppr_cl R yA (by decide)) (by rw [← hy]; sl_simp; exact h10) (by rw [← hy]; sl_simp; try rfl)
    $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g2 %⟨hw0, hg2⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &primary_postfix+0x68#64 by rw [← hy]; sl_simp]
  have wA : Clobbers v w0 (1 :: callerSaved) := pp_cl_ext (yA.mono (by decide)) hw0 (by decide)
  sl_step Hc
  sl_cases e0
  · iapply pp_d17fc hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
      (by rw [wA 19 (by decide)]; exact h19) (by rw [wA 20 (by decide)]; exact h20) hoff
      $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
    · simp only [ppBd]; iframe
    · iapply pSt_eq.2; iframe
  iapply pp_true hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g2) (ppr_cl R wA (by decide)) (hF.keep hg2) hinv
    $$ HC HΦ Hb HPI [Hlo HFr HW HG HV HN K] [HT HX]
  · simp only [ppBd]; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in

spec_holds pp_spec := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  iintro #HC #HΦ #Hb #HPI HS HW HG HV HP HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, HF⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (b := x 2 - 160)
    (k := ppW n - 24) 20 (by omega) (by bv_omega)).1 $$ HS
  ihave ⟨H6, ⟨%a1, A1⟩, A2, ⟨%a3, A3⟩, ⟨%a4, A4⟩, ⟨%b0, B0⟩, ⟨%b1, B1⟩, ⟨%b2, B2⟩, ⟨%b3, B3⟩, ⟨%b4, B4⟩,
    ⟨%b5, B5⟩, ⟨%b6, B6⟩, ⟨%b7, B7⟩, ⟨%b8, B8⟩⟩ := pp_unframe (x 2) $$ HF
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  ihave ⟨K5a, K5b⟩ := cs_split8 _ _ $$ K5
  sl_step Hc
  sl_step Hc with B6
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with B7
  all_goals try bv_omega
  sl_step Hc with B5
  all_goals try bv_omega
  sl_step Hc with B4
  all_goals try bv_omega
  sl_step Hc with B3
  all_goals try bv_omega
  sl_step Hc with B2
  all_goals try bv_omega
  sl_step Hc with A3
  all_goals try bv_omega
  sl_step Hc with B8
  all_goals try bv_omega
  sl_step Hc with B1
  all_goals try bv_omega
  sl_step Hc with B0
  all_goals try bv_omega
  sl_step Hc with A4
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  ihave K5 := ptsN_join8 _ _ $$ [K5a K5b]
  · iframe
  ihave HB : ppBd x f Φ fa src bs s e opn ls n $$ [Hlo H6 A1 A2 A3 A4 B0 B1 B2 B3 B4 B5 B6 B7 B8 HW HG HV HN K]
  · simp only [ppBd, ppFr, ppLo]; rw [show ppW n - 44 = ppW n - 24 - 20 by omega]
    isplitl [Hlo]; · iexact Hlo
    isplitl [H6 A1 A2 A3 A4 B0 B1 B2 B3 B4 B5 B6 B7 B8]
    · isplitl [H6]; · iexact H6
      isplitl [A1]; · iexists _; iexact A1
      iframe
    iframe
  have hF0 : FB f (updF f 8 t1.num) := FB.upd (fun _ _ => rfl) (Or.inl rfl) _
  sl_step Hc
  sl_cases e0
  · sl_regs v hv
    have R : PPR x v := ⟨by rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x ppL),
      by rw [← hv]; sl_simp; bv_omega, by rw [← hv]; sl_simp⟩
    iapply pp_num hx0 hgp hsp hsl hal hals hbs hsrc hn R (by rw [← hv]; sl_simp) hF0 hinv
      $$ HC HΦ Hb HPI HB HL [K0 K1 K2 K3 K4 K5] H2 HX
    iexists _, _, _, _, _, _; iframe
  sl_step Hc
  sl_step Hc
  sl_cases e1
  · sl_regs v hv
    have R : PPR x v := ⟨by rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x ppL),
      by rw [← hv]; sl_simp; bv_omega, by rw [← hv]; sl_simp⟩
    have hk2 : t1.kind = 2#32 := by
      have := e1; revert this; generalize t1.kind = k; intro h; bv_decide
    icases KD with (%hk | #HS)
    · exact absurd hk2 hk
    iapply pp_str hx0 hgp hsp hsl hal hals hbs hsrc hn R (by rw [← hv]; sl_simp) hF0 hinv
      (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp; rw [ex_sw]) ht1.2
      $$ HC HΦ Hb HPI HS HB HL [K0 K1 K2 K3 K4 K5] H2 HX
    iexists _, _, _, _, _, _; iframe
  sl_regs v hv
  have R : PPR x v := ⟨by rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x ppL),
    by rw [← hv]; sl_simp; bv_omega, by rw [← hv]; sl_simp⟩
  iapply pp_d1770 hx0 hgp hsp hsl hal hals hbs hsrc hn R hF0 hinv (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp; rw [ex_sw2]) (by rw [← hv]; sl_simp) ht1.1
    $$ HC HΦ Hb HPI HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL; iframe H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1

end pp

end SafeJIT.Sep
