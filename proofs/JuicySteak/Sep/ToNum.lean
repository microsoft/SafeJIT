import JuicySteak.Sep.ToStrArr

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit G HG in
theorem cstr_split' : ∀ (l : List Byte), 0 ∈ l → ∃ u rest, 0 ∉ u ∧ l = u ++ 0 :: rest
  | [], h => absurd h (List.not_mem_nil)
  | b :: t, h => by
    by_cases hb : b = 0
    · exact ⟨[], t, List.not_mem_nil, by simp [hb]⟩
    · have ht : 0 ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨u, r, hu, e⟩ := cstr_split' t ht
      refine ⟨b :: u, r, ?_, by simp [e]⟩
      simp only [List.mem_cons, not_or]; exact ⟨fun h => hb h.symm, hu⟩

omit G HG in
/-- The NUL-terminated C string starting at index `i` of `L`. -/
theorem cstr_split (L : List Byte) (i : Nat) (hz : 0 ∈ L.drop i) :
    ∃ u rest, 0 ∉ u ∧ L.drop i = u ++ 0 :: rest := cstr_split' _ hz

/-- The C string at `a + i` inside the bytes `L` at `a`. -/
theorem bytesQ_cstr {a : Addr} {dq : DFrac} {p : Perm} {L u rest : List Byte} {i : Nat} (hi : i ≤ L.length)
    (h : L.drop i = u ++ 0 :: rest) :
    bytesQ a dq p L ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p (u ++ [0]) ∗
      (bytesQ (a + BitVec.ofNat 64 i) dq p (u ++ [0]) -∗ bytesQ a dq p L) := by
  have e1 := bytesQ_split (dq := dq) (p := p) L i a
  rw [Nat.min_eq_left hi, h] at e1
  have e2 := bytesQ_split (dq := dq) (p := p) (u ++ 0 :: rest) (u.length + 1) (a + BitVec.ofNat 64 i)
  rw [show (u ++ 0 :: rest).take (u.length + 1) = u ++ [0] by
    simp [List.take_append, List.take_of_length_le]] at e2
  iintro H
  ihave ⟨H1, H2⟩ := e1.1 $$ H
  ihave ⟨H3, H4⟩ := e2.1 $$ H2
  iframe H3
  iintro H3
  iapply e1.2
  iframe H1
  iapply e2.2
  iframe H3 H4

/-! ## `to_number` (`40008ea0`) -/

/-- `to_number`'s stack: its 6-word frame above `to_string`'s. -/
def tnW (nj : Nat) : Nat := tsW nj + 6

/-- The continuation of `to_number`. -/
abbrev tnK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `to_number`'s frame: scratch, `end`, `s2`'s slot and the saved `s1`, `s0`, `ra`. -/
abbrev tnF (x : Nat → BitVec 64) : IP :=
  iprop(word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The state inside `to_number`'s frame, with the world `W` (by default `rtWorld`). -/
abbrev tnM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (W : IP := rtWorld) : IP :=
  iprop(tnF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tsW nj) ∗ W ∗ joinSt nj ∗
    tnK x f nj Φ)

/-- The runtime's world with the heap replaced by `H`. -/
def tnWorld (H : IP) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ H ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

/-- `tnM` while the bytes `B` of a string are borrowed from the heap. -/
abbrev tnMS (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (B : IP) : IP :=
  tnM x f nj Φ (tnWorld iprop(B -∗ heapInv))

/-- Return the borrowed bytes. -/
theorem tnMS_close {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {B : IP} :
    ⊢ B -∗ tnMS x f nj Φ B -∗ tnM x f nj Φ := by
  iintro Hb ⟨HF, Hl, HW, HJ, K⟩
  unfold tnWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  ihave HH := HH $$ Hb
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR]
  · unfold rtWorld; iexists os; iframe
  isplitl [HJ]; · iexact HJ
  iexact K

/-- Borrow a string's bytes from the heap. -/
theorem tnM_borrow_str {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {q : Addr} {cs : List Byte} :
    ⊢ tnM x f nj Φ -∗ objAt q (.str cs) -∗ ∃ dq, bytesQ (q + 8#64) dq rwPerm (cs ++ [0]) ∗
      tnMS x f nj Φ (bytesQ (q + 8#64) dq rwPerm (cs ++ [0])) := by
  iintro ⟨HF, Hl, HW, HJ, K⟩ #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_borrow_str (LS := []) $$ HH Ho with ⟨%dq, HH, Ht0, Hln, Hb, Hret⟩
  iexists dq
  iframe Hb
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR Ht0 Hln Hret]
  · unfold tnWorld; iexists os; iframe Hos HS He HA HR
    iintro Hb; iapply Hret $$ Ht0 Hln Hb HH
  isplitl [HJ]; · iexact HJ
  iexact K

/-- Borrow fewer bytes. -/
theorem tnMS_mono {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {B B' : IP} :
    ⊢ (B' -∗ B) -∗ tnMS x f nj Φ B -∗ tnMS x f nj Φ B' := by
  iintro Hw ⟨HF, Hl, HW, HJ, K⟩
  unfold tnWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH HR Hw]
  · unfold tnWorld; iexists os; iframe Hos HS He HA HR
    iintro Hb; iapply HH; iapply Hw $$ Hb
  isplitl [HJ]; · iexact HJ
  iexact K

/-- Registers inside `to_number`'s frame. -/
def TN (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ y 2 = x 2 - 48

omit G HG in
theorem tsW_le (nj : Nat) : tsW nj ≤ 32202 := by unfold tsW; omega

omit HG in
theorem tn_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * tnW nj ≤ (x 2).toNat) :
    tnF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tsW nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) := by
  have := tsW_le nj
  iintro ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl⟩
  unfold tnW at hsl ⊢
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (tsW nj + 6))) (b := x 2 - 48) (tsW nj) 6
    (by bv_omega)).2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · icases H1 with ⟨%w, H1⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · icases H2 with ⟨%w, H2⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  simp only [slots]; iempintro

omit G HG in
theorem TN.call {x y z : Nat → BitVec 64} {rs : List Nat} (hy : TN x y) (hc : Clobbers y z rs)
    (hrs : ∀ j, j ∈ rs → j ∈ callerSaved) : TN x z :=
  ⟨hy.1.trans (hc.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrs j hj))))),
   by rw [hc 2 (fun h => by have := hrs 2 h; simp [callerSaved] at this)]; exact hy.2⟩

/-- `"Infinity"`. -/
def infB : List Byte := [73, 110, 102, 105, 110, 105, 116, 121]

omit HG in
theorem rtCtx_inf {pm : Perm} : rtCtx pm ⊢ cstrQ &"Infinity"#64 .discard pm infB := by
  refine rtCtx_ro.trans ((roImg_str 0xc04 infB (by decide +kernel) (by decide)).trans ?_)
  rw [show (&_etext#64 + BitVec.ofNat 64 0xc04 : BitVec 64) = &"Infinity"#64 by decide]
  unfold cstrQ; iintro #H; isplitr; · ipureintro; decide
  iexact H

omit HG in
theorem rtCtx_ninf {pm : Perm} : rtCtx pm ⊢ cstrQ &"-Infinity"#64 .discard pm (45 :: infB) := by
  refine rtCtx_ro.trans ((roImg_str 0xbf4 (45 :: infB) (by decide +kernel) (by decide)).trans ?_)
  rw [show (&_etext#64 + BitVec.ofNat 64 0xbf4 : BitVec 64) = &"-Infinity"#64 by decide]
  unfold cstrQ; iintro #H; isplitr; · ipureintro; decide
  iexact H

omit G HG in
theorem cstr_head {L u rest : List Byte} {i : Nat} (h : L.drop i = u ++ 0 :: rest) :
    L.getD i 0 = (u ++ [0]).getD 0 0 := by
  have : L.getD i 0 = (L.drop i).getD 0 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [this, h]; cases u <;> simp

omit G HG in
theorem cstr_pos {u : List Byte} (h : (u ++ [0]).getD 0 0 ≠ 0) : 0 < u.length := by
  cases u with
  | nil => simp at h
  | cons => simp

omit G HG in
theorem cmp_sub (j : Nat) (hj : j ∈ cmpRegs) : j ∈ callerSaved := by
  simp only [cmpRegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit G HG in
theorem and_mask38 {v : BitVec 64} (h : v.toNat < 2 ^ 38) : v &&& 18446744073709551615#64 >>> 16#6 = v := by
  have : v >>> 38 = 0 := by bv_omega
  revert this; bv_decide

omit G HG in
theorem kind_arr {k : Kind} (h : BitVec.signExtend 64 k.code = 1#64) : k = .arr := by
  cases k
  all_goals simp only [Kind.code] at h
  · exact absurd h (by decide)
  · rfl
  all_goals exact absurd h (by decide)

omit G HG in
theorem kind_str_ne {cs : List Byte} : BitVec.signExtend 64 (Kind.str cs).code ≠ 1#64 := by
  simp only [Kind.code]; decide

section tn
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tnW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 4000000 in
/-- `40008fd4`: the epilogue. -/
theorem tn_ret {y g : Nat → BitVec 64} (hy : TN x y) (hg : FAgS f g) :
    ⊢ textCode -∗ tnM x f nj Φ -∗ WP (AExpr.run ⟨&to_number+0x134#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #Hc ⟨⟨H0, H1, H2, H3, H4, H5⟩, Hl, HW, HJ, K⟩
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [Hl H0 H1 H2 H3 H4 H5] HW HJ
  · ipureintro; exact ⟨by rw [← hz]; restore_clob hy, hg⟩
  · iapply tn_close x nj hsl
    isplitl [H0 H1 H2 H3 H4 H5]
    · isplitl [H0]; · iexact H0
      isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      isplitl [H3]; · iexact H3
      isplitl [H4]; · iexact H4
      iexact H5
    iexact Hl

set_option maxHeartbeats 4000000 in
/-- `40008fd0`: return NaN. -/
theorem tn_nan {y g : Nat → BitVec 64} (hy : TN x y) (hg : FAgS f g) :
    ⊢ textCode -∗ □ numRo -∗ tnM x f nj Φ -∗ WP (AExpr.run ⟨&to_number+0x130#64, y, g⟩) {{ Φ }} := by
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  iintro #Hc #HN HM
  ihave ⟨%w, #Hn⟩ := numRo_at &sdata+0x30#64 (by simp) $$ HN
  sl_step Hc with Hn
  iapply tn_ret hx0 hgp hsp hsl hy (FAgS.updF hg _) $$ Hc HM

omit hx0 hgp hsp hsl in
/-- The `end` slot at `sp + 8`. -/
theorem tnM_end (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) {W : IP} :
    tnM x f nj Φ W ⊢ word8 (x 2 - 40) ∗ (word8 (x 2 - 40) -∗ tnM x f nj Φ W) := by
  iintro ⟨⟨H0, H1, H2, H3, H4, H5⟩, HR⟩
  isplitl [H1]; · iexact H1
  iintro H1
  isplitl [H0 H1 H2 H3 H4 H5]
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    iexact H5
  iexact HR

set_option maxHeartbeats 8000000 in
/-- `40008fbc`: skip trailing whitespace; NaN unless the string ends there. -/
theorem tn_trail {s : Addr} {dq : DFrac} {u : List Byte} (h0 : 0 ∉ u) :
    ⊢ textCode -∗ □ numRo -∗
      ∀ j y g, ⌜TN x y ∧ FAgS f g ∧ y 15 = s + BitVec.ofNat 64 j ∧ y 12 = 0x100002600#64 ∧
        y 11 = 32#64 ∧ j ≤ u.length⌝ -∗ bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS x f nj Φ (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0x11c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HN
  iloeb as IH
  iintro %j %y %g %⟨hy, hg, h15, h12, h11, hj⟩ Hb HM
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  ihave ⟨Ha, Hbr⟩ := bytesQ_read (u ++ [0]) j s (by simp; omega) $$ Hb
  sl_step Hc with Ha
  ihave Hb := Hbr $$ Ha
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hle
  · sl_step Hc
    sl_cases hz
    · sl_step Hc
      sl_cases h3
      · sl_regs z hz'
        ihave HM := tnMS_close $$ Hb HM
        iapply tn_ret hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩ hg
          $$ Hc HM
      sl_step Hc
      sl_regs z hz'
      ihave HM := tnMS_close $$ Hb HM
      iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩ hg
        $$ Hc HN HM
    ihave ⟨⟨%w, H1⟩, Hcl⟩ := tnM_end x f nj Φ $$ HM
    sl_step Hc
    ihave HM := Hcl $$ [H1]
    · iexists _; iexact H1
    sl_regs z hz'
    iapply IH $$ %(j + 1) %z %g [] Hb HM
    ipureintro
    refine ⟨⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩, hg, ?_, ?_, ?_, ?_⟩
    · subst hz'; sl_simp; rw [h15]; bv_omega
    · subst hz'; sl_simp; exact h12
    · subst hz'; sl_simp; exact h11
    · rcases Nat.lt_or_eq_of_le hj with h | h
      · omega
      · exfalso; subst h; rw [cstr_getD_len] at hz; revert hz; rw [h12]; decide
  sl_regs z hz'
  ihave HM := tnMS_close $$ Hb HM
  iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩ hg
    $$ Hc HN HM

set_option maxHeartbeats 4000000 in
/-- `40008f9c`: NaN if nothing was parsed, else check the rest is whitespace. -/
theorem tn_tail {y g : Nat → BitVec 64} {s : Addr} {u : List Byte} {k : Nat} (hy : TN x y) (hg : FAgS f g) {dq : DFrac}
    (h0 : 0 ∉ u) (hk : k ≤ u.length) (h15 : y 15 = s + BitVec.ofNat 64 k) :
    ⊢ textCode -∗ □ numRo -∗ bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS x f nj Φ (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0xfc#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  iintro #Hc #HN Hb HM
  sl_step Hc
  sl_cases he
  · sl_regs z hz'
    ihave HM := tnMS_close $$ Hb HM
    iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩ hg
      $$ Hc HN HM
  iterate 5 sl_step Hc
  sl_regs z hz'
  iapply tn_trail hx0 hgp hsp hsl h0 $$ Hc HN %k %z %g [] Hb HM
  ipureintro
  refine ⟨⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩, hg, ?_, ?_, ?_, hk⟩
  all_goals subst hz'; sl_simp
  all_goals first | exact h15 | decide

set_option maxHeartbeats 8000000 in
/-- `40009058`: `d = strtod(s, &end)`. -/
theorem tn_sd {y g : Nat → BitVec 64} {s : Addr} {u : List Byte} (hy : TN x y) (hg : FAgS f g) {dq : DFrac}
    (h0 : 0 ∉ u) (h8 : y 8 = s) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS x f nj Φ (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0x1b8#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hy2 := hy.2
  have hW := tsW_ge nj
  have hW' := tsW_le nj
  iintro #HC #HN Hb ⟨⟨H0, ⟨%w1, H1⟩, H2, H3, H4, H5⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HR := rtCtx_sdRo $$ HC
  rw [show tsW nj = tsW nj - 14 + 14 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tnW nj)) (b := x 2 - 160)
    (tsW nj - 14) 14 (by unfold tnW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, ⟨%ds, %hds, Hdig⟩, Hnum, Hden⟩ := (show tnWorld iprop(bytesQ s dq rwPerm (u ++ [0]) -∗ heapInv) ⊢
    iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ (bytesQ s dq rwPerm (u ++ [0]) -∗ heapInv) ∗ bnAt eBn ∗ anyBytes eDig 780 ∗
      (∃ ds : List Byte, ⌜ds.length = 801⌝ ∗ bytesAt sdDig rwPerm ds) ∗ bnAt sdNum ∗ bnAt sdDen)
    from .rfl) $$ HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 48 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = s := by subst hz; sl_simp; try exact h8
  have hz11 : z 11 = x 2 - 40 := by subst hz; sl_simp; rw [hy2]; bv_omega
  have hzT : TN x z := ⟨by subst hz; eclobu hy.1, hz2⟩
  iapply strtod_spec (x := z) (f := g) (Φ := Φ) (dq := dq) (ps := rwPerm) (str := u) hz0 hz3
    (by rw [hz2]; bv_omega) (pm := pm) (ds := ds) rfl hpm hds $$ Hc HR [Hs]
    [Hb H1 He Hdig Hnum Hden] [H0 H2 H3 H4 H5 Hl Hos HS HA HH Hbn Hd HJ K]
  · iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs
  · unfold sdOutW; rw [hz10, hz11]
    isplitl [Hb]; · iexact Hb
    isplitl [H1]
    · iright; isplitr; · ipureintro; bv_omega
      iexists _; iexact H1
    iframe
  iintro %x' %f' %⟨hc, hf⟩ Hs ⟨%ds', %hds', Hb, HE, He, Hdig, Hnum, Hden⟩
  have hx2 : x' 2 = x 2 - 48 := by rw [hc 2 (by decide)]; exact hz2
  have hx0' : x' 0 = 0 := by rw [hc 0 (by decide)]; exact hz0
  have hx8 : x' 8 = s := by rw [hc 8 (by decide), ← hz10]; subst hz; sl_simp; try rfl
  have hxT : TN x x' := hzT.call hc (fun _ h => h)
  rw [show z 1 &&& 18446744073709551614#64 = &to_number+0x1c4#64 by subst hz; sl_simp; try rfl]
  rw [hz11, hz10]
  icases HE with (%hn | ⟨-, %k, %hk, HE⟩)
  · exfalso; unfold tnW at hsl; have := tsW_le nj; bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tnW nj)) (b := x 2 - 160)
      (tsW nj - 14) 14 (by unfold tnW at hsl ⊢; bv_omega)).2 $$ [Hl Hs]
  · iframe Hl; iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs
  rw [show tsW nj - 14 + 14 = tsW nj by omega]
  iapply tn_tail hx0 hgp hsp hsl (y := v) (s := s) (u := u) (k := k)
    (hxT.call (rs := [15]) (by subst hv; eclobu (fun _ _ => rfl)) (fun j hj => by simp at hj; subst hj; decide)) (fun r a b c => (hf r a b c).trans (hg r a b c))
    h0 hk (by subst hv; sl_simp) $$ Hc HN Hb [-]
  isplitl [H0 HE H2 H3 H4 H5]
  · isplitl [H0]; · iexact H0
    isplitl [HE]; · iexists _; iapply ptsN_mv (by rfl) $$ HE
    iframe
  isplitl [Hl]; · iexact Hl
  isplitl [Hos HS He HA HH Hbn Hd Hdig Hnum Hden]
  · unfold tnWorld; iexists os; iframe; unfold sdWorld anyBytes; iframe; ipureintro; exact hds'
  iframe

set_option maxHeartbeats 8000000 in
/-- `40009028`: reject `isalpha(s[0]) || (s[0] == '-' && isalpha(s[1]))`, else `strtod`. -/
theorem tn_alpha {y g : Nat → BitVec 64} {s : Addr} {u : List Byte} (hy : TN x y) (hg : FAgS f g) {dq : DFrac}
    (h0 : 0 ∉ u) (h8 : y 8 = s) (h9 : y 9 = ((u ++ [0]).getD 0 0).setWidth 64)
    (hc : (u ++ [0]).getD 0 0 ≠ 0) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS x f nj Φ (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0x188#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  have hl := cstr_pos hc
  iintro #HC #HN Hb HM
  ihave #Hc := rtCtx_text $$ HC
  iterate 5 sl_step Hc
  sl_cases ha
  · sl_regs z hz
    ihave HM := tnMS_close $$ Hb HM
    iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      $$ Hc HN HM
  sl_step Hc
  sl_step Hc
  sl_cases hm
  · sl_regs z hz
    iapply tn_sd hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg h0
      (by subst hz; sl_simp; try exact h8) $$ HC HN Hb HM
  ihave ⟨Ha, Hbr⟩ := bytesQ_read (u ++ [0]) 1 s (by simp; omega) $$ Hb
  sl_step Hc with Ha
  ihave Hb := Hbr $$ Ha
  iterate 4 sl_step Hc
  sl_cases hb
  · sl_regs z hz
    ihave HM := tnMS_close $$ Hb HM
    iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      $$ Hc HN HM
  sl_regs z hz
  iapply tn_sd hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg h0
    (by subst hz; sl_simp; try exact h8) $$ HC HN Hb HM

set_option maxHeartbeats 8000000 in
/-- `40008f60`: `"Infinity"` and `"-Infinity"`, else `tn_alpha`. -/
theorem tn_inf {y g : Nat → BitVec 64} {s : Addr} {u : List Byte} (hy : TN x y) (hg : FAgS f g) {dq : DFrac}
    (h0 : 0 ∉ u) (h8 : y 8 = s) (h9 : y 9 = ((u ++ [0]).getD 0 0).setWidth 64)
    (hc : (u ++ [0]).getD 0 0 ≠ 0) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ bytesQ s dq rwPerm (u ++ [0]) -∗ tnMS x f nj Φ (bytesQ s dq rwPerm (u ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0xc0#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hy2 := hy.2
  iintro #HC #HN Hb HM
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HI := rtCtx_inf $$ HC
  ihave #HJ := rtCtx_ninf $$ HC
  iterate 5 sl_step Hc
  sl_regs z hz
  have hzT : TN x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  iapply strncmp_spec z g dq .discard rwPerm pm rfl hpm u infB hz0 Φ $$ Hc [Hb] [] [HM]
  · unfold cstrQ; isplitr; · ipureintro; exact h0
    rw [show z 10 = s by subst hz; sl_simp; try exact h8]; iexact Hb
  · rw [show z 11 = &"Infinity"#64 by subst hz; sl_simp; try rfl]; iexact HI
  iintro Hb - %x' %⟨hc1, hr1⟩
  rw [show z 10 = s by subst hz; sl_simp; try exact h8] at *
  ihave ⟨-, Hb⟩ := (show cstrQ s dq rwPerm u ⊢ iprop(⌜0 ∉ u⌝ ∗ bytesQ s dq rwPerm (u ++ [0])) from .rfl) $$ Hb
  have hxT : TN x x' := hzT.call hc1 cmp_sub
  have hx8 : x' 8 = s := by rw [hc1 8 (by decide)]; subst hz; sl_simp; try exact h8
  have hx0' : x' 0 = 0 := by rw [hc1 0 (by decide)]; exact hz0
  have hx3' : x' 3 = gpAddr := by rw [hc1 3 (by decide)]; subst hz; sl_simp; try exact hy3
  have hx2 : x' 2 = x 2 - 48 := hxT.2
  have hx9 : x' 9 = y 9 := by rw [hc1 9 (by decide)]; subst hz; sl_simp
  have hz12 : (z 12).toNat = 8 := by subst hz; sl_simp; try rfl
  rw [show z 1 &&& ~~~1#64 = &to_number+0xd4#64 by subst hz; sl_simp; try rfl]
  sl_step Hc
  sl_cases hr
  · have h8l : 8 ≤ u.length := by
      have := hr1 hr; rw [hz12] at this; simp [infB] at this; omega
    ihave ⟨%w, #Hn⟩ := numRo_at &sdata+0x20#64 (by decide) $$ HN
    sl_step Hc
    sl_step Hc with Hn
    ihave ⟨⟨%we, H1⟩, Hcl⟩ := tnM_end x f nj Φ $$ HM
    sl_step Hc
    ihave HM := Hcl $$ [H1]
    · iexists _; iexact H1
    sl_step Hc
    sl_regs v hv
    iapply tn_tail hx0 hgp hsp hsl (y := v) (k := 8) (hxT.call (rs := [15])
      (by subst hv; eclobu (fun _ _ => rfl)) (fun j hj => by simp at hj; subst hj; decide))
      (FAgS.updF hg _) h0 h8l (by subst hv; sl_simp; rw [hx8]; try rfl) $$ Hc HN Hb HM
  iterate 5 sl_step Hc
  sl_regs z' hz'
  have hzT' : TN x z' := ⟨hxT.1.trans (by subst hz'; eclobu (fun _ _ => rfl)), by subst hz'; sl_simp; exact hx2⟩
  have hz0' : z' 0 = 0 := by subst hz'; sl_simp; try exact hx0'
  iapply strncmp_spec z' g dq .discard rwPerm pm rfl hpm u (45 :: infB) hz0' Φ $$ Hc [Hb] [] [HM]
  · unfold cstrQ; isplitr; · ipureintro; exact h0
    rw [show z' 10 = s by subst hz'; sl_simp; try exact hx8]; iexact Hb
  · rw [show z' 11 = &"-Infinity"#64 by subst hz'; sl_simp; try rfl]; iexact HJ
  iintro Hb - %x'' %⟨hc2, hr2⟩
  rw [show z' 10 = s by subst hz'; sl_simp; try exact hx8] at *
  ihave ⟨-, Hb⟩ := (show cstrQ s dq rwPerm u ⊢ iprop(⌜0 ∉ u⌝ ∗ bytesQ s dq rwPerm (u ++ [0])) from .rfl) $$ Hb
  have hxT2 : TN x x'' := hzT'.call hc2 cmp_sub
  have hx8' : x'' 8 = s := by rw [hc2 8 (by decide)]; subst hz'; sl_simp; try exact hx8
  have hx9' : x'' 9 = y 9 := by rw [hc2 9 (by decide)]; subst hz'; sl_simp; try exact hx9
  have hx2'' : x'' 2 = x 2 - 48 := hxT2.2
  have hx0'' : x'' 0 = 0 := by rw [hc2 0 (by decide)]; exact hz0'
  have hx3'' : x'' 3 = gpAddr := by rw [hc2 3 (by decide)]; subst hz'; sl_simp; try exact hx3'
  have hz12' : (z' 12).toNat = 9 := by subst hz'; sl_simp; try rfl
  rw [show z' 1 &&& ~~~1#64 = &to_number+0xec#64 by subst hz'; sl_simp; try rfl]
  sl_step Hc
  sl_cases hr
  · sl_regs v hv
    iapply tn_alpha hx0 hgp hsp hsl (y := v) ⟨hxT2.1.trans (by subst hv; eclobu (fun _ _ => rfl)),
      by subst hv; sl_simp; exact hxT2.2⟩ hg h0 (by subst hv; sl_simp; try exact hx8')
      (by subst hv; sl_simp; rw [hx9']; try exact h9) hc $$ HC HN Hb HM
  have h9l : 9 ≤ u.length := by
    have := hr2 (by simpa using hr); rw [hz12'] at this; simp [infB] at this; omega
  ihave ⟨%w, #Hn⟩ := numRo_at &sdata+0x28#64 (by decide) $$ HN
  sl_step Hc with Hn
  sl_step Hc
  ihave ⟨⟨%we, H1⟩, Hcl⟩ := tnM_end x f nj Φ $$ HM
  sl_step Hc
  ihave HM := Hcl $$ [H1]
  · iexists _; iexact H1
  sl_regs v hv
  iapply tn_tail hx0 hgp hsp hsl (y := v) (k := 9)
    ⟨hxT2.1.trans (by subst hv; eclobu (fun _ _ => rfl)), by subst hv; sl_simp; exact hxT2.2⟩
    (FAgS.updF hg _) h0 h9l (by subst hv; sl_simp; rw [hx8']; try rfl) $$ Hc HN Hb HM

/-- `40008f60` with `s0` at index `i` of a heap string. -/
theorem tn_at {y g : Nat → BitVec 64} {p : Addr} {cs : List Byte} {i : Nat} {dq : DFrac} (hy : TN x y) (hg : FAgS f g)
    (hi : i ≤ cs.length) (h8 : y 8 = p + 8#64 + BitVec.ofNat 64 i)
    (h9 : y 9 = ((cs ++ [0]).getD i 0).setWidth 64) (hc : (cs ++ [0]).getD i 0 ≠ 0) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗
      tnMS x f nj Φ (bytesQ (p + 8#64) dq rwPerm (cs ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0xc0#64, y, g⟩) {{ Φ }} := by
  have hz : 0 ∈ (cs ++ [0]).drop i := by rw [List.drop_append_of_le_length hi]; simp
  obtain ⟨u, rest, h0u, hd⟩ := cstr_split _ i hz
  have hh := cstr_head hd
  iintro #HC #HN Hb HM
  ihave ⟨Hu, Hw⟩ := bytesQ_cstr (by simp; omega) hd $$ Hb
  ihave HM := tnMS_mono $$ Hw HM
  iapply tn_inf hx0 hgp hsp hsl hy hg h0u h8 (h9.trans (by rw [hh])) (hh ▸ hc) $$ HC HN Hu HM

set_option maxHeartbeats 8000000 in
/-- `40008f50`: skip leading whitespace; an empty string gives `0`. -/
theorem tn_ws {p : Addr} {cs : List Byte} {dq : DFrac} :
    ⊢ □ rtCtx pm -∗ □ numRo -∗
      ∀ i y g, ⌜TN x y ∧ FAgS f g ∧ y 8 = p + 8#64 + BitVec.ofNat 64 i ∧ y 14 = 0x100002600#64 ∧
        y 13 = 32#64 ∧ i ≤ cs.length⌝ -∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗
        tnMS x f nj Φ (bytesQ (p + 8#64) dq rwPerm (cs ++ [0])) -∗
      WP (AExpr.run ⟨&to_number+0xb0#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HN
  ihave #Hc := rtCtx_text $$ HC
  iloeb as IH
  iintro %i %y %g %⟨hy, hg, h8, h14, h13, hi⟩ Hb HM
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  ihave ⟨Ha, Hbr⟩ := bytesQ_read (cs ++ [0]) i (p + 8#64) (by simp; omega) $$ Hb
  sl_step Hc with Ha
  ihave Hb := Hbr $$ Ha
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hle
  · sl_step Hc
    sl_cases hz
    · sl_step Hc
      sl_step Hc
      sl_cases h0
      · sl_regs z hz'
        ihave HM := tnMS_close $$ Hb HM
        iapply tn_ret hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩
          (FAgS.updF hg _) $$ Hc HM
      sl_step Hc
      sl_regs z hz'
      iapply tn_at hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩
        (FAgS.updF hg _) hi (by subst hz'; sl_simp; try exact h8) (by subst hz'; sl_simp)
        (fun h => h0 (by rw [h]; rfl)) $$ HC HN Hb HM
    sl_step Hc
    sl_regs z hz'
    iapply IH $$ %(i + 1) %z %g [] Hb HM
    ipureintro
    refine ⟨⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩, hg, ?_, ?_, ?_, ?_⟩
    · subst hz'; sl_simp; rw [h8]; bv_omega
    · subst hz'; sl_simp; exact h14
    · subst hz'; sl_simp; exact h13
    · rcases Nat.lt_or_eq_of_le hi with h | h
      · omega
      · exfalso; subst h; rw [cstr_getD_len] at hz; revert hz; rw [h14]; decide
  sl_regs z hz'
  iapply tn_at hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩
    hg hi (by subst hz'; sl_simp; try exact h8) (by subst hz'; sl_simp)
    (fun h => hle (by rw [h13, h]; decide)) $$ HC HN Hb HM

set_option maxHeartbeats 8000000 in
/-- `40008f2c`: a string is parsed, any other object is NaN. -/
theorem tn_f2c {y g : Nat → BitVec 64} {q : Addr} {k : Kind} (hy : TN x y) (hg : FAgS f g)
    (h15 : y 15 = q) (h14 : y 14 = BitVec.signExtend 64 k.code) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ objAt q k -∗ tnM x f nj Φ -∗
      WP (AExpr.run ⟨&to_number+0x8c#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  iintro #HC #HN #Ho HM
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_cases hb
  · sl_regs z hz'
    iapply tn_nan hx0 hgp hsp hsl (y := z) ⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩ hg
      $$ Hc HN HM
  cases k with
  | str cs =>
    icases tnM_borrow_str $$ HM Ho with ⟨%dq, Hb, HM⟩
    iterate 6 sl_step Hc
    sl_regs z hz'
    iapply tn_ws hx0 hgp hsp hsl (p := q) (cs := cs) $$ HC HN %0 %z %g [] Hb HM
    ipureintro
    refine ⟨⟨by subst hz'; eclobu hy.1, by subst hz'; sl_simp; exact hy2⟩, hg, ?_, ?_, ?_, Nat.zero_le _⟩
    all_goals subst hz'; sl_simp
    all_goals first | (rw [h15]; done) | (rw [h15]; bv_omega) | decide
  | _ => exfalso; rw [h14] at hb; simp [Kind.code] at hb

set_option maxHeartbeats 8000000 in
/-- `40008ee0`: an object; arrays are first converted by `to_string`. -/
theorem tn_obj {y g : Nat → BitVec 64} {k : Kind} (hnj : nj ≤ 1000) (hy : Clobbers x y callerSaved)
    (hg : FAgS f g) (h10 : y 10 = x 10) (ht : x 10 >>> 48 = 0xFFFC#64) :
    ⊢ □ rtCtx pm -∗ □ numRo -∗ □ Φ 1 -∗ □ objAt (x 10 &&& ptrMask) k -∗
      slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗ tnK x f nj Φ -∗
      WP (AExpr.run ⟨&to_number+0x40#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy2 : y 2 = x 2 := hy 2 (by decide)
  have hW' := tsW_le nj
  iintro #HC #HN #HΦ #Ho Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tsW nj) ∗ slots (x 2 - 48) 6 from
    (slots_split (tsW nj) 6 (by unfold tnW at hsl ⊢; bv_omega)).1) $$ Hl
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  ihave %hp := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [show y 10 &&& 18446744073709551615#64 >>> 16#6 = x 10 &&& ptrMask by rw [h10]; unfold ptrMask; bv_decide]
  sl_step Hc with Ht
  ihave HW := Hret $$ Ht
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have e8 : y 8 = x 8 := hy 8 (by decide)
  have e9 : y 9 = x 9 := hy 9 (by decide)
  have e1 : y 1 = x 1 := hy 1 (by decide)
  have hyT : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved) := hy.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  sl_cases hb
  · sl_regs z hz
    iapply tn_f2c hx0 hgp hsp hsl (y := z) (q := x 10 &&& ptrMask) (k := k)
      ⟨by subst hz; eclobu hyT, by subst hz; sl_simp; rw [hy2]; bv_omega⟩ hg (by subst hz; sl_simp) (by subst hz; sl_simp)
      $$ HC HN Ho [H0 H1 H2 H3 H4 H5 Hl HW HJ K]
    isplitl [H0 H1 H2 H3 H4 H5]
    · isplitl [H0]; · iexists _; iexact H0
      isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
      isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
      isplitl [H3]; · rw [← e9]; iapply ptsN_mv (by bv_omega) $$ H3
      isplitl [H4]; · rw [← e8]; iapply ptsN_mv (by bv_omega) $$ H4
      rw [← e1]; iapply ptsN_mv (by bv_omega) $$ H5
    iframe
  have hk : k = .arr := kind_arr (by simpa using hb)
  subst hk
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hy 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 48 := by subst hz; sl_simp; rw [hy2]; bv_omega
  have hz10 : z 10 = x 10 := by subst hz; sl_simp; exact h10
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
    have hyA : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := hyT.mono
      (fun j h => by simp only [List.mem_cons] at h ⊢; rcases h with h | h | h | h | h <;> simp [h])
    subst hz; eclobu hyA
  iapply to_string_spec (pm := pm) nj hnj z g Φ hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold tnW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ [H0 H1 H2 H3 H4 H5 K]
  · unfold valOk; iright; iright; iexists .arr; rw [hz10]; isplitr; · ipureintro; exact ht
    iexact Ho
  · iapply slots_mv (by rw [hz2]; unfold tnW; bv_omega) $$ Hl
  iintro %x' %f' %cs %⟨hc, hf⟩ #Hs Hl HW HJ
  rw [show z 1 &&& 18446744073709551614#64 = &to_number+0x78#64 by subst hz; sl_simp; try rfl]
  have hxA : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := hzA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hj)))))
  have hx9 : x' 9 = 18446744073709551615#64 >>> 16#6 := by rw [hc 9 (by decide)]; subst hz; sl_simp
  have hx18 : x' 18 = 1#64 := by rw [hc 18 (by decide)]; subst hz; sl_simp
  have hx2 : x' 2 = x 2 - 48 := by rw [hc 2 (by decide)]; exact hz2
  ihave %hp' := objAt_pure $$ Hs
  ihave ⟨%dq', Ht', Hret'⟩ := rtWorld_ty $$ HW Hs
  have hand := and_mask38 hp'.2.2
  sl_step Hc
  rw [hx9, hand]
  sl_step Hc with Ht'
  ihave HW := Hret' $$ Ht'
  sl_step Hc
  sl_step Hc
  sl_cases hb2
  · exfalso; rw [hx18] at hb2; exact kind_str_ne hb2
  sl_step Hc
  sl_regs w hw
  iapply tn_f2c hx0 hgp hsp hsl (y := w) (q := x' 10) (k := .str cs)
    ⟨by subst hw; exact Clobbers.restore (A := 1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) (by eclobu hxA)
              (hy 18 (by decide)) (by decide)
              (fun i h hne => by simp only [List.mem_cons] at h ⊢; rcases h with h | h | h | h | h | h <;> simp_all),
     by subst hw; sl_simp; exact hx2⟩ (fun r a b c => (hf r a b c).trans (hg r a b c))
    (by subst hw; sl_simp; try exact hand) (by subst hw; sl_simp; try rfl)
    $$ HC HN Hs [H0 H1 H2 H3 H4 H5 Hl HW HJ K]
  isplitl [H0 H1 H2 H3 H4 H5]
  · isplitl [H0]; · iexists _; iexact H0
    isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
    isplitl [H3]; · rw [← e9]; iapply ptsN_mv (by bv_omega) $$ H3
    isplitl [H4]; · rw [← e8]; iapply ptsN_mv (by bv_omega) $$ H4
    rw [← e1]; iapply ptsN_mv (by bv_omega) $$ H5
  isplitl [Hl]; · iapply slots_mv (by rw [hz2]; unfold tnW; bv_omega) $$ Hl
  iframe

set_option maxHeartbeats 8000000 in
/-- `to_number` (`40008ea0`). -/
theorem to_number_spec (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗ tnK x f nj Φ -∗
      WP (AExpr.run ⟨&to_number#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv Hl HW HJ K
  ihave #HN := rtCtx_num $$ HC
  ihave #Hc := rtCtx_text $$ HC
  have hf : FAgS f f := fun _ _ _ _ => rfl
  iterate 4 sl_step Hc
  sl_cases h1
  · sl_step Hc
    sl_step Hc
    sl_cases h2
    · sl_step Hc
      sl_step Hc
      sl_regs z hz
      iapply K $$ %z %_ [] Hl HW HJ
      ipureintro; exact ⟨by rw [← hz]; eclobu (fun _ _ => rfl), FAgS.updF (FAgS.updF hf _) _⟩
    sl_step Hc
    sl_regs z hz
    iapply K $$ %z %_ [] Hl HW HJ
    ipureintro; exact ⟨by rw [← hz]; eclobu (fun _ _ => rfl), FAgS.updF hf _⟩
  iterate 6 sl_step Hc
  sl_cases h2
  · ihave ⟨%w, #Hn⟩ := numRo_at &sdata+0x38#64 (by simp) $$ HN
    sl_step Hc with Hn
    sl_step Hc
    sl_regs z hz
    iapply K $$ %z %_ [] Hl HW HJ
    ipureintro; exact ⟨by rw [← hz]; eclobu (fun _ _ => rfl), FAgS.updF hf _⟩
  iterate 2 sl_step Hc
  sl_cases h3
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply K $$ %z %_ [] Hl HW HJ
    ipureintro; exact ⟨by rw [← hz]; eclobu (fun _ _ => rfl), FAgS.updF hf _⟩
  iterate 4 sl_step Hc
  sl_cases h4
  · ihave ⟨%w, #Hn⟩ := numRo_at &sdata+0x30#64 (by simp) $$ HN
    sl_step Hc with Hn
    sl_step Hc
    sl_regs z hz
    iapply K $$ %z %_ [] Hl HW HJ
    ipureintro; exact ⟨by rw [← hz]; eclobu (fun _ _ => rfl), FAgS.updF hf _⟩
  sl_regs z hz
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · exfalso; clear hz; unfold IsNum at hn; rcases hn with hn | hn <;> bv_decide
  · exfalso; clear hz; obtain ⟨hs1, hs2⟩ := hs
    have hs3 : x 10 &&& ptrMask ≤ 3#64 := by bv_omega
    unfold ptrMask at hs3; bv_decide
  iapply tn_obj hx0 hgp hsp hsl (y := z) (g := f) (k := k) hnj (by rw [← hz]; eclobu (fun _ _ => rfl)) hf
    (by rw [← hz]; sl_simp) ht $$ HC HN HΦ Ho Hl HW HJ K

end tn

end JuicySteak.Sep
