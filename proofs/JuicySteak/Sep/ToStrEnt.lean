import JuicySteak.Sep.ToStrNum

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ## `to_string`'s dispatch -/

omit G HG in
theorem ts_not_num {v : BitVec 64} (h1 : ¬v >>> 48#6 = 65529#64) (h2 : ¬¬65528#64 < v >>> 48#6)
    (hn : IsNum v) : False := by
  unfold IsNum at hn; rcases hn with hn | hn <;> bv_decide

omit G HG in
theorem ts_not_special {v : BitVec 64} (h3 : ¬v = 18446744073709551613#64 <<< 49#6 + 1#64)
    (h4 : ¬v = 18446744073709551613#64 <<< 49#6) (h5 : ¬v = 18446744073709551613#64 <<< 49#6 + 2#64)
    (h6 : ¬v = 18446744073709551613#64 <<< 49#6 + 3#64) (hs : IsSpecial v) : False := by
  obtain ⟨hs1, hs2⟩ := hs
  have hs3 : v &&& ptrMask ≤ 3#64 := by bv_omega
  unfold ptrMask at hs3; bv_decide

omit G HG in
theorem ts_t5 (v : BitVec 64) : v <<< 16#6 >>> 16#6 = v &&& ptrMask := by unfold ptrMask; bv_decide

macro "pcd" : tactic => `(tactic| (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | rw [if_pos trivial]))

section ent
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `to_string` (`400084c8`), given its array case (`40008550`). -/
theorem ts_entry
    (harr : ∀ {y g : Nat → BitVec 64}, TS x y → FAgS f g → y 8 = x 10 &&& ptrMask →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ objAt (y 8) .arr -∗ tsM x f nj Φ -∗
        WP (AExpr.run ⟨&to_string+0x220#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗
      rtWorld -∗ joinSt nj -∗ tsK x f nj Φ -∗ WP (AExpr.run ⟨&to_string#64, x, f⟩) {{ Φ }} := by
  have hW := tsW_ge nj
  iintro #HC #HΦ #Hv Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  rw [show tsW nj = tsW nj - 32 + 32 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (tsW nj - 32 + 32))) (b := x 2 - 256)
    (tsW nj - 32) 32 (by bv_omega)).1 $$ Hl
  rw [show tsW nj - 32 + 32 = tsW nj by omega]
  ihave ⟨Hs, H⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 32) 28 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w1, H1⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w2, H2⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = x 2 - 256 := by subst hz; sl_simp; bv_omega
  have hz10 : z 10 = x 10 := by subst hz; sl_simp
  have hz15 : z 15 = 65536#64 := by subst hz; sl_simp
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hx0
  have hzT : TS x z := ⟨by subst hz; eclobu (show Clobbers x x (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) from fun _ _ => rfl), hz2⟩
  have hg : FAgS f f := fun _ _ _ _ => rfl
  ihave HM : tsM x f nj Φ $$ [Hl Hs H0 H1 H2 H3 HW HJ K]
  · isplitl [Hs H0 H1 H2 H3]
    · isplitl [Hs]; · iexact Hs
      isplitl [H0]; · iexact H0
      isplitl [H1]; · iapply ptsN_mv (by bv_omega) $$ H1
      isplitl [H2]; · iapply ptsN_mv (by bv_omega) $$ H2
      iapply ptsN_mv (by bv_omega) $$ H3
    iframe
  clear hz
  sl_step Hc
  sl_step Hc
  simp only [hz15]
  sl_step Hc
  sl_cases h1
  · sl_regs w hw
    iapply ts_int hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
  iterate 3 sl_step Hc
  sl_cases h2
  · iterate 4 sl_step Hc
    sl_cases h3
    · iterate 2 sl_step Hc
      sl_cases h4
      · sl_regs w hw
        iapply ts_nan hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
      sl_step Hc
      sl_cases h5
      · sl_regs w hw
        iapply ts_ninf hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
      · sl_regs w hw
        iapply ts_inf hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
    iterate 2 sl_step Hc
    sl_cases h4
    · sl_regs w hw
      iapply ts_zero hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
    sl_regs w hw
    iapply tn_5c4 hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg
      (by subst hw; sl_simp; revert h3; generalize z 10 = v; bv_decide) $$ HC HΦ HM
  iterate 6 sl_step Hc
  sl_cases h3
  · sl_regs w hw
    iapply ts_true hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
  sl_step Hc
  sl_cases h4
  · sl_regs w hw
    iapply ts_false hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
  iterate 4 sl_step Hc
  sl_cases h5
  · sl_regs w hw
    iapply ts_null hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
  iterate 4 sl_step Hc
  sl_cases h6
  · sl_regs w hw
    iapply ts_undef hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ HC HΦ HM
  rw [hz10] at h1 h2 h3 h4 h5 h6
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · exact (ts_not_num h1 h2 hn).elim
  · exact (ts_not_special h3 h4 h5 h6 hs).elim
  have t5 : z 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by rw [hz10]; exact ts_t5 _
  ihave #Ho2 := (.rfl : objAt (x 10 &&& ptrMask) k ⊢ objAt (x 10 &&& ptrMask) k) $$ Ho
  ihave ⟨%hp, #Hty, #Hr⟩ := (show objAt (x 10 &&& ptrMask) k ⊢ iprop(⌜(x 10 &&& ptrMask).toNat % 16 = 0 ∧
    16 ≤ (x 10 &&& ptrMask).toNat ∧ (x 10 &&& ptrMask).toNat < 2 ^ 38⌝ ∗ tyIs (x 10 &&& ptrMask) k ∗
    objRo (x 10 &&& ptrMask) k) from .rfl) $$ Ho
  icases HM with ⟨HF, Hl, HW, HJ, K⟩
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho2
  sl_step Hc
  sl_step Hc
  rw [t5]
  sl_step Hc with Ht
  ihave HW := Hret $$ Ht
  ihave HM : tsM x f nj Φ $$ [HF Hl HW HJ K]
  · isplitl [HF]; · iexact HF
    isplitl [Hl]; · iexact Hl
    isplitl [HW]; · iexact HW
    isplitl [HJ]; · iexact HJ
    iexact K
  cases k
  all_goals simp only [Kind.code]
  all_goals iterate 2 sl_step Hc
  · pcd; (iterate 2 sl_step Hc); pcd; sl_step Hc; pcd
    sl_regs w hw
    have hw8 : w 8 = x 10 &&& ptrMask := by subst hw; sl_simp
    iapply ts_ret hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg $$ Hc [] HM
    rw [hw8]; iexact Ho2
  · pcd
    sl_regs w hw
    have hw8 : w 8 = x 10 &&& ptrMask := by subst hw; sl_simp
    iapply harr ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg hw8 $$ HC HΦ [] HM
    rw [hw8]; iexact Ho2
  · pcd; (iterate 2 sl_step Hc); pcd
    sl_regs w hw
    have hw8 : w 8 = x 10 &&& ptrMask := by subst hw; sl_simp
    simp only [objRo, objRest, nameAt, cstrQ]
    icases Hr with ⟨-, ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn⟩, #Hnp, %h0s, #Hs⟩, -⟩
    iapply ts_named hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg (Or.inl ⟨rfl, rfl, rfl⟩) hpn hnm hsn h0s
      (by rw [hw8]; exact hp.1) $$ HC HΦ [] Hs HM
    rw [hw8]; iexact Hnp
  · pcd; (iterate 2 sl_step Hc); pcd; sl_step Hc; pcd; (iterate 2 sl_step Hc); pcd
    sl_regs w hw
    have hw8 : w 8 = x 10 &&& ptrMask := by subst hw; sl_simp
    simp only [objRo, objRest, nameAt, cstrQ]
    icases Hr with ⟨-, ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn⟩, #Hnp, %h0s, #Hs⟩, -⟩
    iapply ts_named hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg (Or.inr ⟨rfl, rfl, rfl⟩) hpn hnm hsn h0s
      (by rw [hw8]; exact hp.1) $$ HC HΦ [] Hs HM
    rw [hw8]; iexact Hnp
  · sorry -- TODO(objects): `"[object Object]"`

end ent
end JuicySteak.Sep
