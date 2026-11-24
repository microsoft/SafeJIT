import SafeJIT.RV.Sep.Intf.ToStrEnt
import SafeJIT.RV.Sep.Intf.ToStrNum

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.snprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.tn_5c4.Stmt]
variable [Holds SafeJIT.Sep.ts_false.Stmt]
variable [Holds SafeJIT.Sep.ts_inf.Stmt]
variable [Holds SafeJIT.Sep.ts_int.Stmt]
variable [Holds SafeJIT.Sep.ts_named.Stmt]
variable [Holds SafeJIT.Sep.ts_nan.Stmt]
variable [Holds SafeJIT.Sep.ts_ninf.Stmt]
variable [Holds SafeJIT.Sep.ts_null.Stmt]
variable [Holds SafeJIT.Sep.ts_ret.Stmt]
variable [Holds SafeJIT.Sep.ts_tail.Stmt]
variable [Holds SafeJIT.Sep.ts_true.Stmt]
variable [Holds SafeJIT.Sep.ts_undef.Stmt]
variable [Holds SafeJIT.Sep.ts_zero.Stmt]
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

section ent
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- The text `[object Object]`. -/
def objQ : List Byte := [91, 111, 98, 106, 101, 99, 116, 32, 79, 98, 106, 101, 99, 116, 93]

set_option maxHeartbeats 8000000 in
/-- `40009324`: `snprintf(buf, 64, "[object Object]", …)`; it loads the (unused) argument from the
object's shape field. -/
theorem ts_obj {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) (hp8 : (y 8).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ tyIs (y 8) .obj -∗ tsM x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x4b4#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  iintro #HC #HΦ #Hty H
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HFm := rtCtx_fmt $$ HC
  ihave #Hf := (rtCtx_ro.trans ((roImg_str 0xaf8 objQ (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"[object Object]"#64 .discard pm (objQ ++ [0]) from .rfl))) $$ HC
  ihave ⟨%bs, %hl, ⟨HF0, Hb, HF2⟩, HSv, Hl, HW, HJ, K⟩ := tsM_open $$ H
  rw [show tsW nj - 32 = tsW nj - 32 - 166 + 166 by omega]
  ihave ⟨Hl, HS6⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
    (tsW nj - 32 - 166) 166 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hob, Hcl⟩ := heap_open $$ HH Hty
  ihave Hob := (show objBody (y 8) Kind.obj ⊢ objBodyO (y 8) from .rfl) $$ Hob
  unfold objBodyO objRaw
  icases Hob with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
  have hp8' : (y 8 + 8#64).toNat % 8 = 0 := by bv_omega
  iterate 3 sl_step Hc
  sl_step Hc with Hsh
  iterate 4 sl_step Hc
  ihave HH := Hcl $$ [Hcap Hsh Hdp Hm]
  · simp only [objBody, objBodyO, objRaw]
    iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
    · iexists cap, d, rest; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  have hw10 : w 10 = x 2 - 192 := by subst hw; sl_simp; rw [hy2]; bv_omega
  have hw11 : w 11 = 64#64 := by subst hw; sl_simp
  have hwT : TS x w := ⟨by subst hw; eclobu hy.1, hw2⟩
  iapply snprintf_spec (x := w) (f := g) (os := os) (dqf := .discard) (pf := pm)
    (fs := objQ) (m := objQ.length + 0) (ss := []) (by subst hw; sl_simp; try exact hy0) (by rw [hw2]; bv_omega) hpm
    (by decide) (by simp [objQ]) pm hpm
    ⟨_, by simpa using FmtS.lits (args := snArgs w) objQ (by decide) (FmtS.nil _), Nat.le_refl _⟩
    (by rw [hw11]; decide) (by rw [hw11]; simp [objQ])
    (by rw [hw2]; bv_omega) (ws0 := bs) (by rw [hw11]; simpa using hl) $$ Hc HFm [HS6] Hos [Hb] [] [] Hbn Hdg
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ HS6
  · rw [hw10]; iexact Hb
  · subst hw; sl_simp; iexact Hf
  · simp only [strsAt]; iempintro
  iintro %os' %x' %f' %out %ws %⟨hcl, hfa, hsf, -, -, hso, -⟩ HS6 Hos Hb - - Hbn Hdg
  obtain ⟨hwl, -, hw0⟩ := hso
  rw [hw11] at hwl hw0
  obtain ⟨cs, r, hs0, rfl⟩ := nul_split ws ⟨_, by simp at hwl ⊢; omega, hw0⟩
  have hxT : TS x x' := ⟨Clobbers.trans hwT.1 (Clobbers.mono hcl (by simp [callerSaved])),
    by rw [hcl 2 (by decide), hw2]⟩
  have hpc : w 1 &&& 18446744073709551614#64 = w 1 := by subst hw; sl_simp
  rw [hpc]
  subst hw; sl_simp
  sl_step Hc
  iapply ts_tail (s := cs) (r := r) hx0 hgp hsp hsl hxT (fun r a b c => (hfa r a).trans (hg r a b c))
    (by rw [hcl 9 (by decide)]; sl_simp; rw [hy2]; bv_omega) hs0 (by simp at hwl; omega) $$ HC HΦ
  isplitl [HF0 Hb HF2]
  · iframe HF0 HF2; iapply bytesQ_mv (by rw [hy2]; bv_omega) $$ Hb
  isplitl [HSv]; · iexact HSv
  isplitl [Hl HS6]
  · ihave HS6 := slots_mv (b := x 2 - 1584) (by rw [hy2]; bv_omega) $$ HS6
    ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
      (tsW nj - 32 - 166) 166 (by bv_omega)).2 $$ [Hl HS6]
    · iframe
    rw [show tsW nj - 32 - 166 + 166 = tsW nj - 32 by omega]; iexact Hl
  isplitl [Hos HS He HA HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os'; iframe; iapply stdStreams_same hsf $$ HS
  iframe

set_option maxHeartbeats 8000000 in

spec_holds ts_entry := by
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
    16 ≤ (x 10 &&& ptrMask).toNat ∧ (x 10 &&& ptrMask).toNat < 2 ^ 47⌝ ∗ tyIs (x 10 &&& ptrMask) k ∗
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
  · pcd; (iterate 2 sl_step Hc); pcd; sl_step Hc; pcd; (iterate 2 sl_step Hc); pcd
    sl_regs w hw
    have hw8 : w 8 = x 10 &&& ptrMask := by subst hw; sl_simp
    iapply ts_obj hx0 hgp hsp hsl ⟨by subst hw; eclobu hzT.1, by subst hw; sl_simp; exact hz2⟩ hg
      (by rw [hw8]; exact hp.1) $$ HC HΦ [] HM
    rw [hw8]; iexact Hty

end ent
end SafeJIT.Sep
