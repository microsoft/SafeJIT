/-
`vm_call`'s entry (`40004654`): the tag and type dispatch, the native tail call, and the proof of
`VC` from `JH` by Löb induction.
-/
import SafeJIT.RV.Sep.Intf.InterpVM
import SafeJIT.RV.Sep.Intf.InterpVC

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.nativeFns_spec.Stmt]
variable [Holds SafeJIT.Sep.vc_fn.Stmt]
variable [Holds SafeJIT.Sep.vc_tyerr.Stmt]
variable [HG : HeapGS]

omit HG in
theorem w8_of {a b : Addr} {w : BitVec (8 * 8)} (h : a = b) : ptsN a (.own 1) rwPerm 8 w ⊢ word8 b := by
  subst h; iintro H; iexists w; iexact H

omit HG in
/-- `vm_call`'s frame, cell by cell. -/
theorem vcFr_cells (x : Nat → BitVec 64) :
    slots (x 2 - 160) 20 ⊣⊢ slots (x 2 - 160) 2 ∗ word8 (x 2 - 144) ∗ word8 (x 2 - 136) ∗
      word8 (x 2 - 128) ∗ word8 (x 2 - 120) ∗ slots (x 2 - 112) 1 ∗ vcSu (x 2 - 160) ∗
      word8 (x 2 - 160 + 88) ∗ word8 (x 2 - 160 + 96) ∗ word8 (x 2 - 160 + 104) ∗
      word8 (x 2 - 160 + 120) ∗ word8 (x 2 - 160 + 128) ∗ word8 (x 2 - 160 + 136) ∗
      word8 (x 2 - 160 + 152) := by
  rw [show x 2 - 144 = x 2 - 160 + 16 by bv_omega, show x 2 - 136 = x 2 - 160 + 24 by bv_omega,
    show x 2 - 128 = x 2 - 160 + 32 by bv_omega, show x 2 - 120 = x 2 - 160 + 40 by bv_omega,
    show x 2 - 112 = x 2 - 160 + 48 by bv_omega]
  generalize x 2 - 160 = s
  rw [vcSu, show vcDeoptL = [(8, 144), (20, 112), (24, 80), (25, 72), (26, 64), (27, 56)] by decide]
  simp only [slots, wordsAt, word8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
  constructor
  · iintro ⟨H0, H8, H16, H24, H32, H40, H48, H56, H64, H72, H80, H88, H96, H104, H112, H120, H128,
      H136, H144, H152, -⟩
    iframe
  · iintro ⟨⟨H0, H8, -⟩, H16, H24, H32, H40, ⟨H48, -⟩, ⟨H144, H112, H80, H72, H64, H56, -⟩, H88, H96,
      H104, H120, H128, H136, H152⟩
    iframe

section vm
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
theorem nat_and {fp : Addr} (h : fp ∈ nativeFns) : fp &&& 18446744073709551614#64 = fp := by
  simp only [nativeFns, List.mem_cons, List.mem_nil_iff, _root_.or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 16000000 in
/-- The native tail call at `40004694`: restore the frame and jump to the native's entry with
`args` and `argc`. -/
theorem vc_nat {y g : Nat → BitVec 64} {vs : List (BitVec 64)} {n : Nat}
    (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * vcW nj d ≤ (x 2).toNat) (hnj : nj ≤ 1000) (hvl : vs.length < 2 ^ 31)
    (hal : (x 11).toNat % 8 = 0) (hm : vs.length + n = m)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h2 : y 2 = x 2 - 160) (h9 : y 9 = x 11)
    (h12 : y 12 = BitVec.ofNat 64 vs.length) (h23 : y 23 = p)
    (hk : Clobbers x y (2 :: 9 :: 23 :: callerSaved)) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .nat -∗ slots (x 2 - 160) 2 -∗ word8 (x 2 - 144) -∗
      word8 (x 2 - 136) -∗ word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ slots (x 2 - 112) 1 -∗
      vcSu (x 2 - 160) -∗
      word8 (x 2 - 160 + 96) -∗ word8 (x 2 - 160 + 104) -∗ word8 (x 2 - 160 + 120) -∗
      word8 (x 2 - 160 + 128) -∗ ptsN (x 2 - 160 + 88) (.own 1) rwPerm 8 (x 23) -∗
      ptsN (x 2 - 160 + 136) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 160 + 152) (.own 1) rwPerm 8 (x 1) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      globalsInv -∗ joinSt nj -∗ cdIs d -∗ vcKR x f nj d p vs m Φ -∗ vstk (x 11) vs -∗
      slots (x 11 + BitVec.ofNat 64 (8 * vs.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call_body+0x40#64, y, g⟩) {{ Φ }} := by
  subst hm
  iintro #HC #HΦ #Ho H1 F0 F8 F16 F24 H6 Hu S96 S104 S120 S128 S88 S136 S152 H7 HG HJ HD HK Hv Hsl HW
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%fp, %hfp, #HF⟩ := (show objAt p .nat ⊢ ∃ fp : Addr, ⌜fp ∈ nativeFns⌝ ∗
      ptsN (p + 16#64) .discard rwPerm 8 fp by
    unfold objAt; simp only [objRo, objRest]; iintro ⟨-, -, -, -, H⟩; iexact H) $$ Ho
  ihave %hpa := (show objAt p .nat ⊢ ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47⌝ by
    unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Ho
  sl_step Hc with HF
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_step Hc
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact h0
  have hz1 : z 1 = x 1 := by rw [← hz]; sl_simp
  have hz2 : z 2 = x 2 := by rw [← hz]; sl_simp; rw [h2]; bv_omega
  have hz3 : z 3 = gpAddr := by rw [← hz]; sl_simp; exact h3
  have hz10 : z 10 = x 11 := by rw [← hz]; sl_simp; exact h9
  have hz11 : z 11 = BitVec.ofNat 64 vs.length := by rw [← hz]; sl_simp; exact h12
  have hzc : Clobbers x z callerSaved := by rw [← hz]; restore_clob hk
  rw [nat_and hfp]
  ihave S152 := w8_of rfl $$ S152
  ihave S88 := w8_of rfl $$ S88
  ihave S136 := w8_of rfl $$ S136
  ihave Hs := (vcFr_cells x).2 $$ [H1 F0 F8 F16 F24 H6 Hu S88 S96 S104 S120 S128 S136 S152]
  · iframe
  ihave Hs := vcStack_close x hsl $$ [Hs H7]
  · iframe
  have hw : natW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have e := slots_split_top (natW nj) hw (a := x 2 - BitVec.ofNat 64 (8 * vcW nj d))
    (b := x 2 - BitVec.ofNat 64 (8 * natW nj)) (by
      generalize vcW nj d = V at hsl hw; generalize natW nj = W at hw; bv_omega)
  ihave ⟨Hlo, Hn⟩ := e.1 $$ Hs
  ihave ⟨Hv, #Hvs⟩ := vstk_valOk vs _ $$ Hv
  ihave Hb := vstk_bytes vs _ $$ Hv
  rw [← hz10] at hal ⊢
  rw [← hz2] at hsp hsl ⊢
  iapply nativeFns_spec hfp (x := z) (f := g) (nj := nj) (Φ := Φ) (pm := pm) (ps := rwPerm)
    (dq := .own 1) (vs := vs) hz0 hz3 hsp (by unfold vcW vcR at hsl; omega) hnj hvl hz11 hal rfl
    $$ HC HΦ Hvs Hb Hn HW HJ
  iintro %x' %f' %⟨hc', hf'⟩ #Hr Hb Hl HW HJ
  rw [hz1, hz2, hz10]
  ihave Hb := bytes_slots vs.length _ _ (wordsBytes_length vs) $$ Hb
  ihave Hm := (slots_split (a := x 11) (b := x 11 + BitVec.ofNat 64 (8 * vs.length)) vs.length n rfl).2
    $$ [Hb Hsl]
  · iframe
  ihave Hs := e.2 $$ [Hlo Hl]
  · iframe
  iapply vcKR_ret $$ HK %x' %f' %⟨fun j hj => (hc' j hj).trans (hzc j hj),
    fun r hr => (hf' r hr).trans (hg r hr)⟩ Hr [] Hm Hs
  · iapply callSpec_nat $$ Ho
  simp only [vmWorld]; iframe
/-- The type error at `40005094`, from `vm_call`'s prologue. -/
theorem vc_tyerr' {y g : Nat → BitVec 64} {v : BitVec 64} (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * vcW nj d ≤ (x 2).toNat) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 160)
    (hy10 : y 10 = v) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk v -∗ vcSu (x 2 - 160) -∗ word8 (x 2 - 160 + 128) -∗
      word8 (x 2 - 160 + 120) -∗ word8 (x 2 - 160 + 104) -∗ word8 (x 2 - 160 + 96) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call_body+0xa24#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv Hu S128 S120 S104 S96 H7 HW
  have h20 : 190 ≤ vcW nj d := by unfold vcW vcR; omega
  ihave ⟨-, Hs⟩ := (slots_split_top 170 (by unfold vcF; omega) (b := x 2 - 160 - 1360)
    (by unfold vcF; bv_omega)).1 $$ H7
  have T := vc_tyerr (pm := pm) (Φ := Φ) (y := y) (g := g) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega)
  rw [hy2, hy10] at T
  iapply T $$ HC HΦ Hv Hu S128 S120 S104 S96 Hs HW
end vm

set_option hygiene false in
/-- `Clobbers x w (2 :: 9 :: 23 :: callerSaved)` for the `updX` chain `hw` over `x`. -/
local macro "vclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))

set_option maxHeartbeats 16000000 in

spec_holds vm_call_body_spec := by
  iintro #HJH #IH
  unfold VCB
  imodintro
  iintro %HG %x %f %nj %d %n %Φ %pm %E %ob %vs %⟨hx0, hx3, hsp, hsl, hnj, hd, h12, hvl, hal, htop⟩
    #HC #HΦ #HRo #Hv Hvs Hsl Hst ⟨HW, HG, HJ, HD⟩ HK
  ihave #Hc := rtCtx_text $$ HC
  have hF : vcF = 20 := rfl
  have h20 : 190 ≤ vcW nj d := by unfold vcW vcR; omega
  ihave Hst := slots_mvk rfl (show vcW nj d = vcW nj d - vcF + 20 by unfold vcF; omega) $$ Hst
  ihave ⟨H7, Hf⟩ := (slots_split (b := x 2 - 160) (vcW nj d - vcF) 20 (by rw [hF]; bv_omega)).1 $$ Hst
  ihave ⟨H1, F0, F8, F16, F24, H6, Hu, ⟨%u88, S88⟩, ⟨%u96, S96⟩, ⟨%u104, S104⟩, ⟨%u120, S120⟩,
    ⟨%u128, S128⟩, ⟨%u136, S136⟩, ⟨%u152, S152⟩⟩ := (vcFr_cells x).1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    iapply vc_tyerr' (y := w) hsp hsl (by rw [← hw]; sl_simp; try exact hx0)
      (by rw [← hw]; sl_simp; exact hx3) (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp)
      $$ HC HΦ Hv Hu [S128] [S120] [S104] [S96] H7 HW
    all_goals (iexists _; iassumption)
  have ht : x 10 >>> 48#6 = 65532#64 := by simpa using hb
  ihave Hv' := valOk_open _ $$ Hv
  icases Hv' with (%hn | %hs | ⟨%k, %-, #Ho⟩)
  · exfalso; unfold IsNum at hn; revert ht hn; bv_decide
  · exfalso; unfold IsSpecial at hs; obtain ⟨h1, -⟩ := hs; revert ht h1; bv_decide
  ihave ⟨%dqT, HT, HretT⟩ := rtWorld_ty $$ HW Ho
  sl_step Hc
  sl_step Hc
  ihave %hpa := (show objAt (x 10 &&& ptrMask) k ⊢
      ⌜(x 10 &&& ptrMask).toNat % 16 = 0 ∧ 16 ≤ (x 10 &&& ptrMask).toNat ∧
        (x 10 &&& ptrMask).toNat < 2 ^ 47⌝ by
    unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Ho
  sl_step Hc with HT
  try any_goals (unfold ptrMask; bv_decide)
  try any_goals omega
  ihave HW := HretT $$ HT
  have hp : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb2
  · sl_regs w hw
    rcases k with cs | - | fi | -
    all_goals try (exfalso; revert hb2; simp [Kind.code]; done)
    ihave ⟨HW, #Hcs⟩ := rtWorld_consts $$ Ho HW
    iapply vc_fn (x := x) (f := f) (nj := nj) (d := d) (m := vs.length + n) (Φ := Φ) (pm := pm)
      (E := E) (ob := ob) (p := x 10 &&& ptrMask) (fi := fi) (a := x 11) (y := w) (g := f) (vs := vs)
      (n := n) hx0 hx3 rfl hsp hsl hnj hd hvl hal htop rfl
      (by rw [← hw]; sl_simp; try exact hx0) (by rw [← hw]; sl_simp; exact hx3)
      (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp; exact h12) (by rw [← hw]; sl_simp; exact hp) (by vclob) (fun _ _ => rfl)
      $$ [] H1 F0 F8 F16 F24 H6 Hu [S96] [S104] [S120] [S128] S88 S136 S152 H7 HG HJ HD HK Hvs Hsl HW
    · unfold rcx
      isplitr; · iexact HC
      isplitr; · iexact HΦ
      isplitr; · iexact HRo
      isplitr; · iexact Ho
      isplitr; · iexact Hcs
      isplitr; · iexact HJH
      unfold VC; imodintro; imodintro; iexact IH
    all_goals (iexists _; iassumption)
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · sl_regs w hw
    iapply vc_tyerr' (y := w) hsp hsl (by rw [← hw]; sl_simp; try exact hx0)
      (by rw [← hw]; sl_simp; exact hx3) (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp)
      $$ HC HΦ Hv Hu [S128] [S120] [S104] [S96] H7 HW
    all_goals (iexists _; iassumption)
  sl_regs w hw
  rcases k with cs | - | fi | -
  all_goals try (exfalso; revert hb2 hb3; simp [Kind.code]; done)
  iapply vc_nat (x := x) (f := f) (nj := nj) (d := d) (m := vs.length + n) (Φ := Φ) (pm := pm)
    (p := x 10 &&& ptrMask) (y := w) (g := f) (vs := vs) (n := n) hsp hsl hnj hvl hal rfl
    (by rw [← hw]; sl_simp; try exact hx0) (by rw [← hw]; sl_simp; exact hx3)
    (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp; exact h12) (by rw [← hw]; sl_simp; exact hp) (by vclob) (fun _ _ => rfl)
    $$ HC HΦ Ho H1 F0 F8 F16 F24 H6 Hu [S96] [S104] [S120] [S128] S88 S136 S152 H7 HG HJ HD HK Hvs Hsl HW
  all_goals (iexists _; iassumption)

end SafeJIT.Sep
