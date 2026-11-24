import SafeJIT.RV.Jit.GSetL

/-! # `gen_set_local`: the whole generator. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]


omit G [GDeps] in
theorem convSt_zero (l : Nat) (s : JS) : convSt l 0 s = s := by
  simp [convSt, convW, convK]

omit G [GDeps] in
theorem convSt_eq (l c : Nat) (s : JS) :
    { s with buf := s.buf ++ convW l s.parg s.pkind s.pb c, pkind := convK l s.parg s.pkind s.pb c } =
      convSt l c s := rfl

/-- The registers `gen_set_local` has changed when it reaches `+0x44`. -/
def smT : List Nat := [21, 20, 22, 9, 13, 14, 19, 2, 15]

set_option maxHeartbeats 32000000 in
/-- `gen_set_local` from `+0x44`, when there is something to convert. -/
theorem setl_mid {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS} {l d : Nat}
    {w0 w1 w6 w8 : BitVec 64}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x smT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 + 18446744073709551536#64) (x9 : x 9 = e.j)
    (x14 : x 14 = BitVec.ofNat 64 (d - 1 - s.pb)) (x15 : x 15 = BitVec.ofNat 64 s.pb)
    (x19 : x 19 = BitVec.ofNat 64 (d - 1)) (x20 : x 20 = BitVec.ofNat 64 l)
    (x21 : x 21 = BitVec.ofNat 64 (min (d - 1 - s.pb) 8)) (x22 : x 22 = BitVec.ofNat 64 d)
    (hpd : s.pb < d - 1) (hll : l < s.ltype.length) (hl16 : l < 65536) (hds : d ≤ s.stype.length)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e (n - 10) (y 2 + 18446744073709551536#64) s -∗
      ptsN (y 2 - 80#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 80#64 + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (y 2 - 80#64 + 8 + 8) (.own 1) rwPerm 8 (y 22) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w8 -∗
      ptsN (y 2 - 80#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗
        gW e n (y 2) (setlT e.i l (d - 1) (convSt l (min (d - 1 - s.pb) 8) s)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_set_local+0x44#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold smT at hT
  have hx8 : x 8 = y 8 := hT 8 (by decide)
  have hx18 : x 18 = y 18 := hT 18 (by decide)
  have hx23 : x 23 = y 23 := hT 23 (by decide)
  have hclT := hT
  clear hT
  have hpmr := e.hpm
  sl_step Hc
  rw [x14, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]
  simp only [show 0 < d - 1 - s.pb by omega, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  sl_step Hc with F8
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hlp := conv_loop (e := e) (Φ := Φ) (n := n - 10) (f := f) (sp := y 2 + 18446744073709551536#64)
    (l := l) (c := min (d - 1 - s.pb) 8) (by omega) (by omega) (by bv_omega) (by omega) (by omega)
    (min (d - 1 - s.pb) 8 - 1) 0 z s (by omega) (by omega) (by omega) (by assumption) (by assumption)
    (by assumption) (by assumption) (by rfacts; try rfl) (by assumption) (by assumption) (by assumption)
    (by rfacts; try rfl) (by omega)
  rw [Nat.add_zero, show min (d - 1 - s.pb) 8 - 1 + 1 = min (d - 1 - s.pb) 8 by omega] at hlp
  iapply hlp $$ [] HW
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x' %hx' HW
  clear hlp
  rcarry hx'
  sl_step Hc with F8
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F6
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_regs z1 hz1
  rcarry hz1
  have hcw := convW_len hl16 (pa := s.parg) (min (d - 1 - s.pb) 8) s.pkind s.pb
  iapply setl_tail (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z1) (s := convSt l (min (d - 1 - s.pb) 8) s)
    (l := l) (d := d) hn hn' hsp (by rret) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by omega) (by exact hll) hl16 (by exact hds) hd
    (by simp only [convSt, List.length_append]; omega) $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr rfl (convSt_eq l (min (d - 1 - s.pb) 8) s) $$ HW

set_option maxHeartbeats 32000000 in
/-- `gen_set_local(j, l, d)`. -/
theorem w_setLocal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {l d : Nat}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 l)
    (h12 : y 12 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d) (hll : l < s.ltype.length) (hl16 : l < 65536)
    (hds : d ≤ s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_set_local#64 y f s (genSetLocal l (d : Int)) noRes := by
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  rw [exec_setLocal hd1 hd (by omega)]
  ihave ⟨Hf, HW⟩ := (gW_push 10 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hpb, HPb, HVp⟩ := jVirt_pb e.j $$ HV
  rinit y
  have hj0 : e.j = y 10 := hc.r10.symm
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have hpmr := e.hpm
  sl_step Hc with HPb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  ihave HV := HVp $$ %s.pb %hpb HPb
  ihave HW : gW e (n - 10) (y 2 - 80#64) s $$ [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hy12 : y 12 = BitVec.ofNat 64 d := (hclT 12 (by decide)).symm.trans h12
  have hsx : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d + 18446744073709551615#64)) =
      BitVec.ofNat 64 (d - 1) := by
    have := sext_pred (L := d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this
  rw [hsx] at r14 r19
  rw [hy12, hsx]
  have K' : ∀ s', convSt l (min (d - 1 - s.pb) NPOOL) s = s' → ⊢ (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes () (y' 10)⌝ -∗
      gW e n (y 2) (setlT e.i l (d - 1) (convSt l (min (d - 1 - s.pb) NPOOL) s)) -∗
      WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
    (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gW e n (y 2) (setlT e.i l (d - 1) s') -∗
      WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) := by
    intro s' hs'
    subst hs'
    iintro K %y' %hcl HW
    iapply K $$ %y' %⟨hcl, trivial⟩ HW
  by_cases hpd : s.pb < d - 1
  · ihave K := K' (convSt l (min (d - 1 - s.pb) 8) s) rfl $$ K
    rw [sext_ofNat hpb, subw_ofNat (Nat.le_of_lt hpd) (by omega)] at r14
    rw [sext_ofNat hpb, subw_ofNat (Nat.le_of_lt hpd) (by omega)]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slt_ofNat64 (by omega) (by omega)]
    rw [sext_ofNat hpb] at r15
    sl_cases h8
    · have h8' : 8 < d - 1 - s.pb := by simpa using h8
      iapply setl_mid (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z) (s := s) (l := l) (d := d) hn hn' hsp0
        (Clobbers.mono hclT (by decide)) r0 r3 r2 r9 r14 r15 r19 r20 (by rw [r21, Nat.min_eq_right (by omega)]; try rfl)
        r22 hpd hll hl16 hds hd hl $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply gW_congr (by bv_omega) rfl $$ HW
    · have h8' : d - 1 - s.pb ≤ 8 := by simp at h8; omega
      sl_step Hc
      sl_regs z1 hz1
      rcarry hz1
      iapply setl_mid (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z1) (s := s) (l := l) (d := d) hn hn' hsp0
        (Clobbers.mono hclT (by decide)) r0 r3 r2 r9 r14 r15 r19 r20 (by rw [r21, Nat.min_eq_left h8'])
        r22 hpd hll hl16 hds hd hl $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply gW_congr (by bv_omega) rfl $$ HW
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, subw_le (by omega) hpb (by omega)]
    simp only [Bool.false_eq_true, if_false]
    sl_step Hc
    sl_step Hc
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, r14, subw_le (by omega) hpb (by omega)]
    simp only [Bool.not_false, if_true]
    sl_regs z1 hz1
    rcarry hz1
    ihave K := K' s (by rw [show min (d - 1 - s.pb) NPOOL = 0 by omega, convSt_zero]) $$ K
    iapply setl_tail (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z1) (s := s)
      (l := l) (d := d) hn hn' hsp0 (by rret) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) hd1 hll hl16 hds hd (by omega) $$ [] [HW] F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply gW_congr (by bv_omega) rfl $$ HW

end SafeJIT.Jit
