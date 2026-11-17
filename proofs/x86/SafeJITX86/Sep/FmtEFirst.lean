/-
`fmt_e`: the decimal point (`0x40ebe6`) and the first digit (`0x40ea27`).
-/
import SafeJITX86.Sep.FmtEDig

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_divsmall_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40ebe6`: the decimal point, then the fraction digits. -/
theorem e_dot {P : EP} (hP : EOk P) {Pn neg nt fl nd : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x40ebe6#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl)
    (h0 : (f .GPR)[0]! + 1#64 = BitVec.ofNat 64 acc.length) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 acc.length)
    (hnd : nd ≤ 780) (hP1 : 1 ≤ Pn) (hB : Pn + nt + fl + 1 ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x40e730#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  ihave ⟨%ho, %fp, Hfp, Hlen, HT⟩ := sinkAt_open $$ Hk
  rw [ptsN_eq_bytes 8 P.o fp]
  xstep Hc with Hfp (v := fp)
  all_goals try rw [h15]
  all_goals try mside
  xstep Hc
  xstep Hc
  have hr1 : 1 ≤ r := by omega
  have hE := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := [46]) (B' := B - 1) (W := P.W) (W' := P.W)
    (B := B) (SameFds.refl os) (by simp; omega) (fun h => .inl h)
  simp only [List.length_singleton] at hE
  ihave K := hE $$ K
  have eL : BitVec.ofNat 64 (acc ++ [46]).length = BitVec.ofNat 64 (acc.length + 1) := by simp
  by_cases hf : fp = 0
  · subst hf
    rw [if_pos (by decide)] at hrip
    icases HT with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    rotate_left
    · exact absurd rfl hne
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8), ptsN_eq_bytes 8 (P.o + 8 + 8) cap, ptsN_eq_bytes 8 (P.o + 8) buf]
    have hL1 : (BitVec.ofNat 64 (acc.length + 1)).toNat = acc.length + 1 := by
      rw [BitVec.toNat_ofNat]; omega
    xstep Hc
    xstep Hc with Hcap (v := cap)
    all_goals try rw [h15, show P.o + 16#64 = P.o + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    have e0 : G0[0]! + 2#64 = BitVec.ofNat 64 (acc.length + 1) := by
      rw [BitVec.ofNat_add, ← h0]; bv_omega
    rw [e0] at hrip
    by_cases hc : acc.length + 1 < cap.toNat
    · obtain ⟨hk1, hlr', hws', hpre'⟩ := sinkBuf_put_st 46 hr1 hlr hws hpre hc
      rw [if_neg (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc with Hbuf (v := buf)
      all_goals try rw [h15, show P.o + 8#64 = P.o + 8 by bv_omega]
      all_goals try mside
      xstep Hc with Hws writes (ws.set acc.length 46)
      all_goals try rw [h2]
      all_goals try exact (huser _ hk1).canonical
      all_goals try exact hdat.readable hfit rfl (by omega)
      all_goals try exact hdat.writable hfit rfl (by omega)
      all_goals try exact writes_store1 hk1 _
      all_goals try exact hdat.store1 (by omega) hk1 _
      xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      xstep Hc
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (r := r - 1) ho hlr' hws' hpre' $$ [Hfp Hlen Hbuf Hcap Hws]
      · rw [eL]; iframe
      iapply (e_digs hP (fl := fl) (nd := nd) hw hcfg hrip (by xreg; exact h4) (by xreg; exact h15)
        (by xreg; exact h14) (by xreg; exact h12) (by xreg; exact h13) (fun h => by xreg; exact h5 h)
        hnd hP1 (by omega) (by omega) (by omega)) $$
        Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
    · obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip 46 hr1 hlr hws hpre hc
      rw [if_pos (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try rw [h2, ← BitVec.ofNat_add]
      all_goals try mside
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (r := r - 1) ho hlr' hws' hpre' $$ [Hfp Hlen Hbuf Hcap Hws]
      · rw [eL]; iframe
      iapply (e_digs hP (fl := fl) (nd := nd) hw hcfg hrip (by xreg; exact h4) (by xreg; exact h15)
        (by xreg; exact h14) (by xreg; exact h12) (by xreg; exact h13) (fun h => by xreg; exact h5 h)
        hnd hP1 (by omega) (by omega) (by omega)) $$
        Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
  · rw [if_neg (by rw [show (fp == 0) = false by simpa using hf]; decide)] at hrip
    icases HT with (⟨%h, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HF⟩)
    · exact absurd h hf
    xstep Hc
    xstep Hc
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
    ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
    rw [ptsN_eq_bytes 8 (P.S - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ec01#64 := ⟨_, rfl⟩
    xstep Hc with Hra writes (bytesOf 8 ra1)
    all_goals try rw [h4]
    all_goals try (subst hra1; mside)
    ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [Hra]
    · rw [← bytesOf_qword]; iexact Hra
    have q6 : (f .GPR)[6]! = &"."#64 := by xreg; try rfl
    have q2 : (f .GPR)[2]! = 1#64 := by xreg
    have k5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl := fun h => by xreg; exact h5 h
    have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by xreg; exact h12
    have k13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by xreg; exact h13
    have k14 : (f .GPR)[14]! = P.spc := by xreg; exact h14
    have k15 : (f .GPR)[15]! = P.o := by xreg; exact h15
    iapply (e_write (P := P) (bs := [46]) (dq := .discard) (p := P.pm) (fp := fp) hcfg hrip
      (by xreg; rw [h4]) (by xreg) hout (by rw [q2]; rfl)) $$ Ht Hs Hra Hos HF [Hdot]
    · rw [q6]; iexact Hdot
    iintro %f' %os' %pos' %⟨hx, hs⟩ Hs Hos HF -
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    rw [hra1] at hrip'
    have m5 := fun h => (hcs' 5 (by decide)).trans (k5 h)
    have m12 := (hcs' 12 (by decide)).trans k12
    have m13 : (f' .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by rw [hcs' 13 (by decide)]; exact k13
    have m14 := (hcs' 14 (by decide)).trans k14
    have m15 := (hcs' 15 (by decide)).trans k15
    clear hgpr hzmm
    clear hcfg hrip
    rename_i hcfg0 hrip0
    have hcfg := hcfg'
    have hrip := hrip'
    generalize hG1 : f' .GPR = G1 at *
    have e4 : G1[4]! = P.S := by rw [h4']; bvo
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8)]
    xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
    all_goals try rw [m15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
    all_goals try rw [m15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    ihave Hlen := ptsN_of_bytes $$ Hlen
    ihave Hfp : ptsN P.o sinkQ rwPerm 8 fp $$ [Hfp]
    · rw [ptsN_eq_bytes]; iexact Hfp
    ihave Hk := sinkAt_file (os := os') (acc := acc ++ [46]) (r := r - 1) ho hf (hout.of_same hs)
      $$ [Hfp Hlen Hw1 Hw2 HF]
    · rw [eL]; iframe
    have hE2 := eEnd_step (P := P) (acc1 := acc ++ [46]) (r1 := r - 1) (d := []) (B' := B - 1)
      (W := P.W) (W' := P.W) (B := B - 1) hs (by simp) (fun h => .inl h)
    simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hE2
    ihave K := hE2 $$ K
    iapply (e_digs hP (fl := fl) (nd := nd) hw hcfg hrip (by xreg; exact e4) (by xreg; exact m15)
      (by xreg; exact m14) (by xreg; exact m12) (by xreg; exact m13) (fun h => by xreg; exact m5 h)
      hnd hP1 (by omega) (by omega) (by omega)) $$
      Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

end SafeJIT.X86.Sep
