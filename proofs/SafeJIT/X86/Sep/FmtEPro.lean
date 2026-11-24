/-
`fmt_e`: the precision and the classification of the value (`0x408df4`–`0x408e10`, `0x408fe5`,
`0x4090ef`).
-/
import SafeJIT.X86.Sep.FmtEBn

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

omit G in
theorem fe_ofBool1 {x : BitVec 32} (h : BitVec.ofBool (x == 0#32) = 1#1) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  have hb : (x == 0#32) = false := beq_eq_false_iff_ne.mpr hx
  rw [hb] at h
  exact absurd h (by decide)

set_option maxHeartbeats 8000000 in
/-- `0x408fe5`: a zero exponent field; zero (`0x408fee`) or subnormal (`0x40914c`). -/
theorem e_cls {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} {st ds : List Byte}
    (hst : st.length = 808) (hds : ds.length = 780) {f : Regs} {zero : BitVec 32}
    (hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (hrip : f .RIP = 0x408fe5#64)
    (h13 : (f .GPR)[13]!.setWidth 32 = 0) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (e_bn_subn hP hst hds
      ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$ Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
  · ihave HM := eMS_eMR P Pn neg up ex st ds hst hds $$ HM
    ihave K := e_exit hP $$ Ht HKp Hbn
    iapply (e_zero hP hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15) (by rw [hgpr]; exact h14)
      (by rw [hgpr]; exact h12) (by rw [hgpr]; exact h13) hW hneg hPn hB hBw hBr hr) $$
      Hc Ht Hro Hdot Hm HM Hos Hk HS K

set_option maxHeartbeats 8000000 in
/-- `0x408e07` / `0x40f5a9d`: a zero exponent field (`0x408fe5`) or a normal value (`0x408e10`). -/
theorem e_disp {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} {pc : Addr}
    (hpc : pc = 0x408e07#64 ∨ pc = 0x4090fd#64) : eBS P Pn neg up pc := by
  intro ex st ds hst hds f zero hK hrip
  have hK' := hK
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  have e13 : gpr32 f 13 = G0[13]!.setWidth 32 := by unfold gpr32; rw [hG]
  rcases hpc with rfl | rfl
  · xstep Hc
    xstep Hc
    rw [e13] at hrip
    split at hrip
    · rename_i hz
      iapply (e_cls hP hst hds
        ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by rw [hgpr]; exact fe_ofBool1 hz)) $$
        Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
    iapply (e_bn_norm hP hst hds
      ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$ Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
  · xstep Hc
    xstep Hc
    rw [e13] at hrip
    split at hrip
    · rename_i hz
      iapply (e_cls hP hst hds
        ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by rw [hgpr]; exact fe_ofBool1 hz)) $$
        Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
    xstep Hc
    iapply (e_bn_norm hP hst hds
      ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$ Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp

theorem fe_prec_pos {p : BitVec 32} (h : ¬BitVec.ofBool p.msb = 1#1) :
    p.toNat < 2 ^ 31 ∧ p.toInt.toNat = p.toNat ∧ BitVec.signExtend 64 p = BitVec.ofNat 64 p.toNat ∧
      BitVec.ofNat 32 p.toNat = p := by
  have hm : p.msb = false := by cases hh : p.msb <;> simp_all
  have hl : p.toNat < 2 ^ 31 := by
    have := BitVec.msb_eq_toNat (x := p); simp [hm] at this; omega
  refine ⟨hl, ?_, ?_, by simp⟩
  · rw [BitVec.toInt_eq_toNat_of_msb hm]; simp
  · rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 8000000 in
/-- `0x408df4`: the precision (`6` if negative), then the classification. -/
theorem e_body {P : EP} (hP : EOk P) {f : Regs} {up : BitVec 32} {neg : Nat} {zero : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408df4#64) (h4 : (f .GPR)[4]! = P.S)
    (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc) (hWu : P.W → up = 0) (hneg : neg ≤ 1) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ slots (P.S - 280) 35 -∗ word8 P.S -∗
      ptsN (P.S + 8) (.own 1) rwPerm 4 up -∗ (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) -∗
      word8 (P.S + 16) -∗ word8 (P.S + 24) -∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) -∗
      word8 (P.S + 40) -∗ anyBytes (P.S + 48) 16 -∗ anyBytes (P.S + 64) 808 -∗ anyBytes eDig 780 -∗
      bnAt eBn -∗ osIs P.os -∗ sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗
      ptsN (P.spc + 16) (.own 1) rwPerm 4 P.prec -∗ eSaves P -∗ bytesQ P.sp P.dq' P.pm' (qword P.ra) -∗ eK P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm Hs H0 H8 H12 H16 H24 H32 H40 H48 H64 HD Hbn Hos Hk HS Hp Hsv Hra K
  ihave ⟨%w16, H16⟩ := H16
  ihave ⟨H16, H20⟩ := (ptsN8_split (P.S + 16) w16).1 $$ H16
  ihave ⟨%w24, H24⟩ := H24
  ihave ⟨H24, H28⟩ := (ptsN8_split (P.S + 24) w24).1 $$ H24
  ihave ⟨%st, %hst, H64⟩ := fd_anyBytes_open _ _ $$ H64
  ihave ⟨%ds, %hds, HD⟩ := fd_anyBytes_open _ _ $$ HD
  rw [show P.S + 24 + 4 = P.S + 28 by bvo, show P.S + 16 + 4 = P.S + 20 by bvo]
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.spc + 16) P.prec]
  xstep Hc with Hp (v := P.prec)
  all_goals try rw [h14, show P.spc + 16#64 = P.spc + 16 by bvo]
  all_goals try pfmside4
  ihave Hp := ptsN_of_bytes $$ Hp
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, gpr32 f 0 = v := ⟨_, rfl⟩
  have hvp : v = P.prec := by
    rw [← hv]; unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  rw [ptsN_eq_bytes 4 (P.S + 28) _]
  xstep Hc with H28 writes (bytesOf 4 v)
  all_goals try rw [hv]
  all_goals try rw [h4, show P.S + 28#64 = P.S + 28 by bvo]
  all_goals try pfmside4
  ihave H28 := ptsN_of_bytes $$ H28
  subst hvp
  have e0 : gpr32 f 0 = P.prec := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have e0' : gpr32 f 0 = P.prec := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [e0] at hgpr
  rw [e0'] at hrip
  split at hrip
  · obtain ⟨v6, hv6⟩ : ∃ v : BitVec 32, v = 6#32 := ⟨_, rfl⟩
    rw [ptsN_eq_bytes 4 (P.S + 28) _]
    xstep Hc with H28 writes (bytesOf 4 v6)
    all_goals try rw [h4, show P.S + 28#64 = P.S + 28 by bvo]
    all_goals try (subst hv6; pfmside4)
    all_goals try pfmside4
    ihave H28 := ptsN_of_bytes $$ H28
    xstep Hc
    subst hv6
    have hB : neg + 6 + 7 ≤ eMax P.width P.prec := by unfold eMax; omega
    iapply (e_disp (Pn := 6) (neg := neg) (up := up) (ex := w16.extractLsb' 0 32) hP (.inr rfl) hst hds
      ⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self],
        hWu, hneg, by decide, hB, Nat.le_max_left _ _, hP.rmax, hP.r64⟩ hrip) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS [Hsv Hp Hra K]
    · unfold eMS; iframe
    unfold eKeep; iframe
  · obtain ⟨hl, hti, hse, hon⟩ := fe_prec_pos (by assumption)
    have hB : neg + P.prec.toNat + 7 ≤ eMax P.width P.prec := by unfold eMax; omega
    ihave H28 : ptsN (P.S + 28) (.own 1) rwPerm 4 (BitVec.ofNat 32 P.prec.toNat) $$ [H28]
    · rw [hon]; iexact H28
    iapply (e_disp (Pn := P.prec.toNat) (neg := neg) (up := up) (ex := w16.extractLsb' 0 32) hP (.inl rfl) hst hds
      ⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14,
        by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hse,
        hWu, hneg, hl, hB, Nat.le_max_left _ _, hP.rmax, hP.r64⟩ hrip) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS [Hsv Hp Hra K]
    · unfold eMS; iframe
    unfold eKeep; iframe

end SafeJIT.X86.Sep
