/-
`fmt_e`: loading the value into the bignum (`0x408e10`, `0x40914c`, `0x409163`, `0x40948c`).
-/
import SafeJIT.X86.Sep.FmtEDiv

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

/-- A point of the bignum setup at `pc`, for any exponent slot value. -/
def eBS (P : EP) (Pn neg : Nat) (up : BitVec 32) (pc : Addr) : Prop :=
  ∀ {ex : BitVec 32} {st ds : List Byte} (_ : st.length = 808) (_ : ds.length = 780) {f : Regs}
    {zero : BitVec 32} (_ : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (_ : f .RIP = pc),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x409163`: `__bn_mulpow(x, 5, edx)`. -/
theorem e_mulpow {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} :
    eBS P Pn neg up 0x409163#64 := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := P.S - 40) 30 4 (by bvo)).1 $$ Hs
  ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409172#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4]
  all_goals try (subst hra1; mside)
  ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
  have M := bn_mulpow_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [show (f .GPR)[7]! = eBn by pfxreg; try rfl, show (f .GPR)[4]! = P.S - 8 by pfxreg; rw [h4],
    show P.S - 8 - 32 = P.S - 40 by bvo] at M
  iapply M $$ Ht Hbn Hs3 Hra
  iintro %f' %hx ⟨Hbn, Hs3⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  rw [hra1] at hrip'
  have m12 := (hcs' 12 (by decide)).trans k12
  have m14 := (hcs' 14 (by decide)).trans k14
  have m15 := (hcs' 15 (by decide)).trans k15
  ihave Hra : slots (P.S - 8) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 30 4 (by bvo) $$ Hs Hs3
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
  clear hgpr hzmm
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip := hrip'
  generalize hG1 : f' .GPR = G1 at *
  have e4 : G1[4]! = P.S := by rw [h4']; bvo
  xstep Hc
  iapply (e_div hP hst hds
    ⟨hcfg, by rw [hgpr]; exact e4, by rw [hgpr]; exact m15, by rw [hgpr]; exact m14, by rw [hgpr]; exact m12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$
    Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe


set_option maxHeartbeats 8000000 in
/-- `0x40948c`: a negative binary exponent; `x *= 5^-e2` and the decimal exponent `e2`. -/
theorem e_bn_neg {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} :
    eBS P Pn neg up 0x40948c#64 := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, gpr32 f 0 = v := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 4 (P.S + 16) _]
  xstep Hc with H16 writes (bytesOf 4 v)
  all_goals try rw [h4, show P.S + 16#64 = P.S + 16 by bv_omega]
  all_goals try rw [hv]
  all_goals try pfmside4
  ihave H16 := ptsN_of_bytes $$ H16
  xstep Hc
  iapply (e_mulpow hP (ex := v) hst hds
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$
    Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe


set_option maxHeartbeats 8000000 in
/-- `0x408e3a`: after `__bn_shl`, the decimal exponent `0`. -/
theorem e_bn_shl_done {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} :
    eBS P Pn neg up 0x408e3a#64 := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 16) _]
  xstep Hc with H16 writes (bytesOf 4 0#32)
  all_goals try rw [h4, show P.S + 16#64 = P.S + 16 by bv_omega]
  all_goals try pfmside4
  ihave H16 := ptsN_of_bytes $$ H16
  iapply (e_div hP (ex := 0#32) hst hds
    ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$
    Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe

set_option maxHeartbeats 8000000 in
/-- `0x408e26`: after `__bn_set`, scale by `2^e2` (or `5^-e2`). -/
theorem e_bn_set_done {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} :
    eBS P Pn neg up 0x408e26#64 := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (e_bn_neg hP (ex := ex) hst hds
      ⟨hcfg, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr]; exact h14, by rw [hgpr]; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
    unfold eMS; iframe
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := P.S - 24) 32 2 (by bvo)).1 $$ Hs
  ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408e3a#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4]
  all_goals try (subst hra1; mside)
  ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
  have M := bn_shl_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [show (f .GPR)[7]! = eBn by pfxreg; try rfl, show (f .GPR)[4]! = P.S - 8 by pfxreg; rw [h4],
    show P.S - 8 - 16 = P.S - 24 by bvo] at M
  iapply M $$ Ht Hbn Hs3 Hra
  iintro %f' %hx ⟨Hbn, Hs3⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  rw [hra1] at hrip'
  have m12 := (hcs' 12 (by decide)).trans k12
  have m14 := (hcs' 14 (by decide)).trans k14
  have m15 := (hcs' 15 (by decide)).trans k15
  ihave Hra : slots (P.S - 8) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 32 2 (by bvo) $$ Hs Hs3
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
  iapply (e_bn_shl_done hP (ex := ex) hst hds
    ⟨hcfg', by rw [h4']; bvo, m15, m14, m12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip') $$
    Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe


set_option maxHeartbeats 8000000 in
/-- `0x409156`: after `__bn_set` of a subnormal, the binary exponent `-1074`. -/
theorem e_bn_sub_done {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} :
    eBS P Pn neg up 0x409156#64 := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 16) _]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = 0xfffffbce#32 := ⟨_, rfl⟩
  xstep Hc with H16 writes (bytesOf 4 v)
  all_goals try rw [h4, show P.S + 16#64 = P.S + 16 by bv_omega]
  all_goals try (subst hv; pfmside4)
  ihave H16 := ptsN_of_bytes $$ H16
  xstep Hc
  iapply (e_mulpow hP (ex := v) hst hds
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip) $$
    Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe

set_option maxHeartbeats 8000000 in
/-- `__bn_set(x, m)` at `pc`, `n` instructions after `pc0`, returning to `ra`. -/
theorem e_bn_set {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} {pc ra : Addr}
    (hpc : (pc = 0x408e10#64 ∧ ra = 0x408e26#64) ∨ (pc = 0x40914c#64 ∧ ra = 0x409156#64))
    (hK' : eBS P Pn neg up ra) : eBS P Pn neg up pc := by
  intro ex st ds hst hds f zero hK hrip
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  rcases hpc with ⟨rfl, hra⟩ | ⟨rfl, hra⟩
  case' inl => xstep Hc; xstep Hc
  all_goals
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
    ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
    rw [ptsN_eq_bytes 8 (P.S - 8) w0]
    xstep Hc
    xstep Hc with Hra writes (bytesOf 8 ra)
    all_goals try rw [h4]
    all_goals try (subst hra; mside)
    ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra) $$ [Hra]
    · rw [← bytesOf_qword]; iexact Hra
    have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
    have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
    have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
    have M := bn_set_spec (E := P.E) (Φ := P.Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    rw [show (f .GPR)[7]! = eBn by pfxreg; try rfl, show (f .GPR)[4]! = P.S - 8 by pfxreg; rw [h4]] at M
    iapply M $$ Ht Hbn Hra
    iintro %f' %hx Hbn Hra
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    have m12 := (hcs' 12 (by decide)).trans k12
    have m14 := (hcs' 14 (by decide)).trans k14
    have m15 := (hcs' 15 (by decide)).trans k15
    ihave Hra : slots (P.S - 8) 1 $$ [Hra]
    · iapply slots_of_ptsN (w := ra); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
    ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
    iapply (hK' (ex := ex) hst hds
      ⟨hcfg', by rw [h4']; bvo, m15, m14, m12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip') $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
    unfold eMS; iframe


theorem e_bn_norm {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} : eBS P Pn neg up 0x408e10#64 :=
  e_bn_set hP (.inl ⟨rfl, rfl⟩) (e_bn_set_done hP)

theorem e_bn_subn {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} : eBS P Pn neg up 0x40914c#64 :=
  e_bn_set hP (.inr ⟨rfl, rfl⟩) (e_bn_sub_done hP)

end SafeJIT.X86.Sep
