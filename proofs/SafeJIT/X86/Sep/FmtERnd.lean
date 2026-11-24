/-
`fmt_e`: rounding dispatch (`0x408f0d`–`0x408f3d`, `0x4094c7`).
-/
import SafeJIT.X86.Sep.FmtEHalf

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
theorem fe_jae64 {Pn nd : Nat} (hPn : Pn < 2 ^ 31) (hnd : nd ≤ 780) :
    BitVec.ofBool ((BitVec.ofNat 64 Pn + 1#64).usubOverflow (BitVec.ofNat 64 nd)) = 0#1 ↔ nd ≤ Pn + 1 := by
  have e : BitVec.ofNat 64 Pn + 1#64 = BitVec.ofNat 64 (Pn + 1) := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [e]
  simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : Pn + 1 < nd <;> simp [h] <;> omega

set_option maxHeartbeats 8000000 in
/-- `0x408f0d`: round the `nd` digits in `edig` to `Pn + 1` digits. -/
theorem e_round {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} {ds : List Byte} (hds : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hK : eRK P Pn neg up f os acc r B zero)
    (hrip : f .RIP = 0x408f0d#64) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 nd)
    (h7 : gpr32 f 7 = BitVec.ofNat 32 nd) (hnd : nd ≤ 780) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMD P Pn neg up ex ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  have k7 : gpr32 f 7 = BitVec.ofNat 32 nd := h7
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 16) _]
  xstep Hc with H16 (v := ex)
  all_goals try rw [h4, show P.S + 16#64 = P.S + 16 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  ihave H16 := ptsN_of_bytes $$ H16
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h12, h1] at hrip
  by_cases hge : nd ≤ Pn + 1
  · rw [if_pos ((fe_jae64 hPn hnd).2 hge)] at hrip
    xstep Hc with HD (v := ds.getD 0 0)
    all_goals try rw [show (4486368#64 : BitVec 64) = eDig + BitVec.ofNat 64 0 from rfl]
    all_goals try exact (huser 0 (by omega)).canonical
    all_goals try exact hdat.load1 (i := 0) (by omega)
    all_goals try exact hdat.readable hfit rfl (by omega)
    have q7 : gpr32 f 7 = BitVec.ofNat 32 nd := by
      rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
    xstep Hc
    xstep Hc
    xstep Hc
    ihave HM := eMD_eMR P Pn neg up ex ds hds $$ [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD]
    · unfold eMD; iframe
    iapply (e_exp hP (nd := nd) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14)
      (by pfxreg; exact h12) (by pfxreg; rw [q7]; apply BitVec.eq_of_toNat_eq; simp) hW hneg hnd hPn hB hBw hBr hr) $$
      Hc Ht Hro Hdot Hm HM Hos Hk HS K
  · rw [if_neg (by rw [fe_jae64 hPn hnd]; exact hge)] at hrip
    rw [ptsN_eq_bytes 4 (P.S + 28) _]
    xstep Hc with H28 (v := BitVec.ofNat 32 Pn)
    all_goals try rw [h4, show P.S + 28#64 = P.S + 28 by bv_omega]
    all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
    all_goals try exact hdat.loadW hfit
    all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    ihave H28 := ptsN_of_bytes $$ H28
    xstep Hc
    have g13 : gpr32 f 13 = BitVec.ofNat 32 (Pn + 1) := by
      simp only [gpr32]; pfxreg; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have ea : BitVec.signExtend 64 (gpr32 f 13) + 4486368#64 = eDig + BitVec.ofNat 64 (Pn + 1) := by
      rw [g13, fe_sext (by omega), show eDig = 0x4474e0#64 from rfl, BitVec.add_comm]
    xstep Hc
    have hl : Pn + 1 < ds.length := by rw [hds]; omega
    xstep Hc with HD (v := ds.getD (Pn + 1) 0)
    all_goals try rw [ea]
    all_goals try exact (huser (Pn + 1) hl).canonical
    all_goals try exact hdat.load1 (i := Pn + 1) hl
    all_goals try exact hdat.readable hfit rfl hl
    have q7 : gpr32 f 7 = BitVec.ofNat 32 nd := by rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
    have q13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (Pn + 1) := by
      pfxreg; apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    split at hrip
    · iapply (e_half hP hds ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by rw [← k7]; simp only [gpr32]; pfxreg; rw [hG])
          hnd (by omega)) $$ Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe
    · have q1 : gpr32 f 1 = BitVec.ofNat 32 Pn := by
        simp only [gpr32]; pfxreg; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      xstep Hc
      split at hrip
      · iapply (e_carry hP (nd := Pn + 1) (by omega) Pn (by omega) hds
          ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
            hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by pfxreg; rw [q1, fe_sext hPn])) $$
          Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
        unfold eMD; iframe
      · iapply (e_r0 hP (nd := Pn + 1) hds
          ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
            hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by omega)) $$
          Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
        unfold eMD; iframe
