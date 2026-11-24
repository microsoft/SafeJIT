/-
`fmt_e`: rounding the digits in `edig` (`0x408f0d`–`0x4091f0`).
-/
import SafeJIT.X86.Sep.FmtEExp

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

/-- `fmt_e`'s frame while rounding: the digits `ds` in `edig`, the decimal exponent `ex` at `S + 16`. -/
abbrev eMD (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (ds : List Byte) : IP :=
  iprop(slots (P.S - 280) 35 ∗ eRest P ∗ ptsN (P.S + 8) (.own 1) rwPerm 4 up ∗
    (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) ∗ ptsN (P.S + 16) (.own 1) rwPerm 4 ex ∗
    (∃ j : BitVec 32, ptsN (P.S + 20) (.own 1) rwPerm 4 j) ∗
    ptsN (P.S + 28) (.own 1) rwPerm 4 (BitVec.ofNat 32 Pn) ∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) ∗
    word8 (P.S + 40) ∗ anyBytes (P.S + 48) 16 ∗ anyBytes (P.S + 64) 32 ∗ bytesAt eDig rwPerm ds)

/-- The common hypotheses of the rounding steps. -/
abbrev eRK (P : EP) (Pn neg : Nat) (up : BitVec 32) (f : Regs) (os : OS) (acc : List Byte) (r B : Nat)
    (zero : BitVec 32) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = P.S ∧ (f .GPR)[15]! = P.o ∧ (f .GPR)[14]! = P.spc ∧
    (f .GPR)[12]! = BitVec.ofNat 64 Pn ∧ (P.W → up = 0) ∧ neg ≤ 1 ∧ Pn < 2 ^ 31 ∧
    neg + Pn + 7 ≤ B ∧ P.width.toNat ≤ B ∧ B ≤ r ∧ r < 2 ^ 64

theorem eMD_eMR (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (ds : List Byte) (hds : ds.length = 780) :
    eMD P Pn neg up ex ds ⊢ eMR P Pn neg up := by
  iintro ⟨Hs, HR, H8, H12, H16, ⟨%j, H20⟩, H28, H32, H40, H48, H64, HD⟩
  ihave HD := anyBytes_of hds $$ HD
  ihave H16 := ptsN8_join (P.S + 16) ex j $$ [H16 H20]
  · isplitl [H16]; · iexact H16
    rw [show P.S + 16 + 4 = P.S + 20 by bvo]; iexact H20
  unfold eMR; iframe
  iexists _; iexact H16

set_option maxHeartbeats 8000000 in
/-- `0x408f43`: the first digit from `edig`, then the exponent tail. -/
theorem e_r0 {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} {ds : List Byte} (hds : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hK : eRK P Pn neg up f os acc r B zero)
    (hrip : f .RIP = 0x408f43#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd) (hnd : nd ≤ 780) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMD P Pn neg up ex ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  xstep Hc with HD (v := ds.getD 0 0)
  all_goals try rw [show (4486368#64 : BitVec 64) = eDig + BitVec.ofNat 64 0 from rfl]
  all_goals try exact (huser 0 (by omega)).canonical
  all_goals try exact hdat.load1 (i := 0) (by omega)
  all_goals try exact hdat.readable hfit rfl (by omega)
  xstep Hc
  ihave HM := eMD_eMR P Pn neg up ex ds hds $$ [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD]
  · unfold eMD; iframe
  iapply (e_exp hP (nd := nd) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14)
    (by pfxreg; exact h12) (by pfxreg; exact h13) hW hneg hnd hPn hB hBw hBr hr) $$ Hc Ht Hro Hdot Hm HM Hos Hk HS K

omit G in
theorem fe_sub_eq (a b : BitVec 8) : BitVec.ofBool (a - b == 0) = 1#1 ↔ a = b := by
  bv_decide

omit G in
theorem fe_sext {w : Nat} (hw : w < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by
  have hm : (BitVec.ofNat 32 w).msb = false := by
    rw [BitVec.msb_eq_toNat]; simp [BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem fe_km1 {k : Nat} (hk : k < 780) :
    BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 k - 1#64) - 4294967295#32 == 0) = 1#1 ↔ k = 0 := by
  have hx : BitVec.ofNat 64 k < 780#64 := by rw [BitVec.lt_def]; simp; omega
  have key : ∀ x : BitVec 64, x < 780#64 →
      (BitVec.ofBool (BitVec.setWidth 32 (x - 1#64) - 4294967295#32 == 0) = 1#1 ↔ x = 0) := by
    intro x; bv_decide
  rw [key _ hx]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; subst h; rfl

/-- The carry loop at `0x409194`, at digit `k`. -/
def eCS (P : EP) (Pn neg nd : Nat) (up ex : BitVec 32) (k : Nat) : Prop :=
  ∀ {ds : List Byte} (_ : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (_ : eRK P Pn neg up f os acc r B zero)
    (_ : f .RIP = 0x409194#64) (_ : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (_ : (f .GPR)[2]! = BitVec.ofNat 64 k),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMD P Pn neg up ex ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem e_carry_step {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780) (k : Nat)
    (hk : k < 780) (hnext : 0 < k → eCS P Pn neg nd up ex (k - 1)) : eCS P Pn neg nd up ex k := by
  intro ds hds f os acc r B zero hK hrip h13 h2
  have hK' := hK
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  have ea : G0[2]! + 4486368#64 = eDig + BitVec.ofNat 64 k := by
    rw [h2, show eDig = 0x4474e0#64 from rfl]; bv_omega
  xstep Hc with HD (v := ds.getD k 0)
  all_goals try rw [ea]
  all_goals try exact (huser k (by omega)).canonical
  all_goals try exact hdat.load1 (i := k) (by omega)
  all_goals try exact hdat.readable hfit rfl (by omega)
  xstep Hc
  by_cases h9 : ds.getD k 0 = 9#8
  · rw [if_pos ((fe_sub_eq _ _).2 h9)] at hrip
    xstep Hc with HD writes (ds.set k 0#8)
    all_goals try rw [ea]
    all_goals try exact (huser _ (show k < ds.length by omega)).canonical
    all_goals try exact hdat.readable hfit rfl (by omega)
    all_goals try exact hdat.writable hfit rfl (by omega)
    all_goals try exact writes_store1 (show k < ds.length by omega) _
    all_goals try exact hdat.store1 (by omega) (show k < ds.length by omega) _
    xstep Hc
    have r2 : gpr32 f 2 = (BitVec.ofNat 64 k - 1#64).setWidth 32 := by simp only [gpr32]; pfxreg; rw [h2]
    xstep Hc
    xstep Hc
    rw [r2] at hrip
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos ((fe_km1 hk).2 rfl)] at hrip
      xstep Hc with HD writes ((ds.set 0 0#8).set 0 1#8)
      all_goals try rw [show (4486368#64 : BitVec 64) = eDig + BitVec.ofNat 64 0 from rfl]
      all_goals try exact (huser 0 (by simp [hds])).canonical
      all_goals try exact hdat.readable hfit rfl (by simp [hds])
      all_goals try exact hdat.writable hfit rfl (by simp [hds])
      all_goals try exact writes_store1 (show 0 < (ds.set 0 0#8).length by simp [hds]) _
      all_goals try exact hdat.store1 (by simp [hds]) (show 0 < (ds.set 0 0#8).length by simp [hds]) _
      xstep Hc
      xstep Hc
      xstep Hc
      ihave HM := eMD_eMR P Pn neg up ex ((ds.set 0 0#8).set 0 1#8) (by simp [hds]) $$
        [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD]
      · unfold eMD; iframe
      iapply (e_exp hP (nd := nd) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14)
        (by pfxreg; exact h12) (by pfxreg; exact h13) hW hneg hnd hPn hB hBw hBr hr) $$ Hc Ht Hro Hdot Hm HM Hos Hk HS K
    · rw [if_neg (by rw [fe_km1 hk]; exact hk0)] at hrip
      iapply (hnext (by omega) (ds := ds.set k 0#8) (by simp [hds])
        ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; exact h13)
        (by pfxreg; rw [h2]; apply BitVec.eq_of_toNat_eq; simp; omega)) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe
  · rw [if_neg (by rw [fe_sub_eq]; exact h9)] at hrip
    have g2 : gpr32 f 2 = BitVec.ofNat 32 k := by
      simp only [gpr32]; first | pfxreg | skip
      try rw [hgpr]
      rw [h2]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have eb : BitVec.signExtend 64 (gpr32 f 2) + 4486368#64 = eDig + BitVec.ofNat 64 k := by
      rw [g2, fe_sext (by omega), show eDig = 0x4474e0#64 from rfl, BitVec.add_comm]
    xstep Hc
    xstep Hc with HD writes (ds.set k (ds.getD k 0 + 1)) (v := ds.getD k 0)
    all_goals try rw [eb]
    all_goals try exact (huser k (by omega)).canonical
    all_goals try exact hdat.load1 (i := k) (by omega)
    all_goals try exact hdat.readable hfit rfl (by omega)
    all_goals try exact hdat.writable hfit rfl (by omega)
    all_goals try exact writes_store1 (show k < ds.length by omega) _
    all_goals try exact hdat.store1 (by omega) (show k < ds.length by omega) _
    xstep Hc
    iapply (e_r0 hP (nd := nd) (ex := ex) (ds := ds.set k (ds.getD k 0 + 1)) (by simp [hds])
      ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; exact h13) hnd) $$
      Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMD; iframe

theorem e_carry {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780) (k : Nat)
    (hk : k < 780) : eCS P Pn neg nd up ex k := by
  induction k with
  | zero => exact e_carry_step hP hnd 0 hk (fun h => absurd h (by omega))
  | succ k ih => exact e_carry_step hP hnd (k + 1) hk (fun _ => ih (by omega))

end SafeJIT.X86.Sep