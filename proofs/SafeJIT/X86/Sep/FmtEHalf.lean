/-
`fmt_e`: rounding half-way cases (`0x4091ac`–`0x4091f0`, `0x4094b9`).
-/
import SafeJIT.X86.Sep.FmtERound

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
theorem fe_jg32 {x y : Nat} (hx : x < 1000) (hy : y < 1000) :
    (BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 y == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 y).msb =
        BitVec.ofBool ((BitVec.ofNat 32 x).ssubOverflow (BitVec.ofNat 32 y))) ↔ y < x := by
  have key : ∀ a b : BitVec 32, a < 1000#32 → b < 1000#32 →
      ((BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
        b < a) := by
    intro a b; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp; omega

omit G in
theorem fe_jle32 {x y : Nat} (hx : x < 1000) (hy : y < 1000) :
    (BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 y == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 y).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 x).ssubOverflow (BitVec.ofNat 32 y))) ↔ x ≤ y := by
  have key : ∀ a b : BitVec 32, a < 1000#32 → b < 1000#32 →
      ((BitVec.ofBool (a - b == 0) = 1#1 ∨ BitVec.ofBool (a - b).msb ≠ BitVec.ofBool (a.ssubOverflow b)) ↔
        a ≤ b) := by
    intro a b; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp; omega

/-- The sticky-bit loop at `0x4091d3`, at digit `c`. -/
def eHS (P : EP) (Pn neg nd : Nat) (up ex : BitVec 32) (c : Nat) : Prop :=
  ∀ {ds : List Byte} (_ : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (_ : eRK P Pn neg up f os acc r B zero)
    (_ : f .RIP = 0x4091d3#64) (_ : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (Pn + 1))
    (_ : (f .GPR)[2]! = BitVec.ofNat 64 Pn) (_ : (f .GPR)[1]! = BitVec.ofNat 64 c)
    (_ : gpr32 f 7 = BitVec.ofNat 32 nd),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMD P Pn neg up ex ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem e_hstep {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780)
    (c : Nat) (hc : Pn + 2 ≤ c) (hcn : c < nd)
    (hnext : c + 1 < nd → eHS P Pn neg nd up ex (c + 1)) : eHS P Pn neg nd up ex c := by
  intro ds hds f os acc r B zero hK hrip h13 h2 h1 h7
  have hK' := hK
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  have k7 : gpr32 f 7 = BitVec.ofNat 32 nd := h7
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have ea : G0[1]! + 4486368#64 = eDig + BitVec.ofNat 64 c := by
    rw [h1, show eDig = 0x4474e0#64 from rfl, BitVec.add_comm]
  xstep Hc with HD (v := ds.getD c 0)
  all_goals try rw [ea]
  all_goals try exact (huser c (by omega)).canonical
  all_goals try exact hdat.load1 (i := c) (by omega)
  all_goals try exact hdat.readable hfit rfl (by omega)
  xstep Hc
  xstep Hc
  xstep Hc
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (c + 1) := by
    simp only [gpr32]; pfxreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have g7 : gpr32 f 7 = BitVec.ofNat 32 nd := by
    rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
  xstep Hc
  xstep Hc
  rw [g1, g7] at hrip
  by_cases hlt : c + 1 < nd
  · rw [if_pos ((fe_jg32 (by omega) (by omega)).2 hlt)] at hrip
    iapply (hnext hlt hds ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; exact h13) (by pfxreg; exact h2)
        (by pfxreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by rw [← k7]; simp only [gpr32]; pfxreg; rw [hG])) $$
      Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMD; iframe
  · rw [if_neg (by rw [fe_jg32 (by omega) (by omega)]; exact hlt)] at hrip
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (e_carry hP (nd := Pn + 1) (by omega) Pn (by omega) hds
        ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; exact h13) (by pfxreg; exact h2)) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe
    · xstep Hc
      iapply (e_r0 hP (nd := Pn + 1) hds
        ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
          hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip (by pfxreg; exact h13) (by omega)) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe

theorem e_hloop {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780) (n : Nat) :
    ∀ c, c + n = nd → Pn + 2 ≤ c → c < nd → eHS P Pn neg nd up ex c := by
  induction n with
  | zero => intro c h1 _ h3; omega
  | succ n ih =>
    intro c h1 h2 h3
    exact e_hstep hP hnd c h2 h3 (fun h => ih (c + 1) (by omega) (by omega) h)

set_option maxHeartbeats 8000000 in
/-- `0x4091ac`: the rounding digit is 5: look at the parity and the later digits. -/
theorem e_half {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} {ds : List Byte} (hds : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hK : eRK P Pn neg up f os acc r B zero)
    (hrip : f .RIP = 0x4091ac#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (Pn + 1))
    (h7 : gpr32 f 7 = BitVec.ofNat 32 nd) (hnd : nd ≤ 780) (hPn1 : Pn + 1 < nd) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMD P Pn neg up ex ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  have k7 : gpr32 f 7 = BitVec.ofNat 32 nd := h7
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 28) _]
  xstep Hc with H28 (v := BitVec.ofNat 32 Pn)
  all_goals try rw [h4, show P.S + 28#64 = P.S + 28 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  ihave H28 := ptsN_of_bytes $$ H28
  have ea : BitVec.signExtend 64 (BitVec.ofNat 32 Pn) + 4486368#64 = eDig + BitVec.ofNat 64 Pn := by
    rw [fe_sext hPn, show eDig = 0x4474e0#64 from rfl, BitVec.add_comm]
  xstep Hc with HD (v := ds.getD Pn 0)
  all_goals try rw [ea]
  all_goals try exact (huser Pn (by omega)).canonical
  all_goals try exact hdat.load1 (i := Pn) (by omega)
  all_goals try exact hdat.readable hfit rfl (by omega)
  xstep Hc
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 Pn := by pfxreg; rw [fe_sext hPn]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g1 : gpr32 f 1 = BitVec.ofNat 32 (Pn + 2) := by
    simp only [gpr32]; pfxreg; simp only [gpr32]; rw [r1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have g7 : gpr32 f 7 = BitVec.ofNat 32 nd := by
    rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
  xstep Hc
  xstep Hc
  rw [g1, g7] at hrip
  have hK : ∀ g : Regs, Cfg g → (g .GPR)[4]! = (f .GPR)[4]! → (g .GPR)[15]! = (f .GPR)[15]! →
      (g .GPR)[14]! = (f .GPR)[14]! → (g .GPR)[12]! = (f .GPR)[12]! → eRK P Pn neg up g os acc r B zero := by
    intro g hg e4 e15 e14 e12
    refine ⟨hg, ?_, ?_, ?_, ?_, hW, hneg, hPn, hB, hBw, hBr, hr⟩
    · rw [e4]; pfxreg; exact h4
    · rw [e15]; pfxreg; exact h15
    · rw [e14]; pfxreg; exact h14
    · rw [e12]; pfxreg; exact h12
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 Pn := by pfxreg; rw [fe_sext hPn]
  have q13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (Pn + 1) := by pfxreg; exact h13
  have q1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (Pn + 2) := by
    pfxreg; simp only [gpr32]; rw [r1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have q7 : (f .GPR)[7]!.setWidth 32 = BitVec.ofNat 32 nd := by
    rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
  generalize hG1 : f .GPR = G1 at *
  by_cases hle : nd ≤ Pn + 2
  · rw [if_pos ((fe_jle32 (by omega) (by omega)).2 hle)] at hrip
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (e_carry hP (nd := Pn + 1) (by omega) Pn (by omega) hds (hK f hcfg (by rw [hgpr]) (by rw [hgpr]) (by rw [hgpr]) (by rw [hgpr]))
        hrip (by rw [hgpr]; exact q13) (by rw [hgpr]; exact q2)) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe
    · xstep Hc
      iapply (e_r0 hP (nd := Pn + 1) hds (hK f hcfg (by rw [hgpr]) (by rw [hgpr]) (by rw [hgpr]) (by rw [hgpr])) hrip (by rw [hgpr]; exact q13)
        (by omega)) $$
        Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMD; iframe
  · rw [if_neg (by rw [fe_jle32 (by omega) (by omega)]; exact hle)] at hrip
    have q1' : gpr32 f 1 = BitVec.ofNat 32 (Pn + 2) := by simp only [gpr32]; rw [hG1]; exact q1
    xstep Hc
    have e2 : ∀ i, i ≠ 1 → (f .GPR)[i]! = G1[i]! := by
      intro i hi; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]
    iapply (e_hloop hP hnd (nd - (Pn + 2)) (Pn + 2) (by omega) (Nat.le_refl _) (by omega) hds
      (hK f hcfg (e2 4 (by decide)) (e2 15 (by decide)) (e2 14 (by decide)) (e2 12 (by decide)))
      hrip (by rw [e2 13 (by decide)]; exact q13) (by rw [e2 2 (by decide)]; exact q2)
      (by rw [hgpr]; simp; rw [q1', fe_sext (by omega)])
      (by simp only [gpr32]; rw [e2 7 (by decide)]; exact q7)) $$
      Hc Ht Hro Hdot Hm [Hs HR H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMD; iframe
