/-
`fmt_e`: trimming the digits and copying them to `edig` (`0x408eb2`–`0x408f0b`, `0x409478`).
-/
import SafeJIT.X86.Sep.FmtERnd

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

/-- `fmt_e`'s frame with the digit stack `st` at `S + 64` and `edig` holding `ds`. -/
abbrev eMS (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (st ds : List Byte) : IP :=
  iprop(slots (P.S - 280) 35 ∗ word8 P.S ∗ (∃ j : BitVec 32, ptsN (P.S + 24) (.own 1) rwPerm 4 j) ∗
    ptsN (P.S + 8) (.own 1) rwPerm 4 up ∗
    (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) ∗ ptsN (P.S + 16) (.own 1) rwPerm 4 ex ∗
    (∃ j : BitVec 32, ptsN (P.S + 20) (.own 1) rwPerm 4 j) ∗
    ptsN (P.S + 28) (.own 1) rwPerm 4 (BitVec.ofNat 32 Pn) ∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) ∗
    word8 (P.S + 40) ∗ anyBytes (P.S + 48) 16 ∗ bytesAt (P.S + 64) rwPerm st ∗ bytesAt eDig rwPerm ds)

theorem eMS_eMD (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (st ds : List Byte) (hst : st.length = 808) :
    eMS P Pn neg up ex st ds ⊢ eMD P Pn neg up ex ds := by
  iintro ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩
  ihave H64 := anyBytes_of hst $$ H64
  ihave ⟨H64, H96⟩ := (e_any_split (P.S + 64) 32 776).1 $$ H64
  rw [show P.S + 64 + BitVec.ofNat 64 32 = P.S + 96 by bvo]
  unfold eMD eRest; iframe

theorem eMS_eMR (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (st ds : List Byte) (hst : st.length = 808)
    (hds : ds.length = 780) : eMS P Pn neg up ex st ds ⊢ eMR P Pn neg up := by
  iintro H
  ihave H := eMS_eMD P Pn neg up ex st ds hst $$ H
  iapply (eMD_eMR P Pn neg up ex ds hds); iexact H

omit G in
theorem fe_dec1 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = a + BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 n = x; bv_omega

omit G in
theorem fe_cp_e (a : BitVec 64) (m : Nat) : a + BitVec.ofNat 64 (m + 1) - 1#64 - a = BitVec.ofNat 64 m := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 m = x; bv_omega

omit G in
theorem fe_inc_dec (a : BitVec 64) : a + 1#64 + 18446744073709551615#64 = a := by bv_omega

/-- The copy loop at `0x408ef8`, at digit `j`. -/
def eCP (P : EP) (Pn neg nd : Nat) (up ex : BitVec 32) (j : Nat) : Prop :=
  ∀ {st ds : List Byte} (_ : st.length = 808) (_ : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (_ : eRK P Pn neg up f os acc r B zero)
    (_ : f .RIP = 0x408ef8#64) (_ : (f .GPR)[0]! = P.S + 64 + BitVec.ofNat 64 (nd - j))
    (_ : (f .GPR)[2]! = eDig + BitVec.ofNat 64 j) (_ : (f .GPR)[3]! = P.S + 64)
    (_ : (f .GPR)[1]! = BitVec.ofNat 64 nd) (_ : gpr32 f 7 = BitVec.ofNat 32 nd),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem e_copy_step {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780)
    (j : Nat) (hj : j < nd) (hnext : j + 1 < nd → eCP P Pn neg nd up ex (j + 1)) :
    eCP P Pn neg nd up ex j := by
  intro st ds hst hds f os acc r B zero hK hrip h0 h2 h3 h1 h7
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  have k7 : gpr32 f 7 = BitVec.ofNat 32 nd := h7
  generalize hG : f .GPR = G0 at *
  have hl : nd - j - 1 < st.length := by omega
  have ea : G0[0]! + 18446744073709551615#64 = P.S + 64 + BitVec.ofNat 64 (nd - j - 1) := by
    rw [h0]; have := fe_dec1 (P.S + 64) (nd - j - 1)
    rw [show nd - j - 1 + 1 = nd - j by omega] at this; exact this
  xstep Hc with H64 (v := st.getD (nd - j - 1) 0)
  all_goals try rw [ea]
  all_goals try exact (huser _ hl).canonical
  all_goals try exact hdat.load1 (i := nd - j - 1) hl
  all_goals try exact hdat.readable hfit rfl hl
  xstep Hc
  xstep Hc
  have hl2 : j < ds.length := by omega
  xstep Hc with HD writes (ds.set j (st.getD (nd - j - 1) 0))
  all_goals try rw [fe_inc_dec, h2]
  all_goals try exact (huser _ hl2).canonical
  all_goals try exact hdat.readable hfit rfl hl2
  all_goals try exact hdat.writable hfit rfl hl2
  all_goals try exact writes_store1 hl2 _
  all_goals try exact hdat.store1 (by omega) hl2 _
  xstep Hc
  xstep Hc
  have e : G0[0]! - 1#64 - G0[3]! = BitVec.ofNat 64 (nd - j - 1) := by
    rw [h0, h3, show nd - j = (nd - j - 1) + 1 by omega, fe_cp_e]; simp
  rw [e] at hrip
  have hst' : (ds.set j (st.getD (nd - j - 1) 0)).length = 780 := by simp [hds]
  have hK : eRK P Pn neg up f os acc r B zero :=
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩
  have q7 : gpr32 f 7 = BitVec.ofNat 32 nd := by rw [← k7]; simp only [gpr32]; pfxreg; rw [hG]
  by_cases hlt : j + 1 < nd
  · rw [if_pos (by
      have : BitVec.ofNat 64 (nd - j - 1) ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hb : (BitVec.ofNat 64 (nd - j - 1) == 0) = false := by simpa using this
      rw [hb]; rfl)] at hrip
    iapply (hnext hlt hst hst' hK hrip
      (by pfxreg; rw [h0]; have := fe_dec1 (P.S + 64) (nd - (j + 1))
          rw [show nd - (j + 1) + 1 = nd - j by omega] at this; rw [← this]; bv_omega)
      (by pfxreg; rw [h2, BitVec.ofNat_add]; bv_omega) (by pfxreg; exact h3) (by pfxreg; exact h1) q7) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMS; iframe
  · rw [if_neg (by rw [show nd - j - 1 = 0 by omega]; decide)] at hrip
    ihave HM := eMS_eMD P Pn neg up ex st _ hst $$ [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD]
    · unfold eMS; iframe
    iapply (e_round hP hst' hK hrip (by pfxreg; exact h1) q7 hnd) $$ Hc Ht Hro Hdot Hm HM Hos Hk HS K

theorem e_copy {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up ex : BitVec 32} (hnd : nd ≤ 780) (n : Nat) :
    ∀ j, j + n = nd → j < nd → eCP P Pn neg nd up ex j := by
  induction n with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    intro j h1 h2
    exact e_copy_step hP hnd j h2 (fun h => ih (j + 1) (by omega) h)

/-- The trimmed digit count `c` at `0x408ed3` (or `0x408ece`, still trimming). -/
def eTR (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (pc : Addr) (c : Nat) : Prop :=
  ∀ {st ds : List Byte} (_ : st.length = 808) (_ : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (_ : eRK P Pn neg up f os acc r B zero)
    (_ : f .RIP = pc) (_ : (f .GPR)[1]! = BitVec.ofNat 64 c) (_ : (f .GPR)[2]! = 0),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem e_trimmed {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (c : Nat) (hc : c ≤ 780) :
    eTR P Pn neg up ex 0x408ed3#64 c := by
  intro st ds hst hds f os acc r B zero hK hrip h1 h2
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  have g1 : gpr32 f 1 = BitVec.ofNat 32 c := by
    simp only [gpr32]; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have g1' : gpr32 f 1 = BitVec.ofNat 32 c := by
    simp only [gpr32]; pfxreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have g7 : gpr32 f 7 = BitVec.ofNat 32 c := by
    simp only [gpr32]; pfxreg; rw [g1]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [g1'] at hrip
  have hK : ∀ g : Regs, Cfg g → (g .GPR)[4]! = G0[4]! → (g .GPR)[15]! = G0[15]! →
      (g .GPR)[14]! = G0[14]! → (g .GPR)[12]! = G0[12]! → eRK P Pn neg up g os acc r B zero := by
    intro g hg e4 e15 e14 e12
    exact ⟨hg, e4.trans h4, e15.trans h15, e14.trans h14, e12.trans h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩
  by_cases hc0 : c = 0
  · subst hc0
    rw [if_pos (by decide)] at hrip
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
    ihave HM := eMS_eMR P Pn neg up ex st ds hst hds $$ [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD]
    · unfold eMS; iframe
    iapply (e_exp hP (nd := 0) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14)
      (by pfxreg; exact h12) (by pfxreg; rfl) hW hneg (by omega) hPn hB hBw hBr hr) $$
      Hc Ht Hro Hdot Hm HM Hos Hk HS K
  · rw [if_neg (by
      have : BitVec.ofNat 32 c ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hb : (BitVec.ofNat 32 c == 0) = false := by simpa using this
      rw [hb]; decide)] at hrip
    xstep Hc
    xstep Hc
    have g1'' : gpr32 f 1 = BitVec.ofNat 32 c := by
      simp only [gpr32]; pfxreg; rw [h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    iapply (e_copy hP (nd := c) hc c 0 (by omega) (by omega) hst hds
      (hK f hcfg (by pfxreg) (by pfxreg) (by pfxreg) (by pfxreg)) hrip
      (by pfxreg; rw [g1'', fe_sext (by omega), h4]; simp)
      (by pfxreg; rfl) (by pfxreg; rw [h4]; rfl) (by pfxreg; rw [g1'', fe_sext (by omega)])
      (by simp only [gpr32]; pfxreg; rw [g1]; apply BitVec.eq_of_toNat_eq; simp)) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMS; iframe

set_option maxHeartbeats 8000000 in
theorem e_trim_step {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (c : Nat) (hc : c ≤ 780)
    (hprev : ∀ c', c' < c → eTR P Pn neg up ex 0x408ece#64 c') :
    eTR P Pn neg up ex 0x408ece#64 c := by
  intro st ds hst hds f os acc r B zero hK hrip h1 h2
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [h1, h2] at hrip
  have hK : ∀ g : Regs, Cfg g → (g .GPR)[4]! = G0[4]! → (g .GPR)[15]! = G0[15]! →
      (g .GPR)[14]! = G0[14]! → (g .GPR)[12]! = G0[12]! → eRK P Pn neg up g os acc r B zero := by
    intro g hg e4 e15 e14 e12
    exact ⟨hg, e4.trans h4, e15.trans h15, e14.trans h14, e12.trans h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩
  by_cases hc0 : c = 0
  · subst hc0
    rw [if_neg (by decide)] at hrip
    iapply (e_trimmed hP 0 (by omega) hst hds (hK f hcfg (by rw [hgpr]) (by rw [hgpr]) (by rw [hgpr])
      (by rw [hgpr])) hrip (by rw [hgpr]; exact h1) (by rw [hgpr]; exact h2)) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    unfold eMS; iframe
  · rw [if_pos (by
      have : (0 - BitVec.ofNat 64 c) ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hb : ((0 - BitVec.ofNat 64 c) == 0) = false := by simpa using this
      rw [hb]; rfl)] at hrip
    have hl : c - 1 < st.length := by omega
    have ea : G0[4]! + G0[1]! + 63#64 = P.S + 64 + BitVec.ofNat 64 (c - 1) := by
      rw [h4, h1, show c = (c - 1) + 1 by omega, BitVec.ofNat_add]
      simp only [Nat.add_sub_cancel]; generalize BitVec.ofNat 64 (c - 1) = x; bv_omega
    xstep Hc with H64 (v := st.getD (c - 1) 0)
    all_goals try rw [ea]
    all_goals try exact (huser _ hl).canonical
    all_goals try exact hdat.load1 (i := c - 1) hl
    all_goals try exact hdat.readable hfit rfl hl
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (e_trimmed hP c hc hst hds (hK f hcfg (by pfxreg) (by pfxreg) (by pfxreg) (by pfxreg)) hrip
        (by pfxreg; exact h1) (by pfxreg; exact h2)) $$
        Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMS; iframe
    · xstep Hc
      iapply (hprev (c - 1) (by omega) hst hds (hK f hcfg (by pfxreg) (by pfxreg) (by pfxreg) (by pfxreg)) hrip
        (by pfxreg; rw [h1]; have := fe_dec1 0 (c - 1)
            rw [show c - 1 + 1 = c by omega] at this; simpa using this)
        (by pfxreg; exact h2)) $$
        Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      unfold eMS; iframe

theorem e_trim {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (c : Nat) (hc : c ≤ 780) :
    eTR P Pn neg up ex 0x408ece#64 c := by
  have key : ∀ n c, c < n → c ≤ 780 → eTR P Pn neg up ex 0x408ece#64 c := by
    intro n
    induction n with
    | zero => intro c h; omega
    | succ n ih => intro c h hc; exact e_trim_step hP c hc (fun c' h' => ih c' (by omega) (by omega))
  intro st ds; exact key (c + 1) c (by omega) hc

set_option maxHeartbeats 8000000 in
/-- Entry of the trimming loop at `0x408eb2` with `nb` digits on the stack. -/
theorem e_trim0 {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (nb : Nat) (hnb : nb ≤ 780)
    {st ds : List Byte} (hst : st.length = 808) (hds : ds.length = 780)
    {f : Regs} {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hK : eRK P Pn neg up f os acc r B zero)
    (hrip : f .RIP = 0x408eb2#64) (h5 : gpr32 f 5 = BitVec.ofNat 32 nb) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hos Hk HS K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (e_trim hP nb hnb hst hds
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip
    (by pfxreg; rw [h5, fe_sext (by omega)]) (by pfxreg; rfl)) $$ Hc Ht Hro Hdot Hm HM Hos Hk HS K
