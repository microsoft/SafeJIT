/-
`fmt_e`: the decimal digits of the bignum, nine at a time (`0x408e42`–`0x408eb2`).
-/
import SafeJIT.X86.Sep.FmtECopy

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

/-- A state of the digit-extraction loop at `pc`: `m` digits stored before this chunk, the chunk's
pointer `rsi` at `S + 64 + m + j`. -/
def eDV (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (pc : Addr) (m j : Nat) : Prop :=
  ∀ {st ds : List Byte} (_ : st.length = 808) (_ : ds.length = 780) {f : Regs} {zero : BitVec 32}
    (_ : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (_ : f .RIP = pc)
    (_ : (f .GPR)[6]! = P.S + 64 + BitVec.ofNat 64 (m + j)) (_ : (f .GPR)[3]! = P.S + 73 + BitVec.ofNat 64 m)
    (_ : (f .GPR)[5]! = BitVec.ofNat 64 m) (_ : (f .GPR)[13]! = 0xcccccccd#64),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem e_div_byte {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (m : Nat) (hm : m ≤ 771)
    (j : Nat) (hj : j < 9) (hnext : j + 1 < 9 → eDV P Pn neg up ex 0x408e78#64 m (j + 1))
    (hexit : eDV P Pn neg up ex 0x408e97#64 m 9) :
    eDV P Pn neg up ex 0x408e78#64 m j := by
  intro st ds hst hds f zero hK hrip h6 h3 h5 h13
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨v, hv⟩ : ∃ v : Byte, BitVec.setWidth 8 (BitVec.setWidth 64 (gpr32 f 2 - gpr32 f 7)) = v :=
    ⟨_, rfl⟩
  xstep Hc
  have hl : m + j < st.length := by omega
  have ea : G0[6]! + 1#64 + 18446744073709551615#64 = P.S + 64 + BitVec.ofNat 64 (m + j) := by
    rw [h6]; bv_omega
  xstep Hc with H64 writes (st.set (m + j) v)
  all_goals try rw [ea]
  all_goals try rw [hv]
  all_goals try exact (huser _ hl).canonical
  all_goals try exact hdat.readable hfit rfl hl
  all_goals try exact hdat.writable hfit rfl hl
  all_goals try exact writes_store1 hl _
  all_goals try exact hdat.store1 (by omega) hl _
  xstep Hc
  xstep Hc
  have e : G0[3]! - (G0[6]! + 1#64) = BitVec.ofNat 64 (8 - j) := by
    rw [h3, h6]; apply BitVec.eq_of_toNat_eq
    have := P.S.isLt
    simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  xstep Hc
  rw [e] at hrip
  have hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero :=
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩
  have hst' : (st.set (m + j) v).length = 808 := by simp [hst]
  have k6 : (f .GPR)[6]! = P.S + 64 + BitVec.ofNat 64 (m + (j + 1)) := by
    pfxreg; rw [h6, show m + (j + 1) = (m + j) + 1 by omega, BitVec.ofNat_add (m + j)]; bv_omega
  by_cases hlt : j + 1 < 9
  · rw [if_pos (by
      have : BitVec.ofNat 64 (8 - j) ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hb : (BitVec.ofNat 64 (8 - j) == 0) = false := by simpa using this
      rw [hb]; rfl)] at hrip
    iapply (hnext hlt hst' hds hK hrip k6 (by pfxreg; exact h3) (by pfxreg; exact h5) (by pfxreg; exact h13)) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
    unfold eMS; iframe
  · obtain rfl : j = 8 := by omega
    rw [if_neg (by decide)] at hrip
    iapply (hexit hst' hds hK hrip k6 (by pfxreg; exact h3) (by pfxreg; exact h5) (by pfxreg; exact h13)) $$
      Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
    unfold eMS; iframe

theorem e_div_bytes {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (m : Nat) (hm : m ≤ 771)
    (hexit : eDV P Pn neg up ex 0x408e97#64 m 9) (j : Nat) (hj : j < 9) :
    eDV P Pn neg up ex 0x408e78#64 m j := by
  have key : ∀ n j, j + n = 9 → j < 9 → eDV P Pn neg up ex 0x408e78#64 m j := by
    intro n
    induction n with
    | zero => intro j h1 h2; omega
    | succ n ih =>
      intro j h1 h2
      exact e_div_byte hP m hm j h2 (fun h => ih (j + 1) (by omega) h) hexit
  intro st ds; exact key (9 - j) j (by omega) hj

/-- The digit-extraction loop's head `0x408e60`, `m` digits stored. -/
def eDH (P : EP) (Pn neg : Nat) (up ex : BitVec 32) (m : Nat) : Prop :=
  ∀ {st ds : List Byte} (_ : st.length = 808) (_ : ds.length = 780) {f : Regs} {zero : BitVec 32}
    (_ : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (_ : f .RIP = 0x408e60#64)
    (_ : (f .GPR)[3]! = P.S + 73 + BitVec.ofNat 64 m)
    (_ : (f .GPR)[5]! = BitVec.ofNat 64 m) (_ : (f .GPR)[13]! = 0xcccccccd#64),
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x408eb2` with the digits of all chunks stored: trimming, rounding and printing. -/
theorem e_div_done {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (nb : Nat) (hnb : nb ≤ 780)
    {st ds : List Byte} (hst : st.length = 808) (hds : ds.length = 780) {f : Regs} {zero : BitVec 32}
    (hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (hrip : f .RIP = 0x408eb2#64)
    (h5 : gpr32 f 5 = BitVec.ofNat 32 nb) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hbn Hos Hk HS HKp
  ihave K := e_exit hP $$ Ht HKp Hbn
  iapply (e_trim0 hP nb hnb hst hds hK hrip h5) $$ Hc Ht Hro Hdot Hm HM Hos Hk HS K

set_option maxHeartbeats 8000000 in
theorem e_div_chunk {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (m : Nat) (hm : m ≤ 771)
    (hloop : m + 9 ≤ 771 → eDH P Pn neg up ex (m + 9)) : eDV P Pn neg up ex 0x408e97#64 m 9 := by
  intro st ds hst hds f zero hK hrip h6 h3 h5 h13
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hbn Hos Hk HS HKp
  icases Hbn with ⟨%hal, HNd, %k, %hk, HNk⟩
  ihave HNk := ptsN_mv (a := eBn + 512) (b := 0x4474c0#64) (by decide) $$ HNk
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 0x4474c0#64 _]
  xstep Hc with HNk (v := k)
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  ihave HNk := ptsN_of_bytes $$ HNk
  ihave HNk := ptsN_mv (b := eBn + 512) (by decide) $$ HNk
  ihave Hbn : bnAt eBn $$ [HNd HNk]
  · isplitr
    · ipureintro; exact hal
    isplitl [HNd]
    · iexact HNd
    iapply cnt_pack hk; iexact HNk
  have g5 : gpr32 f 5 = BitVec.ofNat 32 m := by
    simp only [gpr32]; pfxreg; rw [h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  have g10 : gpr32 f 10 = k := by simp only [gpr32]; pfxreg; simp
  xstep Hc
  xstep Hc
  rw [g10] at hrip
  have hmsb : k.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
  rw [hmsb] at hrip
  have g5' : gpr32 f 5 = BitVec.ofNat 32 (m + 9) := by
    simp only [gpr32]; pfxreg; rw [g5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero :=
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos (by decide)] at hrip
    iapply (e_div_done hP (m + 9) (by omega) hst hds hK hrip g5') $$ Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
  · rw [if_neg (by
      have hb : (k == 0) = false := by simpa using hk0
      rw [hb]; decide)] at hrip
    xstep Hc
    xstep Hc
    rw [g5', show (771#32 : BitVec 32) = BitVec.ofNat 32 771 from rfl] at hrip
    have hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero :=
      ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩
    by_cases hlt : m + 9 ≤ 771
    · rw [if_pos ((fe_jle32 (by omega) (by omega)).2 hlt)] at hrip
      iapply (hloop hlt hst hds hK hrip (by pfxreg; rw [h3, BitVec.ofNat_add]; bv_omega)
        (by pfxreg; rw [g5]; apply BitVec.eq_of_toNat_eq; simp; omega) (by pfxreg; exact h13)) $$
        Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
    · rw [if_neg (fun h => hlt ((fe_jle32 (by omega) (by omega)).1 h))] at hrip
      iapply (e_div_done hP (m + 9) (by omega) hst hds hK hrip (by
        simp only [gpr32]; pfxreg; rw [g5]; apply BitVec.eq_of_toNat_eq; simp <;> omega)) $$
        Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp


set_option maxHeartbeats 8000000 in
theorem e_div_head {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (m : Nat) (hm : m ≤ 771)
    (hloop : m + 9 ≤ 771 → eDH P Pn neg up ex (m + 9)) : eDH P Pn neg up ex m := by
  intro st ds hst hds f zero hK hrip h3 h5 h13
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, H0, H24, H8, H12, H16, H20, H28, H32, H40, H48, H64, HD⟩ Hbn Hos Hk HS HKp
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
  ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408e6f#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4]
  all_goals try (subst hra1; mside)
  ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have k3 : (f .GPR)[3]! = P.S + 73 + BitVec.ofNat 64 m := by pfxreg; exact h3
  have k5 : (f .GPR)[5]! = BitVec.ofNat 64 m := by pfxreg; exact h5
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k13 : (f .GPR)[13]! = 0xcccccccd#64 := by pfxreg; exact h13
  have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
  have M := bn_divsmall_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    (by pfxreg; decide)
  rw [show (f .GPR)[7]! = eBn by pfxreg; try rfl, show (f .GPR)[4]! = P.S - 8 by pfxreg; rw [h4]] at M
  iapply M $$ Ht Hbn Hra
  iintro %f' %hx Hbn Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  rw [hra1] at hrip'
  have m3 := (hcs' 3 (by decide)).trans k3
  have m5 := (hcs' 5 (by decide)).trans k5
  have m12 := (hcs' 12 (by decide)).trans k12
  have m13 := (hcs' 13 (by decide)).trans k13
  have m14 := (hcs' 14 (by decide)).trans k14
  have m15 := (hcs' 15 (by decide)).trans k15
  ihave Hra : slots (P.S - 8) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
  clear hgpr hzmm
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip := hrip'
  generalize hG1 : f' .GPR = G1 at *
  have e4 : G1[4]! = P.S := by rw [h4']; bvo
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (e_div_bytes hP m hm (e_div_chunk hP m hm hloop) 0 (by omega) hst hds
    ⟨hcfg, by pfxreg; exact e4, by pfxreg; exact m15, by pfxreg; exact m14, by pfxreg; exact m12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩ hrip
    (by pfxreg; rw [m3]; simp only [Nat.add_zero]; bv_omega) (by pfxreg; exact m3) (by pfxreg; exact m5)
    (by pfxreg; exact m13)) $$ Hc Ht Hro Hdot Hm [Hs H0 H24 H8 H12 H16 H20 H28 H32 H40 H48 H64 HD] Hbn Hos Hk HS HKp
  unfold eMS; iframe


theorem e_div_loop {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32} (m : Nat) (hm : m ≤ 771) :
    eDH P Pn neg up ex m := by
  have key : ∀ n m, 771 - m < n → m ≤ 771 → eDH P Pn neg up ex m := by
    intro n
    induction n with
    | zero => intro m h; omega
    | succ n ih => intro m h hm; exact e_div_head hP m hm (fun h' => ih (m + 9) (by omega) h')
  intro st ds; exact key (772 - m) m (by omega) hm

set_option maxHeartbeats 8000000 in
/-- `0x408e42`: the bignum holds the value; extract its decimal digits. -/
theorem e_div {P : EP} (hP : EOk P) {Pn neg : Nat} {up ex : BitVec 32}
    {st ds : List Byte} (hst : st.length = 808) (hds : ds.length = 780) {f : Regs} {zero : BitVec 32}
    (hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero) (hrip : f .RIP = 0x408e42#64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMS P Pn neg up ex st ds -∗ bnAt eBn -∗ osIs P.os -∗
      sinkAt P.os P.o P.acc P.r -∗ specAt P.spc P.left zero P.width -∗ eKeep P -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hcfg, h4, h15, h14, h12, hW, hneg, hPn, hB, hBw, hBr, hr⟩ := hK
  iintro #Hc #Ht #Hro #Hdot #Hm HM Hbn Hos Hk HS HKp
  icases Hbn with ⟨%hal, HNd, %k, %hk, HNk⟩
  ihave HNk := ptsN_mv (a := eBn + 512) (b := 0x4474c0#64) (by decide) $$ HNk
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 0x4474c0#64 _]
  xstep Hc with HNk (v := k)
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  ihave HNk := ptsN_of_bytes $$ HNk
  ihave HNk := ptsN_mv (b := eBn + 512) (by decide) $$ HNk
  ihave Hbn : bnAt eBn $$ [HNd HNk]
  · isplitr
    · ipureintro; exact hal
    isplitl [HNd]
    · iexact HNd
    iapply cnt_pack hk; iexact HNk
  xstep Hc
  xstep Hc
  xstep Hc
  have g9 : gpr32 f 9 = k := by simp only [gpr32]; pfxreg; simp
  xstep Hc
  xstep Hc
  rw [g9] at hrip
  have hmsb : k.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
  rw [hmsb] at hrip
  have hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero :=
    ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
      hW, hneg, hPn, hB, hBw, hBr, hr⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos (by decide)] at hrip
    iapply (e_div_done hP 0 (by omega) hst hds hK hrip (by simp only [gpr32]; pfxreg; rfl)) $$
      Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp
  · rw [if_neg (by
      have hb : (k == 0) = false := by simpa using hk0
      rw [hb]; decide)] at hrip
    xstep Hc
    have hK : eRK P Pn neg up f P.os P.acc P.r (eMax P.width P.prec) zero :=
      ⟨hcfg, by pfxreg; exact h4, by pfxreg; exact h15, by pfxreg; exact h14, by pfxreg; exact h12,
        hW, hneg, hPn, hB, hBw, hBr, hr⟩
    iapply (e_div_loop hP 0 (by omega) hst hds hK hrip (by pfxreg; rw [h4]; bv_omega) (by pfxreg)
      (by pfxreg)) $$ Hc Ht Hro Hdot Hm HM Hbn Hos Hk HS HKp

end SafeJIT.X86.Sep
