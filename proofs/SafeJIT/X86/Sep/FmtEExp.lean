/-
`fmt_e`: the exponent tail (`0x408f4d`) and the zero value (`0x408fee`).
-/
import SafeJIT.X86.Sep.FmtELen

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

/-- `fmt_e`'s frame before the exponent tail: the case flag `up` at `S + 8`. -/
abbrev eMR (P : EP) (Pn neg : Nat) (up : BitVec 32) : IP :=
  iprop(slots (P.S - 280) 35 ∗ eRest P ∗ ptsN (P.S + 8) (.own 1) rwPerm 4 up ∗
    (∃ j : BitVec 32, ptsN (P.S + 12) (.own 1) rwPerm 4 j) ∗ word8 (P.S + 16) ∗
    ptsN (P.S + 28) (.own 1) rwPerm 4 (BitVec.ofNat 32 Pn) ∗ ptsN (P.S + 32) (.own 1) rwPerm 8 (BitVec.ofNat 64 neg) ∗
    word8 (P.S + 40) ∗ anyBytes (P.S + 48) 16 ∗ anyBytes (P.S + 64) 32 ∗ anyBytes eDig 780)

omit G in
theorem EW.of_set {P : EP} {nt a s : Nat} {w0 : List Byte} {c d : Byte} (hw0 : w0.length = 16)
    (h8 : P.W → w0.getD 8 0 = 101#8) (ha : 1 ≤ a) (hs : 1 ≤ s) (hnt : 1 ≤ nt) (hnt8 : nt ≤ 8) :
    EW P nt ((w0.set (8 + a) c).set (8 + s) d) where
  len := by simp [hw0]
  nt1 := hnt
  nt8 := hnt8
  e h := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
    exact h8 h

set_option maxHeartbeats 8000000 in
/-- `0x408f4d`: the first digit (in `dl`) and the exponent (in `eax`), then the length check. -/
theorem e_exp {P : EP} (hP : EOk P) {Pn neg nd : Nat} {up : BitVec 32} {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x408f4d#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (hW : P.W → up = 0) (hneg : neg ≤ 1) (hnd : nd ≤ 780) (hPn : Pn < 2 ^ 31)
    (hB : neg + Pn + 7 ≤ B) (hBw : P.width.toNat ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMR P Pn neg up -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, ⟨%j, H12⟩, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave ⟨%w, %hwl, H48⟩ := fd_anyBytes_open _ _ $$ H48
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  have hk7 : 7 < w.length := by omega
  have a7 : G0[4]! + 55#64 = P.S + 48 + BitVec.ofNat 64 7 := by rw [h4]; bvo
  xstep Hc with H48 writes (w.set 7 ((G0[2]!).setWidth 8))
  all_goals try rw [a7]
  all_goals try exact (huser _ hk7).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk7 _
  all_goals try exact hdat.store1 (by omega) hk7 _
  iterate 19 xstep Hc
  rw [ptsN_eq_bytes 4 (P.S + 8) _]
  xstep Hc with H8 (v := up)
  all_goals try rw [h4, show P.S + 8#64 = P.S + 8 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  have c1 : up = 0 → f .CF = 1#1 := by intro hu; subst hu; rw [hcf]; decide
  xstep Hc
  have c2 : up = 0 → gpr32 f 8 = 0xffffffff#32 := by
    intro hu; subst hu; simp [gpr32, hgpr]; decide
  xstep Hc
  have c2' : up = 0 → gpr32 f 8 = 0xffffffff#32 := by intro hu; subst hu; simp only [gpr32]; pfxreg; simp; decide
  xstep Hc
  have c3 : up = 0 → gpr32 f 8 = 0x20#32 := by
    intro hu; subst hu; simp only [gpr32]; pfxreg; rw [c2' rfl]; rfl
  xstep Hc
  have c4 : up = 0 → gpr32 f 8 = 0x20#32 := by intro hu; subst hu; simp only [gpr32]; pfxreg; rw [c2' rfl]; rfl
  iterate 2 xstep Hc
  have a8 : (f .GPR)[4]! + 56#64 = P.S + 48 + BitVec.ofNat 64 8 := by pfxreg; rw [h4]; bvo
  have he8 : up = 0 → ((f .GPR)[8]!).setWidth 8 = 101#8 := by
    intro hu; pfxreg; rw [c4 hu]; rfl
  have k4 : (f .GPR)[4]! = P.S := by pfxreg; exact h4
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by pfxreg; exact h13
  have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
  generalize hG1 : f .GPR = G1 at *
  have hk8 : 8 < (w.set 7 ((G0[2]!).setWidth 8)).length := by simp; omega
  xstep Hc with H48 writes ((w.set 7 ((G0[2]!).setWidth 8)).set 8 ((G1[8]!).setWidth 8))
  all_goals try rw [a8]
  all_goals try exact (huser _ hk8).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk8 _
  all_goals try exact hdat.store1 (by omega) hk8 _
  generalize hW1 : (w.set 7 ((G0[2]!).setWidth 8)).set 8 ((G1[8]!).setWidth 8) = w1 at *
  have hw1 : w1.length = 16 := by rw [← hW1]; simp [hwl]
  have hw18 : P.W → w1.getD 8 0 = 101#8 := fun h => by
    rw [← hW1, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega)]; exact he8 (hW h)
  have hk9 : 9 < w1.length := by omega
  have a9 : G1[4]! + 57#64 = P.S + 48 + BitVec.ofNat 64 9 := by rw [k4]; bvo
  xstep Hc with H48 writes (w1.set 9 ((G1[0]!).setWidth 8))
  all_goals try rw [a9]
  all_goals try exact (huser _ hk9).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk9 _
  all_goals try exact hdat.store1 (by omega) hk9 _
  generalize hW2 : w1.set 9 ((G1[0]!).setWidth 8) = w2 at *
  have hw2 : w2.length = 16 := by rw [← hW2]; simp [hw1]
  have hw28 : P.W → w2.getD 8 0 = 101#8 := fun h => by
    rw [← hW2, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hw18 h
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H8 := ptsN8_join (P.S + 8) up j $$ [H8 H12]
  · isplitl [H8]; · iexact H8
    rw [show P.S + 8 + 4 = P.S + 12 by bvo]; iexact H12
  ihave H8 : word8 (P.S + 8) $$ [H8]
  · iexists _; iexact H8
  have hBe : ∀ nt, nt ≤ 5 → neg + eLen Pn nt ≤ B := fun nt h => by simp only [eLen]; split <;> omega
  ihave ⟨%v40, H40⟩ := H40
  rw [ptsN_eq_bytes 8 (P.S + 40) v40]
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc with H40 writes (bytesOf 8 (BitVec.ofNat 64 4))
    all_goals try rw [k4]
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    ihave H40 := ptsN_of_bytes $$ H40
    iapply (e_len hP (Pn := Pn) (nd := nd) (a := 2) (s := 3) (EW.of_set hw2 hw28 (by omega) (by omega) (by omega)
      (by omega)) hw2 (by omega) (by omega) hcfg hrip (by pfxreg; exact k4) (by pfxreg; exact k15) (by pfxreg; exact k14)
      (by pfxreg; exact k12) (by pfxreg; exact k13) (by pfxreg) (by pfxreg) rfl rfl hneg hnd hPn (hBe 4 (by omega))
      hBw hBr hr) $$ Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe
  · xstep Hc with H40 writes (bytesOf 8 (BitVec.ofNat 64 5))
    all_goals try rw [k4]
    all_goals try mside
    iterate 4 xstep Hc
    have b4 : (f .GPR)[4]! = P.S := by pfxreg; exact k4
    have b12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact k12
    have b13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by pfxreg; exact k13
    have b14 : (f .GPR)[14]! = P.spc := by pfxreg; exact k14
    have b15 : (f .GPR)[15]! = P.o := by pfxreg; exact k15
    have b6 : (f .GPR)[6]! = BitVec.ofNat 64 4 := by pfxreg
    generalize hG2 : f .GPR = G2 at *
    have hk10 : 10 < w2.length := by omega
    have a10 : G2[4]! + 58#64 = P.S + 48 + BitVec.ofNat 64 10 := by rw [b4]; bvo
    xstep Hc with H48 writes (w2.set 10 ((G2[0]!).setWidth 8))
    all_goals try rw [a10]
    all_goals try exact (huser _ hk10).canonical
    all_goals try exact hdat.readable hfit rfl (by omega)
    all_goals try exact hdat.writable hfit rfl (by omega)
    all_goals try exact writes_store1 hk10 _
    all_goals try exact hdat.store1 (by omega) hk10 _
    xstep Hc
    xstep Hc
    ihave H40 := ptsN_of_bytes $$ H40
    have hw3 : (w2.set 10 ((G2[0]!).setWidth 8)).length = 16 := by simp [hw2]
    have hw38 : P.W → (w2.set 10 ((G2[0]!).setWidth 8)).getD 8 0 = 101#8 := fun h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hw28 h
    iapply (e_len hP (Pn := Pn) (nd := nd) (a := 3) (s := 4) (EW.of_set hw3 hw38 (by omega) (by omega) (by omega)
      (by omega)) hw3 (by omega) (by omega) hcfg hrip (by pfxreg; exact b4) (by pfxreg; exact b15) (by pfxreg; exact b14)
      (by pfxreg; exact b12) (by pfxreg; exact b13) (by pfxreg) (by pfxreg; exact b6) rfl rfl hneg hnd hPn (hBe 5 (by omega))
      hBw hBr hr) $$ Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

set_option maxHeartbeats 8000000 in
/-- `0x408fee`: the value zero, `0e+00`, then the length check. -/
theorem e_zero {P : EP} (hP : EOk P) {Pn neg : Nat} {up : BitVec 32} {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x408fee#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = 0)
    (hW : P.W → up = 0) (hneg : neg ≤ 1) (hPn : Pn < 2 ^ 31)
    (hB : neg + Pn + 7 ≤ B) (hBw : P.width.toNat ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eMR P Pn neg up -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, ⟨%j, H12⟩, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave ⟨%w, %hwl, H48⟩ := fd_anyBytes_open _ _ $$ H48
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (P.S + 8) _]
  xstep Hc with H8 (v := up)
  all_goals try rw [h4, show P.S + 8#64 = P.S + 8 by bv_omega]
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try exact hdat.loadW hfit
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  have c1 : up = 0 → f .CF = 1#1 := by intro hu; subst hu; rw [hcf]; decide
  have hk7 : 7 < w.length := by omega
  have a7 : G0[4]! + 55#64 = P.S + 48 + BitVec.ofNat 64 7 := by rw [h4]; bvo
  xstep Hc with H48 writes (w.set 7 48#8)
  all_goals try rw [a7]
  all_goals try exact (huser _ hk7).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk7 _
  all_goals try exact hdat.store1 (by omega) hk7 _
  xstep Hc
  xstep Hc
  xstep Hc
  generalize hW1 : w.set 7 48#8 = w1 at *
  have hw1 : w1.length = 16 := by rw [← hW1]; simp [hwl]
  have hk9 : 9 < w1.length := by omega
  have a9 : G0[4]! + 57#64 = P.S + 48 + BitVec.ofNat 64 9 := by rw [h4]; bvo
  xstep Hc with H48 writes (w1.set 9 43#8)
  all_goals try rw [a9]
  all_goals try exact (huser _ hk9).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk9 _
  all_goals try exact hdat.store1 (by omega) hk9 _
  generalize hW2 : w1.set 9 43#8 = w2 at *
  have hw2 : w2.length = 16 := by rw [← hW2]; simp [hw1]
  xstep Hc
  ihave ⟨%v40, H40⟩ := H40
  rw [ptsN_eq_bytes 8 (P.S + 40) v40]
  xstep Hc with H40 writes (bytesOf 8 (BitVec.ofNat 64 4))
  all_goals try rw [h4]
  all_goals try mside
  have c2 : up = 0 → gpr32 f 0 = 0xffffffff#32 := by
    intro hu; subst hu; simp only [gpr32]; pfxreg; simp; decide
  xstep Hc
  have c3 : up = 0 → gpr32 f 0 = 0x20#32 := by
    intro hu; subst hu; simp only [gpr32]; pfxreg; rw [c2 rfl]; rfl
  xstep Hc
  have he8 : up = 0 → ((f .GPR)[0]!).setWidth 8 = 101#8 := by
    intro hu; pfxreg; rw [c3 hu]; rfl
  have k4 : (f .GPR)[4]! = P.S := by pfxreg; exact h4
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
  have k13 : (f .GPR)[13]!.setWidth 32 = 0 := by pfxreg; exact h13
  have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
  have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
  have k6 : (f .GPR)[6]! = BitVec.ofNat 64 3 := by pfxreg
  have k2 : (f .GPR)[2]! = 48#64 := by pfxreg
  have k1 : (f .GPR)[1]! = 48#64 := by pfxreg
  generalize hG1 : f .GPR = G1 at *
  have hk8 : 8 < w2.length := by omega
  have a8 : G1[4]! + 56#64 = P.S + 48 + BitVec.ofNat 64 8 := by rw [k4]; bvo
  xstep Hc with H48 writes (w2.set 8 ((G1[0]!).setWidth 8))
  all_goals try rw [a8]
  all_goals try exact (huser _ hk8).canonical
  all_goals try exact hdat.readable hfit rfl (by omega)
  all_goals try exact hdat.writable hfit rfl (by omega)
  all_goals try exact writes_store1 hk8 _
  all_goals try exact hdat.store1 (by omega) hk8 _
  xstep Hc
  have hw3 : (w2.set 8 ((G1[0]!).setWidth 8)).length = 16 := by simp [hw2]
  have hw38 : P.W → (w2.set 8 ((G1[0]!).setWidth 8)).getD 8 0 = 101#8 := fun h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact he8 (hW h)
  ihave H40 := ptsN_of_bytes $$ H40
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H8 := ptsN8_join (P.S + 8) up j $$ [H8 H12]
  · isplitl [H8]; · iexact H8
    rw [show P.S + 8 + 4 = P.S + 12 by bvo]; iexact H12
  ihave H8 : word8 (P.S + 8) $$ [H8]
  · iexists _; iexact H8
  iapply (e_len hP (Pn := Pn) (nd := 0) (nt := 4) (a := 2) (s := 3) (EW.of_set hw3 hw38 (by omega) (by omega) (by omega)
    (by omega)) hw3 (by omega) (by omega) hcfg hrip (by pfxreg; exact k4) (by pfxreg; exact k15) (by pfxreg; exact k14)
    (by pfxreg; exact k12) (by pfxreg; exact k13) (by pfxreg) (by pfxreg; exact k6) rfl rfl hneg (by omega) hPn
    (by simp only [eLen]; split <;> omega) hBw hBr hr) $$ Hc Ht Hro Hdot Hm [Hs HR H8 H16 H28 H32 H40 H48 H64 HD]
    Hos Hk HS K
  · unfold eOR; iframe

end SafeJIT.X86.Sep
