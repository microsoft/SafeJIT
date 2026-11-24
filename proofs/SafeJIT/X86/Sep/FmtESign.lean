/-
`fmt_e`: the leading zeros (`0x40941d`), the sign (`0x409062`) and the leading spaces (`0x40934a`).
-/
import SafeJIT.X86.Sep.FmtEFirst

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

/-- The length of the number after the sign. -/
abbrev eLen (Pn nt : Nat) : Nat := 1 + (if Pn = 0 then 0 else Pn + 1) + nt

set_option maxHeartbeats 8000000 in
/-- `0x40941d`: the leading zeros (`z` of them), then the first digit. -/
theorem e_zp1 {P : EP} (hP : EOk P) {Pn neg nt nd z : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x40941d#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 z) (hl : P.left = 0) (hnd : nd ≤ 780) (hPn : Pn < 2 ^ 31)
    (hB : z + eLen Pn nt ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  simp only [eLen] at hB
  ihave #⟨-, Hz1⟩ := Hro
  generalize hZ0 : f .ZMM = Z0 at *
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hz1 (v := leBytes 16 fun j => (List.replicate 16 (48 : Byte)).getD j 0)
  all_goals try (simpa using hdat.load hfit (n := 16) (off := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hP.pm (n := 16) (off := 0) (by simp))
  rw [zer16_le] at hzmm
  xstep Hc
  xstep Hc
  have hx : ((f .ZMM)[0]!).extractLsb' 0 128 = zer16 := by rw [hzmm]; exact xmm0_lo _ (by decide) _
  clear hzmm
  iapply (e_fill hP zer16_bytes (pc := 0x40942d#64) (.inr (.inr (.inr rfl))) hcfg hrip (by pfxreg; exact h4) hx)
    $$ Hc H64
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ Hbuf
  rw [hgpr] at hgpr2
  simp only [BitVec.reduceAdd] at hrip2
  clear hx
  xstep Hc
  xstep Hc
  rw [h5] at hrip
  have hz : z < 2 ^ 64 := by omega
  have k5 : P.left ≠ 0 → (f2 .GPR)[5]! = BitVec.ofNat 64 0 := fun h => absurd hl h
  by_cases h0 : z = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_first hP (fl := 0) (nd := nd) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
      (by pfxreg; exact h14) (by pfxreg; exact h12) (by pfxreg; exact h13) k5 hnd hPn (by omega) hBr hr) $$
      Hc Ht Hro Hdot [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe
  · rw [if_neg (by rw [show (BitVec.ofNat 64 z == 0) = false by simp; bv_omega]; decide)] at hrip
    have k12 : (f2 .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
    have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by pfxreg; exact h13
    have k14 : (f2 .GPR)[14]! = P.spc := by pfxreg; exact h14
    iapply (epadA_all (P := P) (G0 := f2 .GPR) (c := 48) (.inr rfl) (z / 32 + 1) z (by omega) (by omega) hz
      os acc r f2 (by omega) hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; rw [h4]; rfl)
      (by pfxreg; exact h5) (fun _ _ => rfl)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
    iintro %f' %os' %⟨hc', hr', h4', h15', -, hK, hs'⟩ Hs H8 H16 Hbuf Hos Hk
    have hE' := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate z 48) (B' := B - z)
      (W := P.W) (W' := P.W) (B := B) hs' (by simp; omega) (fun h => .inl h)
    simp only [List.length_replicate] at hE'
    ihave K := hE' $$ K
    ihave Hbuf := anyBytes_of (n := 32) (by simp) $$ Hbuf
    iapply (e_first hP (fl := 0) (nd := nd) hw hc' hr' h4' h15' ((hK 14 (by simp)).trans k14)
      ((hK 12 (by simp)).trans k12) (by rw [hK 13 (by simp)]; exact k13) (fun h => absurd hl h)
      hnd hPn (B := B - z) (by omega) (by omega) (by omega)) $$
      Hc Ht Hro Hdot [Hs HR H8 H16 H28 H32 H40 H48 Hbuf HD] Hos Hk HS K
    · unfold eOR; iframe

set_option maxHeartbeats 8000000 in
/-- `0x409062`: the sign, then the leading zeros (if zero-padded) and the first digit. RBP holds the
padding `fl`, which is emitted later unless neither left-justified nor zero-padded. -/
theorem e_sign {P : EP} (hP : EOk P) {Pn neg nt fl nd : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x409062#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 fl) (hneg : neg ≤ 1) (hnd : nd ≤ 780) (hPn : Pn < 2 ^ 31)
    (hB : neg + eLen Pn nt + (if P.left = 0 ∧ zero = 0 then 0 else fl) ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ □ bytesQ &"."#64 .discard P.pm [46] -∗
      □ bytesQ &"--"+0x1#64 .discard P.pm [45] -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro #Hdot #Hm ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk ⟨HL, HZ, HW⟩ K
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs0, Hs, ⟨%w0, H0⟩⟩ := e_slots_out P $$ Hs
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  rw [ptsN_eq_bytes 8 (P.S + 32) _]
  xstep Hc with H32 (v := BitVec.ofNat 64 neg)
  all_goals try rw [h4]
  all_goals try mside
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409074#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = P.S - 8 := by pfxreg; rw [h4]
  have k6 : (f .GPR)[6]! = &"--"+0x1#64 := by pfxreg; try rfl
  have k7 : (f .GPR)[7]! = P.o := by pfxreg; exact h15
  ihave H0 : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (e_out (P := P) (bs := List.replicate neg 45) (dq := .discard) (p := P.pm) hcfg hrip k4 k7
      (by rw [List.length_replicate]; pfxreg; simp; omega) hP.pm (by simp; omega)) $$ Ht Hs0 Hs H0 Hos Hk []
  · rw [k6]
    rcases (by omega : neg = 0 ∨ neg = 1) with h | h
    · rw [h, List.replicate_zero, bytesQ_nil]; iempintro
    · rw [h, List.replicate_one]; iexact Hm
  iintro %f' %os' %hx %hs Hs Hos Hk -
  rw [List.length_replicate]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have gC : ∀ j ∈ calleeSaved, (f' .GPR)[j]! = (f .GPR)[j]! := hcs'
  rw [hgpr] at gC
  clear hcfg hrip hzmm hgpr hcs'
  have hrip : f' .RIP = 0x409074#64 := by rw [hrip', hra1]
  have hcfg := hcfg'
  have e14 : (f' .GPR)[14]! = P.spc := by
    rw [gC 14 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have e4 : (f' .GPR)[4]! = P.S := by rw [h4']; bvo
  have e15 : (f' .GPR)[15]! = P.o := by
    rw [gC 15 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have e12 : (f' .GPR)[12]! = BitVec.ofNat 64 Pn := by
    rw [gC 12 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have e13 : (f' .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd := by
    rw [gC 13 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  have e5 : (f' .GPR)[5]! = BitVec.ofNat 64 fl := by
    rw [gC 5 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  clear gC h4' hrip' hcfg'
  generalize hG1 : f' .GPR = G1 at *
  have hE := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := List.replicate neg 45) (B' := B - neg)
    (W := P.W) (W' := P.W) (B := B) hs (by simp; omega) (fun h => .inl h)
  simp only [List.length_replicate] at hE
  ihave K := hE $$ K
  rw [← ptsN_eq_bytes 8 (P.S + 32) _]
  simp only [eLen] at hB
  rw [ptsN_eq_bytes 4 P.spc _]
  xstep Hc with HL (v := P.left)
  all_goals try rw [e14]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have hdx : gpr32 f' 7 = P.left := by simp [gpr32, hgpr]
  xstep Hc
  xstep Hc
  rw [hdx] at hrip
  by_cases hl : P.left = 0
  · simp [hl] at hrip
    rw [ptsN_eq_bytes 4 (P.spc + 4) _]
    xstep Hc with HZ (v := zero)
    all_goals try rw [e14]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.loadW hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    have hsx : gpr32 f' 6 = zero := by simp [gpr32, hgpr]
    xstep Hc
    xstep Hc
    rw [hsx] at hrip
    ihave HS : specAt P.spc P.left zero P.width $$ [HL HZ HW]
    · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes]; unfold specAt; iframe
    by_cases hz : zero = 0
    · simp [hz] at hrip
      rw [if_pos (show P.left = 0 ∧ zero = 0 from ⟨hl, hz⟩)] at hB
      iapply (e_first hP (fl := 0) (nd := nd) hw hcfg hrip (by pfxreg; exact e4) (by pfxreg; exact e15)
        (by pfxreg; exact e14) (by pfxreg; exact e12) (by pfxreg; exact e13) (fun h => absurd hl h) hnd hPn
        (B := B - neg) (by omega) (by omega) (by omega)) $$
        Hc Ht Hro Hdot [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
    · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr hz]; rfl)] at hrip
      rw [if_neg (show ¬(P.left = 0 ∧ zero = 0) from fun h => hz h.2)] at hB
      iapply (e_zp1 hP (z := fl) (nd := nd) hw hcfg hrip (by pfxreg; exact e4) (by pfxreg; exact e15)
        (by pfxreg; exact e14) (by pfxreg; exact e12) (by pfxreg; exact e13) (by pfxreg; exact e5) hl hnd hPn
        (B := B - neg) (by simp only [eLen]; omega) (by omega) (by omega)) $$
        Hc Ht Hro Hdot [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr hl]; rfl)] at hrip
    rw [if_neg (show ¬(P.left = 0 ∧ zero = 0) from fun h => hl h.1)] at hB
    ihave HS : specAt P.spc P.left zero P.width $$ [HL HZ HW]
    · rw [← ptsN_eq_bytes]; unfold specAt; iframe
    iapply (e_first hP (fl := fl) (nd := nd) hw hcfg hrip (by pfxreg; exact e4) (by pfxreg; exact e15)
      (by pfxreg; exact e14) (by pfxreg; exact e12) (by pfxreg; exact e13) (fun _ => by pfxreg; exact e5) hnd hPn
      (B := B - neg) (by omega) (by omega) (by omega)) $$
      Hc Ht Hro Hdot [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

end SafeJIT.X86.Sep
