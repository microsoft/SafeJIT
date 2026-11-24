import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_mulpow` (`src/libc/bignum.c`) in the separation logic: it keeps the bignum (`bnAt`)
well formed, calling `__bn_muladd` (whose spec is assumed).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_mulpow`, `0x408530`–`0x4085c2`. -/
def bnMulpowCode : List Byte :=
  [0x41, 0x54, 0xb8, 0x95, 0x73, 0xc2, 0x48, 0x41, 0x89, 0xf4, 0x41, 0x89, 0xd3, 0x55, 0xbd, 0x00,
   0xca, 0x9a, 0x3b, 0x53, 0x31, 0xdb, 0x83, 0xfe, 0x05, 0x0f, 0x94, 0xc3, 0x0f, 0x44, 0xe8, 0x8d,
   0x1c, 0x9d, 0x09, 0x00, 0x00, 0x00, 0x39, 0xda, 0x73, 0x0e, 0xeb, 0x24, 0x0f, 0x1f, 0x40, 0x00,
   0x41, 0x29, 0xdb, 0x41, 0x39, 0xdb, 0x72, 0x18, 0x31, 0xd2, 0x89, 0xee, 0xe8, 0xef, 0xfe, 0xff,
   0xff, 0x85, 0xc0, 0x74, 0xeb, 0x5b, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x5d, 0x41, 0x5c, 0xc3, 0x90,
   0x45, 0x85, 0xdb, 0x74, 0x36, 0x31, 0xc0, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x41, 0xf6, 0xc3, 0x01,
   0x74, 0x0e, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x44, 0x89, 0xe6, 0x44, 0x39, 0xd8, 0x74, 0x11, 0x90,
   0x41, 0x0f, 0xaf, 0xf4, 0x83, 0xc0, 0x02, 0x41, 0x0f, 0xaf, 0xf4, 0x44, 0x39, 0xd8, 0x75, 0xf0,
   0x5b, 0x31, 0xd2, 0x5d, 0x41, 0x5c, 0xe9, 0xa5, 0xfe, 0xff, 0xff, 0xbe, 0x01, 0x00, 0x00, 0x00,
   0xeb, 0xee]


variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]

theorem bn_mulpow_code : textCode ⊢ codeAt 0x408530#64 bnMulpowCode := textCode_code (by decide +kernel)

section mulpow
variable {E : CoPset} {Φ : Byte → IP} {sp ra a : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

/-- `__bn_mulpow`'s frame below `sp`: the saved RBX, RBP, R12 and the call slot. -/
abbrev mpFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 32) 1 ∗ bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[3]!) ∗
    bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[5]!) ∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[12]!))

theorem mp_pack : ⊢ mpFr sp Gr -∗ slots (sp - 32) 4 := by
  iintro ⟨Hs, H3, H5, H12⟩
  ihave H3 := ptsN_of_bytes $$ H3
  ihave H5 := ptsN_of_bytes $$ H5
  ihave H12 := ptsN_of_bytes $$ H12
  ihave H3 := slots_of_ptsN $$ H3
  ihave H5 := slots_of_ptsN $$ H5
  ihave H12 := slots_of_ptsN $$ H12
  ihave Hs := slots_cat 1 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 2 1 (by bv_omega) $$ Hs H5
  iapply (slots_cat 3 1 (by bv_omega)) $$ Hs H12

set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow`'s tail (`0x4085b0`): restore the registers and tail-call `__bn_muladd`. -/
theorem mp_tail (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4085b0#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = a)
    (hk : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x408530#64 bnMulpowCode -∗ textCode -∗ bnAt a -∗ mpFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HB ⟨Hs, H3, H5, H12⟩ Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc with H3 (v := Gr[3]!)
  · rw [h4]; exact hdat.load8' hfit
  · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc
  xstep Hc with H5 (v := Gr[5]!)
  · simp (disch := decide) only [vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]; exact hdat.load8' hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc with H12 (v := Gr[12]!)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]; exact hdat.load8' hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]
    simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc
  have g4 : (f .GPR)[4]! = sp := by
    rg; rw [h4]; bv_omega
  have g7 : (f .GPR)[7]! = a := by rg; exact h7
  have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try exact hk _ (by decide))
  have M := bn_muladd_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr'
  rw [g4, g7] at M
  iapply M $$ Ht HB Hr
  iintro %f' %hx ⟨HB, -⟩ Hr
  iapply K $$ %f' %(hx.mono gk) [HB Hs H3 H5 H12] Hr
  isplitl [HB]
  · iexact HB
  iapply (mp_pack (Gr := Gr)) $$ [Hs H3 H5 H12]
  unfold mpFr
  iframe Hs H3 H5 H12

/-- `__bn_mulpow`'s register invariant: the frame, `a`, and R13–R15 kept. -/
def MpI (sp a : Addr) (Gr G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 24 ∧ G[7]! = a ∧ G[13]! = Gr[13]! ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

set_option hygiene false in
/-- `MpI` after some steps, from `hI : MpI sp a Gr G0` and `hgpr`. -/
macro "mpi" : tactic => `(tactic| (
  obtain ⟨i4, i7, i13, i14, i15⟩ := hI
  exact ⟨by rg; exact i4, by rg; exact i7, by rg; exact i13, by rg; exact i14, by rg; exact i15⟩))

theorem MpI.keep {G : Vector (BitVec 64) 16} (h : MpI sp a Gr G) : ∀ i ∈ [13, 14, 15], G[i]! = Gr[i]! := by
  intro i hi
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow`'s power loop (`0x4085a0`): pure register arithmetic, then the tail. -/
theorem mp_pow (hpr' : pm'.r = true) :
    ⊢ codeAt 0x408530#64 bnMulpowCode -∗ textCode -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x4085a0#64 ∧ MpI sp a Gr (f .GPR)⌝ -∗
      bnAt a -∗ mpFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht
  iloeb as IH
  iintro %f %⟨hcfg, hrip, hI⟩ HB HF Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply IH $$ %f %⟨hcfg, hrip, by mpi⟩ HB HF Hr K
  · have hI' : MpI sp a Gr (f .GPR) := by mpi
    iapply (mp_tail hpr' hcfg hrip hI'.1 hI'.2.1 hI'.keep) $$ Hc Ht HB HF Hr K

set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow`'s small-power path (`0x408580`): compute `base^k` in registers. -/
theorem mp_small (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408580#64)
    (hI : MpI sp a Gr (f .GPR)) :
    ⊢ codeAt 0x408530#64 bnMulpowCode -∗ textCode -∗
      bnAt a -∗ mpFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HB HF Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc
    have hI' : MpI sp a Gr (f .GPR) := by mpi
    iapply (mp_tail hpr' hcfg hrip hI'.1 hI'.2.1 hI'.keep) $$ Hc Ht HB HF Hr K
  · xstep Hc; xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (mp_pow hpr') $$ Hc Ht %f %⟨hcfg, hrip, by mpi⟩ HB HF Hr K
    · xstep Hc; xstep Hc; xstep Hc; xstep Hc
      split at hrip
      · have hI' : MpI sp a Gr (f .GPR) := by mpi
        iapply (mp_tail hpr' hcfg hrip hI'.1 hI'.2.1 hI'.keep) $$ Hc Ht HB HF Hr K
      · xstep Hc
        iapply (mp_pow hpr') $$ Hc Ht %f %⟨hcfg, hrip, by mpi⟩ HB HF Hr K

set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow`'s overflow exit (`0x408575`): restore the registers, return `-1`. -/
theorem mp_fail (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408575#64)
    (hI : MpI sp a Gr (f .GPR)) :
    ⊢ codeAt 0x408530#64 bnMulpowCode -∗ bnAt a -∗ mpFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HB ⟨Hs, H3, H5, H12⟩ Hr K
  generalize hG : f .GPR = G0 at *
  have h4 := hI.1
  xstep Hc with H3 (v := Gr[3]!)
  · rw [h4]; exact hdat.load8' hfit
  · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc
  xstep Hc with H5 (v := Gr[5]!)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]; exact hdat.load8' hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc with H12 (v := Gr[12]!)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]; exact hdat.load8' hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]
    simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc with Hr (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [h4]; bv_omega
    · have hk := hI.keep
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try exact hk _ (by decide))
  iapply K $$ %f %hx [HB Hs H3 H5 H12] Hr
  isplitl [HB]
  · iexact HB
  iapply (mp_pack (Gr := Gr)) $$ [Hs H3 H5 H12]
  unfold mpFr
  iframe Hs H3 H5 H12

theorem mp_slot {b : Addr} {w : BitVec 64} : ⊢ bytesAt b rwPerm (qword w) -∗ slots b 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

set_option maxHeartbeats 4000000 in
/-- `__bn_mulpow`'s chunk loop (`0x408568`): `__bn_muladd(a, mult, 0)` per chunk. -/
theorem mp_loop (hpr' : pm'.r = true) :
    ⊢ codeAt 0x408530#64 bnMulpowCode -∗ textCode -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x408568#64 ∧ MpI sp a Gr (f .GPR)⌝ -∗
      bnAt a -∗ mpFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht
  iloeb as IH
  iintro %f %⟨hcfg, hrip, hI⟩ HB ⟨Hs, H3, H5, H12⟩ Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc; xstep Hc
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408571#64 := ⟨_, rfl⟩
  have hI1 : MpI sp a Gr (f .GPR) := by mpi
  clear hI
  generalize hG1 : f .GPR = G1 at *
  have hs32 : G1[4]! - 8 = sp - 32 := by rw [hI1.1]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have c7 : (f .GPR)[7]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hI1.2.1]
  have ck : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    have hk := hI1.keep
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      (simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk _ (by decide))
  have M := bn_muladd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [c4, c7] at M
  iapply M $$ Ht HB H0
  iintro %f2 %hx ⟨HB, %⟨g7, -⟩⟩ H0
  have hI : MpI sp a Gr (f2 .GPR) := by
    refine ⟨by rw [hx.2.2.1]; bv_omega, g7, ?_, ?_, ?_⟩
    · rw [hx.2.2.2 13 (by decide), ck 13 (by decide)]
    · rw [hx.2.2.2 14 (by decide), ck 14 (by decide)]
    · rw [hx.2.2.2 15 (by decide), ck 15 (by decide)]
  have hcfg2 := hx.1
  have hrip2 : f2 .RIP = 0x408571#64 := by rw [hx.2.1, hra1]
  ihave Hs := mp_slot $$ H0
  clear hx hra1 c4 c7 ck M hgpr hrip hcfg hs32 hI1
  generalize hG2 : f2 .GPR = G2 at *
  rename_i f2'
  xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (mp_small hpr' hcfg hrip (by mpi)) $$ Hc Ht HB [Hs H3 H5 H12] Hr K
      unfold mpFr; iframe Hs H3 H5 H12
    · iapply IH $$ %f %⟨hcfg, hrip, by mpi⟩ HB [Hs H3 H5 H12] Hr K
      unfold mpFr; iframe Hs H3 H5 H12
  · iapply (mp_fail hpr' hcfg hrip (by first | (rw [hgpr]; exact hI) | exact hI)) $$ Hc HB [Hs H3 H5 H12] Hr K
    unfold mpFr; iframe Hs H3 H5 H12

end mulpow

set_option maxHeartbeats 4000000 in
spec_holds bn_mulpow_spec := by
  replace hrip : f .RIP = 0x408530#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp
  generalize ha : Gr[7]! = a
  iintro #Ht HB Hs Hr K
  ihave #Hc := bn_mulpow_code $$ Ht
  ihave ⟨Hs, ⟨%w12, H12⟩, -⟩ := slots_pick (b := sp - 8) 3 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w5, H5⟩, -⟩ := slots_pick (b := sp - 16) 2 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w3, H3⟩, -⟩ := slots_pick (b := sp - 24) 1 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w12, ptsN_eq_bytes 8 (sp - 16) w5, ptsN_eq_bytes 8 (sp - 24) w3]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H12 writes (bytesOf 8 b12)
  all_goals try (rw [hG])
  all_goals try (rw [hs8])
  all_goals try (subst hb12; mside)
  xstep Hc; xstep Hc; xstep Hc
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    bv_omega
  have q5 : (f .GPR)[5]! = b5 := by
    rw [hgpr, hb5]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e0 := hgpr
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H5 writes (bytesOf 8 b5)
  all_goals try (rw [hs16])
  all_goals try (rw [q5])
  all_goals try mside
  xstep Hc
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs24 : (f .GPR)[4]! - 8 = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs16]
    bv_omega
  have q3 : (f .GPR)[3]! = b3 := by
    rw [hgpr, e0, hb3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H3 writes (bytesOf 8 b3)
  all_goals try (rw [hs24])
  all_goals try (rw [q3])
  all_goals try mside
  have hI : MpI sp a Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs24] <;>
      rw [e1, e0] <;> simp (disch := decide) only [vector_set!_getElem!_ne, ha]
  have e2 := hgpr
  clear e0 e1 q3 q5 hs8 hs16 hs24
  generalize hG2 : f .GPR = G2 at *
  subst hb12 hb5 hb3
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have hI : MpI sp a Gr (f .GPR) := by mpi
  ihave HF : mpFr sp Gr $$ [Hs H3 H5 H12]
  · unfold mpFr; iframe Hs H3 H5 H12
  clear e2
  generalize hG3 : f .GPR = G3 at *
  split at hrip
  · iapply (mp_loop (sp := sp) (a := a) (Gr := Gr) hpr') $$ Hc Ht %f %⟨hcfg, hrip, by rw [hG3]; exact hI⟩ HB HF Hr K
  · xstep Hc
    iapply (mp_small hpr' hcfg hrip (by rw [hgpr]; exact hI)) $$ Hc Ht HB HF Hr K
end SafeJIT.X86.Sep
