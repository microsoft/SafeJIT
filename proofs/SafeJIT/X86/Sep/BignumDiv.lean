import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_divsmall` (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_divsmall`, `0x408760`–`0x4087eb`. -/
def bnDivsmallCode : List Byte :=
  [0x4c, 0x63, 0x97, 0x00, 0x02, 0x00, 0x00, 0x44, 0x89, 0xd1, 0x83, 0xe9, 0x01, 0x78, 0x79, 0x4a,
   0x8d, 0x04, 0x95, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xc9, 0x41, 0x89, 0xf0, 0x4c, 0x8d, 0x5c,
   0x07, 0xfc, 0x48, 0x8d, 0x34, 0x07, 0x4a, 0x8d, 0x04, 0x8d, 0x00, 0x00, 0x00, 0x00, 0x49, 0x29,
   0xc3, 0x31, 0xc0, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x8b, 0x56, 0xfc, 0x48, 0xc1, 0xe0, 0x20, 0x48,
   0x83, 0xee, 0x04, 0x48, 0x09, 0xd0, 0x31, 0xd2, 0x49, 0xf7, 0xf0, 0x89, 0x06, 0x48, 0x89, 0xd0,
   0x4c, 0x39, 0xde, 0x75, 0xe3, 0x48, 0x63, 0xc1, 0x49, 0x8d, 0x4a, 0xfe, 0x4c, 0x29, 0xc9, 0xeb,
   0x16, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x89, 0x87, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83,
   0xe8, 0x01, 0x48, 0x39, 0xc8, 0x74, 0x07, 0x8b, 0x34, 0x87, 0x85, 0xf6, 0x74, 0xea, 0x89, 0xd0,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x31, 0xc0, 0xc3]

variable [G : EngineGS]

theorem ds_js : ∀ k : BitVec 32, k ≤ 128#32 → k ≠ 0#32 → (k - 1#32).msb = false := by bv_decide

theorem bn_divsmall_code : textCode ⊢ codeAt 0x408760#64 bnDivsmallCode := textCode_code (by decide +kernel)

section divsmall
variable {E : CoPset} {Φ : Byte → IP} {sp ra a : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall`'s trim loop (`0x4087d7`), at limb `m`. -/
theorem ds_trim (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    ⊢ codeAt 0x408760#64 bnDivsmallCode -∗
      ∀ f m, ⌜Cfg f ∧ f .RIP = 0x4087d7#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[7]! = a ∧
          (f .GPR)[0]! = BitVec.ofNat 64 m ∧ (f .GPR)[1]! = BitVec.allOnes 64 ∧ m < 128⌝ -∗
      limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %m %⟨hcfg, hrip, h4, hcs, h7, h0, h1, hm⟩ HL HN Hr K
  generalize hG : f .GPR = G0 at *
  subst h4 h7
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[0]! <<< 2#2) (4 * m) 4 (by omega)
    (by rw [h0, shl2_ofNat (by omega)]) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc
  split at hrip
  · have hv : (gpr32 f 0).toNat ≤ 128 := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h0]
      simp [Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega)]; omega
    icases HN with ⟨%k, %hk, HN⟩
    rw [ptsN_eq_bytes 4 _ k]
    xstep Hc with HN writes (bytesOf 4 (gpr32 f 0))
    wstore 4
    ihave HN : cnt G0[7]! $$ [HN]
    · iexists _; isplitr; · ipureintro; exact hv
      rw [ptsN_eq_bytes]; iexact HN
    xstep Hc; xstep Hc; xstep Hc
    rw [h0, h1] at hrip
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos (by decide)] at hrip
      xstep Hc; xret
      iapply K $$ %f %(by xret_k) [HL HN] Hr
      iapply (bn_pack' ha) $$ HL HN
    have hc : (BitVec.ofNat 64 m - 1#64 - BitVec.allOnes 64 == 0) = false := by
      have e : ∀ x : BitVec 64, x - 1#64 - BitVec.allOnes 64 = x := by intro x; bv_decide
      simp only [beq_eq_false_iff_ne, ne_eq, e]; bv_omega
    rw [hc, if_neg (by decide)] at hrip
    iapply IH $$ %f %(m - 1) %⟨hcfg, hrip, by rg, by keep, by rg, by rg; rw [h0]; bv_omega, by rg; exact h1,
      by omega⟩ HL HN Hr K
  · xstep Hc; xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack' ha) $$ HL HN

set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall`'s division loop (`0x408798`), above limb `j - 1`. -/
theorem ds_loop (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {n : Nat}
    (hn : 1 ≤ n) (hn' : n ≤ 128) :
    ⊢ codeAt 0x408760#64 bnDivsmallCode -∗
      ∀ f j, ⌜Cfg f ∧ f .RIP = 0x408798#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[7]! = a ∧
          (f .GPR)[6]! = a + BitVec.ofNat 64 (4 * j) ∧ (f .GPR)[11]! = a ∧ (f .GPR)[8]! ≠ 0 ∧
          (f .GPR)[1]! = BitVec.ofNat 64 (n - 1) ∧ (f .GPR)[9]! = BitVec.ofNat 64 (n - 1) ∧
          (f .GPR)[10]! = BitVec.ofNat 64 n ∧ 1 ≤ j ∧ j ≤ n⌝ -∗
      limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %j %⟨hcfg, hrip, h4, hcs, h7, h6, h11, h8, h1, h9, h10, hj1, hjn⟩ HL HN Hr K
  generalize hG : f .GPR = G0 at *
  subst h4 h7
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[6]! + 0xfffffffffffffffc#64) (4 * (j - 1)) 4 (by omega)
    (by rw [h6]; bv_omega) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  xstep Hc
  case hc => exact h8
  case hd => bv_omega
  ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := G0[6]! - 4#64) (4 * (j - 1)) 4 (by omega)
    (by rw [h6]; bv_omega) $$ HL
  rw [ptsN_eq_bytes 4 _ w']
  xstep Hc with H0 writes (bytesOf 4 (gpr32 f 0))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h11] at hrip
  by_cases hj : j = 1
  · subst hj
    have hc : (G0[6]! - 4#64 - G0[7]! == 0) = true := by simp only [beq_iff_eq]; rw [h6]; bv_omega
    rw [hc, if_neg (by decide)] at hrip
    have e1 := hgpr
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    iapply (ds_trim hpr' ha) $$ Hc %f %(n - 1) %⟨hcfg, hrip, by rg, by keep, by rg, ?_, ?_, by omega⟩ HL HN Hr K
    · rg
      simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, h1]
      rw [sext32_le128 (by simp [Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show n - 1 < 2 ^ 32 by omega)]; omega)]
      simp [Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n - 1 < 2 ^ 32 by omega)]
    · rg; rw [h10, h9]
      have e : BitVec.ofNat 64 (n - 1) = BitVec.ofNat 64 n - 1#64 := by bv_omega
      rw [e]; generalize BitVec.ofNat 64 n = x; bv_decide
  have hc : (G0[6]! - 4#64 - G0[7]! == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; rw [h6]; bv_omega
  rw [hc, if_pos (by decide)] at hrip
  iapply IH $$ %f %(j - 1) %⟨hcfg, hrip, by rg, by keep, by rg, by rg; rw [h6]; bv_omega, by rg; exact h11,
    by rg; exact h8, by rg; exact h1, by rg; exact h9, by rg; exact h10, by omega, by omega⟩ HL HN Hr K

end divsmall


set_option maxHeartbeats 4000000 in
spec_holds bn_divsmall_spec := by
  replace hrip : f .RIP = 0x408760#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hr K
  ihave #Hc := bn_divsmall_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes]
  xstep Hc with HN (v := k)
  wload 4
  rw [sext32_le128 hk] at hgpr
  ihave HN : cnt Gr[7]! $$ [HN]
  · iexists k; isplitr; · ipureintro; exact hk
    rw [ptsN_eq_bytes]; iexact HN
  have e0 := hgpr
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, e0, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip hgpr
  have hsw : BitVec.setWidth 32 (BitVec.ofNat 64 k.toNat) = k := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show k.toNat < 2 ^ 64 by omega)]
  have hk2 : BitVec.setWidth 32 (BitVec.setWidth 64 k) = k := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [hsw, hk2] at hrip hgpr
  by_cases hk0 : k = 0#32
  · subst hk0
    rw [if_pos (by decide)] at hrip
    xstep Hc; xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack' ha) $$ HL HN
  have hk128 : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using hk
  rw [ds_js k hk128 hk0, if_neg (by decide)] at hrip
  have hn1 : 1 ≤ k.toNat := by
    rcases Nat.lt_or_ge 0 k.toNat with h' | h'
    · exact h'
    exfalso; apply hk0; apply BitVec.eq_of_toNat_eq; simp; omega
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have hkm1 : BitVec.setWidth 64 (k - 1#32) = BitVec.ofNat 64 (k.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hsh := shl2_ofNat (j := k.toNat) (by omega)
  have hsh' := shl2_ofNat (j := k.toNat - 1) (by omega)
  have hk3 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (k.toNat - 1))) =
      BitVec.ofNat 64 (k.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show k.toNat - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k.toNat - 1 < 2 ^ 32 by omega)]
  iapply (ds_loop hpr' ha hn1 hk) $$ Hc %f %k.toNat %⟨hcfg, hrip, by rg, by keep, by rg, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega⟩ HL HN Hr K
  all_goals rg
  all_goals simp (disch := decide) only [gpr32, e3, e4, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self, hkm1, hsh, hk3, hsh']
  · bv_omega
  · bv_omega
  · intro h; apply hd; bv_omega

end SafeJIT.X86.Sep
