import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_sub` (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_sub`, `0x408850`–`0x4088c7`. -/
def bnSubCode : List Byte :=
  [0x44, 0x8b, 0x9f, 0x00, 0x02, 0x00, 0x00, 0x48, 0x89, 0xf9, 0x45, 0x85, 0xdb, 0x7e, 0x67, 0x44,
   0x8b, 0x96, 0x00, 0x02, 0x00, 0x00, 0x4d, 0x63, 0xcb, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x66, 0x90,
   0x31, 0xff, 0x41, 0x39, 0xd2, 0x7e, 0x03, 0x8b, 0x3c, 0x96, 0x8b, 0x04, 0x91, 0x48, 0x29, 0xf8,
   0x4c, 0x29, 0xc0, 0x89, 0x04, 0x91, 0x48, 0xc1, 0xe8, 0x20, 0x48, 0x83, 0xc2, 0x01, 0x83, 0xe0,
   0x01, 0x49, 0x89, 0xc0, 0x4c, 0x39, 0xca, 0x75, 0xd7, 0x41, 0x83, 0xeb, 0x01, 0x48, 0x83, 0xea,
   0x02, 0x49, 0x63, 0xc3, 0x45, 0x89, 0xdb, 0x4c, 0x29, 0xda, 0xeb, 0x13, 0x0f, 0x1f, 0x40, 0x00,
   0x89, 0x81, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83, 0xe8, 0x01, 0x48, 0x39, 0xd0, 0x74, 0x07, 0x8b,
   0x34, 0x81, 0x85, 0xf6, 0x74, 0xea, 0xc3]

variable [G : EngineGS]

theorem bn_sub_code : textCode ⊢ codeAt 0x408850#64 bnSubCode := textCode_code (by decide +kernel)

theorem sb_exit {i : Nat} (hi : i < 128) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (i + 1)) - 1#32))) =
      BitVec.ofNat 64 i ∧
    BitVec.ofNat 64 i + 1#64 - 2#64 - BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (i + 1)) - 1#32))) = BitVec.allOnes 64 := by
  have e : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 := by bv_omega
  have hx : BitVec.ofNat 64 i < 128#64 := by bv_omega
  rw [e]; generalize BitVec.ofNat 64 i = x at *
  constructor <;> bv_decide

theorem sb_jle : ∀ k : BitVec 32, k ≤ 128#32 → k ≠ 0#32 →
    ¬(BitVec.ofBool (k == 0) = 1#1 ∨ BitVec.ofBool k.msb ≠ 0) := by bv_decide

section sub
variable {E : CoPset} {Φ : Byte → IP} {sp ra a b : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `__bn_sub`'s trim loop (`0x4088bf`), at limb `m`. -/
theorem sb_trim (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    ⊢ codeAt 0x408850#64 bnSubCode -∗
      ∀ f m, ⌜Cfg f ∧ f .RIP = 0x4088bf#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[1]! = a ∧
          (f .GPR)[0]! = BitVec.ofNat 64 m ∧ (f .GPR)[2]! = BitVec.allOnes 64 ∧ m < 128⌝ -∗
      limbs a -∗ cnt a -∗ bnAt b -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ bnAt b)) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %m %⟨hcfg, hrip, h4, hcs, h1, h0, h2, hm⟩ HL HN HB Hr K
  generalize hG : f .GPR = G0 at *
  subst h4 h1
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[1]! + G0[0]! <<< 2#2) (4 * m) 4 (by omega)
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
    ihave HN : cnt G0[1]! $$ [HN]
    · iexists _; isplitr; · ipureintro; exact hv
      rw [ptsN_eq_bytes]; iexact HN
    xstep Hc; xstep Hc; xstep Hc
    rw [h0, h2] at hrip
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos (by decide)] at hrip
      xret
      iapply K $$ %f %(by xret_k) [HL HN HB] Hr
      isplitr [HB]; · iapply (bn_pack' ha) $$ HL HN
      iexact HB
    have hc : (BitVec.ofNat 64 m - 1#64 - BitVec.allOnes 64 == 0) = false := by
      have e : ∀ x : BitVec 64, x - 1#64 - BitVec.allOnes 64 = x := by intro x; bv_decide
      simp only [beq_eq_false_iff_ne, ne_eq, e]; bv_omega
    rw [hc, if_neg (by decide)] at hrip
    iapply IH $$ %f %(m - 1) %⟨hcfg, hrip, by rg, by keep, by rg, by rg; rw [h0]; bv_omega, by rg; exact h2,
      by omega⟩ HL HN HB Hr K
  · xret
    iapply K $$ %f %(by xret_k) [HL HN HB] Hr
    isplitr [HB]; · iapply (bn_pack' ha) $$ HL HN
    iexact HB

set_option maxHeartbeats 4000000 in
/-- `__bn_sub`'s main loop (`0x408870`), at limb `i`. -/
theorem sb_loop (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64)
    (hb : b.toNat % 4 = 0 ∧ b.toNat + 516 < 2 ^ 64) {ka kb : Nat} (hka : ka ≤ 128) :
    ⊢ codeAt 0x408850#64 bnSubCode -∗
      ∀ f i, ⌜Cfg f ∧ f .RIP = 0x408870#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[1]! = a ∧
          (f .GPR)[6]! = b ∧ (f .GPR)[2]! = BitVec.ofNat 64 i ∧ (f .GPR)[9]! = BitVec.ofNat 64 ka ∧
          (f .GPR)[11]! = BitVec.ofNat 64 ka ∧ (f .GPR)[10]! = BitVec.ofNat 64 kb ∧ i < ka⌝ -∗
      limbs a -∗ cnt a -∗ limbs b -∗ cnt b -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ bnAt b)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %i %⟨hcfg, hrip, h4, hcs, h1, h6, h2, h9, h11, h10, hi⟩ HL HN HLb HNb Hr K
  generalize hG : f .GPR = G0 at *
  subst h4 h1 h6
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h2, h10] at hrip
  split at hrip
  case' isTrue =>
    have g2 : (f .GPR)[2]! = BitVec.ofNat 64 i := by rg; exact h2
    have gcs : Keep Gr (f .GPR) := by keep
    have g1 : (f .GPR)[1]! = G0[1]! := by rg
    have g6 : (f .GPR)[6]! = G0[6]! := by rg
    have g9 : (f .GPR)[9]! = BitVec.ofNat 64 ka := by rg; exact h9
    have g11 : (f .GPR)[11]! = BitVec.ofNat 64 ka := by rg; exact h11
    have g10 : (f .GPR)[10]! = BitVec.ofNat 64 kb := by rg; exact h10
    have g4 : (f .GPR)[4]! = G0[4]! := by rg
    clear hcs
    generalize hG1 : f .GPR = G1 at *
    have hcs := gcs
    clear hgpr
  case' isFalse =>
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[6]! + G0[2]! <<< 2#2) (4 * i) 4 (by omega)
      (by rw [h2, shl2_ofNat (by omega)]) $$ HLb
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 (v := w)
    wload 4
    ihave HLb := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    have g2 : (f .GPR)[2]! = BitVec.ofNat 64 i := by rg; exact h2
    have gcs : Keep Gr (f .GPR) := by keep
    have g1 : (f .GPR)[1]! = G0[1]! := by rg
    have g6 : (f .GPR)[6]! = G0[6]! := by rg
    have g9 : (f .GPR)[9]! = BitVec.ofNat 64 ka := by rg; exact h9
    have g11 : (f .GPR)[11]! = BitVec.ofNat 64 ka := by rg; exact h11
    have g10 : (f .GPR)[10]! = BitVec.ofNat 64 kb := by rg; exact h10
    have g4 : (f .GPR)[4]! = G0[4]! := by rg
    clear hcs
    generalize hG1 : f .GPR = G1 at *
    have hcs := gcs
    clear hgpr
  all_goals
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[1]! + G1[2]! <<< 2#2) (4 * i) 4 (by omega)
      (by rw [g2, g1, shl2_ofNat (by omega)]) $$ HL
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 (v := w)
    wload 4
    xstep Hc; xstep Hc
    xstep Hc with H0 writes (bytesOf 4 (gpr32 f 0))
    wstore 4
    ihave HL := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    xstep Hc; xstep Hc
    have e := hgpr
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, g2, g9] at hrip
    by_cases hi1 : i + 1 = ka
    · subst hi1
      have hc : (BitVec.ofNat 64 i + 1#64 - BitVec.ofNat 64 (i + 1) == 0) = true := by
        simp only [beq_iff_eq]; bv_omega
      rw [hc, if_neg (by decide)] at hrip
      have e1 := hgpr
      xstep Hc
      have e2 := hgpr
      xstep Hc
      have e3 := hgpr
      xstep Hc
      have e4 := hgpr
      xstep Hc; xstep Hc; xstep Hc
      ihave HB : bnAt G0[6]! $$ [HLb HNb]
      · iapply (bn_pack' hb) $$ HLb HNb
      iapply (sb_trim hpr' ha) $$ Hc %f %i %⟨hcfg, hrip, by rg; exact g4, by keep, by rg; exact g1, ?_, ?_,
        by omega⟩ HL HN HB Hr K
      all_goals rg
      all_goals simp (disch := decide) only [gpr32, e1, e2, e3, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, g2, g11]
      · exact (sb_exit (by omega)).1
      · exact (sb_exit (by omega)).2
    have hc : (BitVec.ofNat 64 i + 1#64 - BitVec.ofNat 64 ka == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
    rw [hc, if_pos (by decide)] at hrip
    iapply IH $$ %f %(i + 1) %⟨hcfg, hrip, by rg; exact g4, by keep, by rg; exact g1, by rg; exact g6,
      by rg; rw [g2]; bv_omega, by rg; exact g9, by rg; exact g11, by rg; exact g10, by omega⟩ HL HN HLb HNb Hr K

end sub

set_option maxHeartbeats 4000000 in
spec_holds bn_sub_spec := by
  replace hrip : f .RIP = 0x408850#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%ka, %hka, HN⟩⟩ ⟨%hb, HLb, ⟨%kb, %hkb, HNb⟩⟩ Hr K
  ihave #Hc := bn_sub_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes 4 (Gr[7]! + 512) ka]
  xstep Hc with HN (v := ka)
  wload 4
  ihave HN : cnt Gr[7]! $$ [HN]
  · iexists ka; isplitr; · ipureintro; exact hka
    rw [ptsN_eq_bytes]; iexact HN
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  have hk2 : BitVec.setWidth 32 (BitVec.setWidth 64 ka) = ka := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hk2] at hrip
  by_cases hk0 : ka = 0#32
  · subst hk0
    rw [if_pos (by decide)] at hrip
    ihave HNb : cnt Gr[6]! $$ [HNb]
    · iexists kb; isplitr; · ipureintro; exact hkb
      iexact HNb
    xret
    iapply K $$ %f %(by xret_k) [HL HN HLb HNb] Hr
    isplitl [HL HN]
    · iapply (bn_pack' ha) $$ HL HN
    iapply (bn_pack' hb) $$ HLb HNb
  have hk128 : ka ≤ 128#32 := by rw [BitVec.le_def]; simpa using hka
  rw [if_neg (sb_jle ka hk128 hk0)] at hrip
  have hn1 : 1 ≤ ka.toNat := by
    rcases Nat.lt_or_ge 0 ka.toNat with h' | h'
    · exact h'
    exfalso; apply hk0; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [ptsN_eq_bytes 4 (Gr[6]! + 512) kb]
  xstep Hc with HNb (v := kb)
  wload 4
  ihave HNb : cnt Gr[6]! $$ [HNb]
  · iexists kb; isplitr; · ipureintro; exact hkb
    rw [ptsN_eq_bytes]; iexact HNb
  have e1 := hgpr
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  iapply (sb_loop (kb := kb.toNat) hpr' ha hb hka) $$ Hc %f %0 %⟨hcfg, hrip, by rg, by keep, by rg, by rg, ?_, ?_, ?_, ?_, by omega⟩
    HL HN HLb HNb Hr K
  all_goals rg
  all_goals try simp (disch := decide) only [gpr32, e1, e, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals first
    | rw [hk2, sext32_le128 hka]
    | (apply BitVec.eq_of_toNat_eq; simp)

end SafeJIT.X86.Sep
