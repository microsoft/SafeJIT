import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_bitlen` and `__bn_cmp` (`src/libc/bignum.c`): they only read their bignums.
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_bitlen`, `0x4088d0`–`0x408906`. -/
def bnBitlenCode : List Byte :=
  [0x8b, 0x97, 0x00, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x85, 0xd2, 0x74, 0x29, 0x8d, 0x42, 0xff, 0x31,
   0xc9, 0x48, 0x63, 0xd0, 0x8b, 0x34, 0x97, 0x85, 0xf6, 0x74, 0x15, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x83, 0xc1, 0x01, 0x83, 0xf9, 0x20, 0x74, 0x08, 0x89, 0xf2, 0xd3, 0xea, 0x85, 0xd2, 0x75, 0xf0,
   0xc1, 0xe0, 0x05, 0x01, 0xc8, 0xc3]

/-- The bytes of `__bn_cmp`, `0x4087f0`–`0x408843`. -/
def bnCmpCode : List Byte :=
  [0x8b, 0x87, 0x00, 0x02, 0x00, 0x00, 0x3b, 0x86, 0x00, 0x02, 0x00, 0x00, 0x74, 0x12, 0x0f, 0x9d,
   0xc0, 0x0f, 0xb6, 0xc0, 0x8d, 0x44, 0x00, 0xff, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x83, 0xe8, 0x01, 0x78, 0x2b, 0x48, 0x98, 0xeb, 0x0f, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xe8, 0x01, 0x85, 0xc0, 0x78, 0x18, 0x8b, 0x14, 0x86, 0x39, 0x14, 0x87, 0x74, 0xf0,
   0x19, 0xc0, 0x83, 0xc8, 0x01, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xc0, 0xc3]

variable [G : EngineGS]

theorem bn_cmp_code : textCode ⊢ codeAt 0x4087f0#64 bnCmpCode := textCode_code (by decide +kernel)

theorem bn_bitlen_code : textCode ⊢ codeAt 0x4088d0#64 bnBitlenCode := textCode_code (by decide +kernel)

section bitlen
variable {E : CoPset} {Φ : Byte → IP} {sp ra a : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `__bn_bitlen`'s exit (`0x408900`). -/
theorem bl_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408900#64)
    (h4 : (f .GPR)[4]! = sp) (hcs : Keep Gr (f .GPR)) :
    ⊢ codeAt 0x4088d0#64 bnBitlenCode -∗ bnAt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HB Hr K
  generalize hG : f .GPR = G0 at *
  subst h4
  xstep Hc; xstep Hc
  xret
  iapply K $$ %f %(by xret_k) HB Hr

set_option maxHeartbeats 4000000 in
/-- `__bn_bitlen`'s bit loop (`0x4088f0`). -/
theorem bl_loop (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4088d0#64 bnBitlenCode -∗
      ∀ f, ⌜Cfg f ∧ f .RIP = 0x4088f0#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR)⌝ -∗
      bnAt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %⟨hcfg, hrip, h4, hcs⟩ HB Hr K
  generalize hG : f .GPR = G0 at *
  subst h4
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (bl_exit hpr' hcfg hrip (by rg) (by keep)) $$ Hc HB Hr K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply IH $$ %f %⟨hcfg, hrip, by rg, by keep⟩ HB Hr K
  · iapply (bl_exit hpr' hcfg hrip (by rg) (by keep)) $$ Hc HB Hr K

end bitlen

theorem bl_idx {k : BitVec 32} (hk : k.toNat ≤ 128) (hk0 : ¬k = 0) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 k + 18446744073709551615#64)))) = BitVec.ofNat 64 (k.toNat - 1) := by
  have hk' : k ≤ 128#32 := by bv_omega
  have : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 k + 18446744073709551615#64)))) = BitVec.setWidth 64 (k - 1) := by bv_decide
  rw [this]; bv_omega

set_option maxHeartbeats 4000000 in
spec_holds bn_bitlen_spec := by
  replace hrip : f .RIP = 0x4088d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hr K
  ihave #Hc := bn_bitlen_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes]
  xstep Hc with HN (v := k)
  wload 4
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  by_cases hk0 : k = 0
  · subst hk0
    simp at hrip
    xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack ha hk) $$ HL HN
  have hc : (BitVec.setWidth 32 (BitVec.setWidth 64 k) == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hc] at hrip; simp at hrip
  xstep Hc; xstep Hc
  have e1 := hgpr
  xstep Hc
  have h2 : (f .GPR)[2]! = BitVec.ofNat 64 (k.toNat - 1) := by
    rg; simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact bl_idx hk hk0
  have e := hgpr
  generalize hG0 : f .GPR = G0 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[2]! <<< 2#2) (4 * (k.toNat - 1)) 4 (by omega)
    (by rw [h2, shl2_ofNat (by omega), e]; simp (disch := decide) only [vector_set!_getElem!_ne]) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  ihave HB := bn_pack ha hk $$ HL HN
  have hcs : Keep Gr (f .GPR) := by keep; rw [e]; repeat (first | refine keep_set _ ?_ | exact hcs | exact keep_refl _)
  have h4 : (f .GPR)[4]! = Gr[4]! := by rg; rw [e]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e e1 h2
  generalize hG1 : f .GPR = G1 at *
  xstep Hc; xstep Hc
  split at hrip
  · iapply (bl_exit hpr' hcfg hrip (by rw [hgpr]; exact h4) (by keep)) $$ Hc HB Hr K
  · xstep Hc
    iapply (bl_loop hpr') $$ Hc %f %⟨hcfg, hrip, by rw [hgpr]; exact h4, by keep⟩ HB Hr K

theorem cm_js {i : Nat} (hi : i < 128) :
    BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 i - 1#64)).msb = 1#1 ↔ i = 0 := by
  have key : ∀ x : BitVec 64, x < 128#64 → (BitVec.ofBool (BitVec.setWidth 32 (x - 1#64)).msb = 1#1 ↔ x = 0) := by
    intro x; bv_decide
  rw [key _ (by bv_omega)]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

theorem cm_pos {k : BitVec 32} (hk : k.toNat ≤ 128) (hk0 : ¬k = 0) :
    ¬BitVec.ofBool (BitVec.setWidth 32 (BitVec.setWidth 64 k) - 1#32).msb = 1#1 := by
  have hk' : k ≤ 128#32 := by bv_omega
  bv_decide

theorem cm_idx {k : BitVec 32} (hk : k.toNat ≤ 128) (hk0 : ¬k = 0) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 k) - 1#32))) =
      BitVec.ofNat 64 (k.toNat - 1) := by
  have hk' : k ≤ 128#32 := by bv_omega
  have : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 k) - 1#32))) =
      BitVec.setWidth 64 (k - 1) := by bv_decide
  rw [this]; bv_omega

section cmp
variable {E : CoPset} {Φ : Byte → IP} {sp ra a b : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `__bn_cmp`'s limb loop (`0x408828`), at limb `i`. -/
theorem cm_loop (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4087f0#64 bnCmpCode -∗
      ∀ f i, ⌜Cfg f ∧ f .RIP = 0x408828#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[7]! = a ∧
          (f .GPR)[6]! = b ∧ (f .GPR)[0]! = BitVec.ofNat 64 i ∧ i < 128⌝ -∗
      bnAt a -∗ bnAt b -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ bnAt b)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %i %⟨hcfg, hrip, h4, hcs, h7, h6, h0, hi⟩ ⟨%ha, HLa, HNa⟩ ⟨%hb, HLb, HNb⟩ Hr K
  generalize hG : f .GPR = G0 at *
  subst h4 h7 h6
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[6]! + G0[0]! <<< 2#2) (4 * i) 4 (by omega)
    (by rw [h0, shl2_ofNat (by omega)]) $$ HLb
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HLb := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[0]! <<< 2#2) (4 * i) 4 (by omega)
    (by rw [h0, shl2_ofNat (by omega)]) $$ HLa
  rw [ptsN_eq_bytes 4 _ w']
  xstep Hc with H0 (v := w')
  wload 4
  ihave HLa := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  ihave HB : bnAt G0[7]! ∗ bnAt G0[6]! $$ [HLa HNa HLb HNb]
  · isplitl [HLa HNa]
    · iapply (bn_pack' ha) $$ HLa HNa
    · iapply (bn_pack' hb) $$ HLb HNb
  xstep Hc
  split at hrip
  · have e := hgpr
    xstep Hc
    have e2 := hgpr
    xstep Hc; xstep Hc
    simp (disch := decide) only [gpr32, e2, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0] at hrip
    by_cases hi0 : i = 0
    · rw [if_pos ((cm_js hi).2 hi0)] at hrip
      xstep Hc; xret
      iapply K $$ %f %(by xret_k) HB Hr
    · rw [if_neg (fun h => hi0 ((cm_js hi).1 h))] at hrip
      icases HB with ⟨HA, HB⟩
      iapply IH $$ %f %(i - 1) %⟨hcfg, hrip, by rg, by keep, by rg, by rg, by rg; rw [h0]; bv_omega, by omega⟩ HA HB Hr K
  · xstep Hc; xstep Hc; xret
    iapply K $$ %f %(by xret_k) HB Hr

end cmp

set_option maxHeartbeats 4000000 in
spec_holds bn_cmp_spec := by
  replace hrip : f .RIP = 0x4087f0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HLa, ⟨%ka, %hka, HNa⟩⟩ ⟨%hb, HLb, ⟨%kb, %hkb, HNb⟩⟩ Hr K
  ihave #Hc := bn_cmp_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes 4 (Gr[7]! + 512) ka, ptsN_eq_bytes 4 (Gr[6]! + 512) kb]
  xstep Hc with HNa (v := ka)
  wload 4
  xstep Hc with HNb (v := kb)
  wload 4
  ihave HA := bn_pack ha hka $$ HLa HNa
  ihave HB := bn_pack hb hkb $$ HLb HNb
  xstep Hc
  split at hrip
  · have e := hgpr
    xstep Hc
    have e2 := hgpr
    xstep Hc
    simp (disch := decide) only [gpr32, e2, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
    by_cases hk0 : ka = 0
    · subst hk0
      rw [if_pos (by decide)] at hrip
      xstep Hc; xret
      iapply K $$ %f %(by xret_k) [HA HB] Hr
      isplitl [HA]; · iexact HA
      iexact HB
    rw [if_neg (cm_pos hka hk0)] at hrip
    have e3 := hgpr
    xstep Hc; xstep Hc
    iapply (cm_loop hpr') $$ Hc %f %(ka.toNat - 1) %⟨hcfg, hrip, by rg, by keep, by rg, by rg,
      by rg; simp (disch := decide) only [gpr32, e3, e, vector_set!_getElem!_self]; exact cm_idx hka hk0,
      by omega⟩ HA HB Hr K
  · xstep Hc; xstep Hc; xstep Hc; xret
    iapply K $$ %f %(by xret_k) [HA HB] Hr
    isplitl [HA]; · iexact HA
    iexact HB

end SafeJIT.X86.Sep
