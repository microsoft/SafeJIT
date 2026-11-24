import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_muladd` and `__bn_mulpow` (`src/libc/bignum.c`) in the separation logic: they
keep the bignum (`bnAt`) well formed.
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false

/-- The bytes of `bnMuladd`, `0x408460`–`0x408526`. -/
def bnMuladdCode : List Byte :=
  [0x4c, 0x63, 0x8f, 0x00, 0x02, 0x00, 0x00, 0x89, 0xd0, 0x45, 0x85, 0xc9, 0x0f, 0x8e, 0x86, 0x00,
   0x00, 0x00, 0x4d, 0x63, 0xc1, 0x89, 0xf6, 0x48, 0x89, 0xfa, 0x4e, 0x8d, 0x14, 0x87, 0x66, 0x90,
   0x8b, 0x0a, 0x48, 0x83, 0xc2, 0x04, 0x48, 0x0f, 0xaf, 0xce, 0x48, 0x01, 0xc8, 0x89, 0x42, 0xfc,
   0x48, 0xc1, 0xe8, 0x20, 0x4c, 0x39, 0xd2, 0x75, 0xe7, 0x48, 0x85, 0xc0, 0x75, 0x3a, 0x41, 0x83,
   0xe9, 0x01, 0x49, 0x8d, 0x50, 0xfe, 0x49, 0x63, 0xc1, 0x45, 0x89, 0xc9, 0x4c, 0x29, 0xca, 0xeb,
   0x16, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x89, 0x87, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83,
   0xe8, 0x01, 0x48, 0x39, 0xd0, 0x74, 0x07, 0x8b, 0x0c, 0x87, 0x85, 0xc9, 0x74, 0xea, 0x31, 0xc0,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x41, 0x81, 0xf9, 0x80, 0x00, 0x00, 0x00, 0x74,
   0x3f, 0x41, 0x83, 0xc1, 0x01, 0x44, 0x89, 0x8f, 0x00, 0x02, 0x00, 0x00, 0x42, 0x89, 0x04, 0x87,
   0x4d, 0x63, 0xc1, 0xeb, 0xa9, 0x0f, 0x1f, 0x00, 0x48, 0x85, 0xc0, 0x74, 0xd1, 0x41, 0x8d, 0x41,
   0x01, 0x89, 0x87, 0x00, 0x02, 0x00, 0x00, 0x42, 0x89, 0x14, 0x8f, 0x83, 0xf8, 0x01, 0x75, 0xbe,
   0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xeb, 0x80, 0x66, 0x90,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3]

variable [G : EngineGS]

theorem bn_muladd_code : textCode ⊢ codeAt 0x408460#64 bnMuladdCode := textCode_code (by decide +kernel)

section muladd
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

/-- `__bn_muladd`'s postcondition: `a` stays a `bn`, and `rdi`, `r11` are kept (as `__bn_mulpow`,
compiled with interprocedural register allocation, relies on). -/
abbrev maQ (a : Addr) (Gr : Vector (BitVec 64) 16) (f' : Regs) : IP :=
  iprop(bnAt a ∗ ⌜(f' .GPR)[7]! = a ∧ (f' .GPR)[11]! = Gr[11]!⌝)

set_option maxHeartbeats 4000000 in
/-- `__bn_muladd`'s exits (`0x4084ce`, `0x408520`). -/
theorem ma_exit (hpr' : pm'.r = true) {f : Regs} {pc : Addr} (hpc : pc = 0x4084ce#64 ∨ pc = 0x408520#64)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp) (hcs : Keep Gr (f .GPR))
    {a : Addr} (h7 : (f .GPR)[7]! = a) (h11 : (f .GPR)[11]! = Gr[11]!) :
    ⊢ codeAt 0x408460#64 bnMuladdCode -∗ bnAt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (maQ a Gr) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  subst h4
  iintro #Hc HP Hr K
  rcases hpc with rfl | rfl <;>
  · xstep Hc
    xret
    iapply K $$ %f %(by xret_k) [HP] Hr
    isplitl [HP]; · iexact HP
    ipureintro; exact ⟨by rg; exact h7, by rg; exact h11⟩

set_option maxHeartbeats 4000000 in
/-- `__bn_muladd`'s trim loop (`0x4084c7`), at limb `j`: drop zero top limbs. -/
theorem ma_trim (hpr' : pm'.r = true) {a : Addr} (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    ⊢ codeAt 0x408460#64 bnMuladdCode -∗
      ∀ f j, ⌜Cfg f ∧ f .RIP = 0x4084c7#64 ∧ (f .GPR)[7]! = a ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧
          (f .GPR)[0]! = BitVec.ofNat 64 j ∧ (f .GPR)[2]! = 0xffffffffffffffff#64 ∧ j < 128 ∧
          (f .GPR)[11]! = Gr[11]!⌝ -∗
        limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
        retK E Φ sp ra dq' pm' Gr (maQ a Gr) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %j %⟨hcfg, hrip, h7, h4, hcs, h0, h2, hj, h11⟩ HL ⟨%k, %hk, HN⟩ Hr K
  generalize hG : f .GPR = G0 at *
  subst h7 h4
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[0]! <<< 2#2) (4 * j) 4 (by omega)
    (by rw [h0, shl2_ofNat (by omega)]) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_self] at hrip
  by_cases hw : w = 0
  · subst hw
    simp at hrip
    have e := hgpr
    have hv : (gpr32 f 0).toNat ≤ 128 := by
      simp (disch := decide) only [gpr32, hgpr, e, vector_set!_getElem!_ne, h0]
      simp [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]; omega
    rw [ptsN_eq_bytes] at *
    xstep Hc with HN writes (bytesOf 4 (gpr32 f 0))
    wstore 4
    xstep Hc; xstep Hc; xstep Hc
    ihave HN : cnt (G0[7]!) $$ [HN]
    · iexists _; isplitr; · ipureintro; exact hv
      rw [ptsN_eq_bytes]; iexact HN
    rw [h0, h2] at hrip
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at hrip
      iapply (ma_exit hpr' (Or.inl rfl) hcfg hrip (by rg) (by keep) (by rg) (by rg; exact h11)) $$ Hc [HL HN] Hr K
      iapply (bn_pack' ha) $$ HL HN
    · have hc : (BitVec.ofNat 64 j - 1#64 - 0xffffffffffffffff#64 == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply BitVec.toNat_ne.mpr _ h
        simp; omega
      simp only [hc] at hrip; simp at hrip
      have h0' : (f .GPR)[0]! = BitVec.ofNat 64 (j - 1) := by
        rg; rw [h0]; apply BitVec.eq_of_toNat_eq; simp; omega
      have h2' : (f .GPR)[2]! = 0xffffffffffffffff#64 := by rg; exact h2
      iapply IH $$ %f %(j - 1) %⟨hcfg, hrip, by rg, by rg, by keep, h0', h2', by omega, by rg; exact h11⟩ HL HN Hr K
  · have : (w == 0#32) = false := by simpa using hw
    simp [this] at hrip
    iapply (ma_exit hpr' (Or.inl rfl) hcfg hrip (by rg) (by keep) (by rg) (by rg; exact h11)) $$ Hc [HL HN] Hr K
    iapply (bn_pack' ha) $$ HL; iexists k; isplitr; · ipureintro; exact hk
    iexact HN

set_option maxHeartbeats 4000000 in
/-- `__bn_muladd` at `0x40849e`, with `m` limbs: set up the trim loop. -/
theorem ma_tail (hpr' : pm'.r = true) {a : Addr} (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64)
    {f : Regs} {m : Nat} (hcfg : Cfg f) (hrip : f .RIP = 0x40849e#64) (h7 : (f .GPR)[7]! = a)
    (h4 : (f .GPR)[4]! = sp) (hcs : Keep Gr (f .GPR)) (h9 : (f .GPR)[9]! = BitVec.ofNat 64 m)
    (h8 : (f .GPR)[8]! = BitVec.ofNat 64 m) (hm : 1 ≤ m) (hm' : m ≤ 128) (h11 : (f .GPR)[11]! = Gr[11]!) :
    ⊢ codeAt 0x408460#64 bnMuladdCode -∗ limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
        retK E Φ sp ra dq' pm' Gr (maQ a Gr) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN Hr K
  generalize hG : f .GPR = G0 at *
  obtain ⟨x, hx1, hx2, hxm⟩ : ∃ x : BitVec 32, 1#32 ≤ x ∧ x ≤ 128#32 ∧ BitVec.ofNat 64 m = x.setWidth 64 :=
    ⟨BitVec.ofNat 32 m, by rw [BitVec.le_def]; simp; omega, by rw [BitVec.le_def]; simp; omega,
      by apply BitVec.eq_of_toNat_eq; simp; omega⟩
  have hm1 : BitVec.ofNat 64 (m - 1) = x.setWidth 64 - 1#64 := by
    rw [← hxm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m - 1 < 2 ^ 64 by omega)]; omega
  rw [hxm] at h8 h9
  have e0 := hG
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc; xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e0, e1, e2, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
  have h0' : (f .GPR)[0]! = BitVec.ofNat 64 (m - 1) := by
    rg; rw [hm1, h9]; bv_decide
  have h2' : (f .GPR)[2]! = 0xffffffffffffffff#64 := by
    rg; rw [h8, h9]; bv_decide
  iapply (ma_trim hpr' ha) $$ Hc %f %(m - 1) %⟨hcfg, hrip, by rg; exact h7, by rg; exact h4, by keep, h0', h2', by omega, by rg; exact h11⟩
    HL HN Hr K

end muladd
end SafeJIT.X86.Sep
