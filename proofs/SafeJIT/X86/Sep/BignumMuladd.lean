import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumMul

/-!
`__bn_muladd`'s main loop and spec (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false

variable [G : EngineGS]

section muladd
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

theorem off_step (a : Addr) {i n : Nat} (h : i < n) (hn : n ≤ 128) :
    (a + BitVec.ofNat 64 (4 * i) + 4#64 - (a + BitVec.ofNat 64 (4 * n)) == 0) = decide (i + 1 = n) := by
  by_cases hin : i + 1 = n
  · subst hin; simp; bv_omega
  · simp [hin]; bv_omega

set_option maxHeartbeats 4000000 in
/-- `__bn_muladd`'s main loop (`0x408480`), at limb `i` of `n`. -/
theorem ma_loop (hpr' : pm'.r = true) {a : Addr} (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64)
    {n : Nat} (hn : n ≤ 128) :
    ⊢ codeAt 0x408460#64 bnMuladdCode -∗
      ∀ f i, ⌜Cfg f ∧ f .RIP = 0x408480#64 ∧ (f .GPR)[7]! = a ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧
          (f .GPR)[2]! = a + BitVec.ofNat 64 (4 * i) ∧ (f .GPR)[10]! = a + BitVec.ofNat 64 (4 * n) ∧
          (f .GPR)[8]! = BitVec.ofNat 64 n ∧ (f .GPR)[9]! = BitVec.ofNat 64 n ∧ i < n ∧
          (f .GPR)[11]! = Gr[11]!⌝ -∗
        limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
        retK E Φ sp ra dq' pm' Gr (maQ a Gr) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %i %⟨hcfg, hrip, h7, h4, hcs, h2, h10, h8, h9, hi, h11⟩ HL HN Hr K
  generalize hG : f .GPR = G0 at *
  subst h7 h4
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[2]!) (4 * i) 4 (by omega) h2 $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc; xstep Hc
  ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := G0[2]! + 4#64 + 0xfffffffffffffffc#64) (4 * i) 4 (by omega)
    (by rw [← h2]; bv_decide) $$ HL
  rw [ptsN_eq_bytes 4 _ w']
  xstep Hc with H0 writes (bytesOf 4 (gpr32 f 0))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc; xstep Hc
  rw [h2, h10, off_step _ hi hn] at hrip
  by_cases hin : i + 1 = n
  · simp [hin] at hrip
    xstep Hc; xstep Hc
    split at hrip
    · have e := hgpr
      xstep Hc; xstep Hc
      simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, h9] at hrip
      by_cases hn8 : n = 128
      · subst hn8
        simp at hrip
        iapply (ma_exit hpr' (Or.inr rfl) hcfg hrip (by rg) (by keep) (by rg) (by rg; exact h11)) $$ Hc [HL HN] Hr K
        iapply (bn_pack' ha) $$ HL HN
      · have hc : (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 128#32 == 0) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
        simp only [hc] at hrip; simp at hrip
        have e := hgpr
        xstep Hc
        have hv : (gpr32 f 9).toNat ≤ 128 := by
          simp (disch := decide) only [gpr32, hgpr, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h9]
          simp [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
          omega
        icases HN with ⟨%k, %hk, HN⟩
        rw [ptsN_eq_bytes] at *
        xstep Hc with HN writes (bytesOf 4 (gpr32 f 9))
        wstore 4
        ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[8]! <<< 2#2) (4 * n) 4 (by omega)
          (by rw [h8, shl2_ofNat (by omega)]) $$ HL
        rw [ptsN_eq_bytes 4 _ w']
        xstep Hc with H0 writes (bytesOf 4 (gpr32 f 0))
        wstore 4
        ihave HL := HW $$ %_ [H0]
        · rw [ptsN_eq_bytes]; iexact H0
        have e2 := hgpr
        xstep Hc; xstep Hc
        have hx : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) + 1#32) = BitVec.ofNat 64 (n + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show n + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega)]
        have hy : BitVec.ofNat 64 (n + 1) < 128#64 ∨ BitVec.ofNat 64 (n + 1) = 128#64 := by
          rw [BitVec.lt_def]; by_cases h : n + 1 = 128
          · right; rw [h]
          · left; simp [Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega)]; omega
        have hse : ∀ y : BitVec 64, (y < 128#64 ∨ y = 128#64) → BitVec.signExtend 64 (BitVec.setWidth 32 y) = y := by
          intro y; bv_decide
        have h9' : (f .GPR)[9]! = BitVec.ofNat 64 (n + 1) := by
          rg; simp (disch := decide) only [gpr32, e, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self, h9]
          exact hx
        have h8' : (f .GPR)[8]! = BitVec.ofNat 64 (n + 1) := by
          rg; simp (disch := decide) only [gpr32, e, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self, h9]
          rw [hx]; exact hse _ hy
        ihave HN : cnt (G0[7]!) $$ [HN]
        · iexists _; isplitr; · ipureintro; exact hv
          rw [ptsN_eq_bytes]; iexact HN
        iapply (ma_tail hpr' ha (m := n + 1) hcfg hrip (by rg) (by rg) (by keep) h9' h8' (by omega) (by omega) (by rg; exact h11))
          $$ Hc HL HN Hr K
    · iapply (ma_tail hpr' ha (m := n) hcfg hrip (by rg) (by rg) (by keep) (by rg; exact h9) (by rg; exact h8)
        (by omega) hn (by rg; exact h11)) $$ Hc HL HN Hr K
  · simp [hin] at hrip
    have h2' : (f .GPR)[2]! = G0[7]! + BitVec.ofNat 64 (4 * (i + 1)) := by
      rg; rw [h2]; bv_omega
    iapply IH $$ %f %(i + 1) %⟨hcfg, hrip, by rg, by rg, by keep, h2', by rg; exact h10, by rg; exact h8,
      by rg; exact h9, by omega, by rg; exact h11⟩ HL HN Hr K

end muladd

theorem ma_jle {k : BitVec 32} (hk : k ≤ 128#32) :
    (BitVec.ofBool (k == 0) = 1#1 ∨ BitVec.ofBool k.msb ≠ 0) ↔ k = 0 := by bv_decide

set_option maxHeartbeats 4000000 in
spec_holds bn_muladd_spec := by
  replace hrip : f .RIP = 0x408460#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hr K
  ihave #Hc := bn_muladd_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes]
  xstep Hc with HN (v := k)
  wload 4
  rw [sext32_le128 hk] at hgpr
  have e := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc; xstep Hc
  have hk32 : BitVec.setWidth 32 (BitVec.ofNat 64 k.toNat) = k := by
    apply BitVec.eq_of_toNat_eq; simp
  simp (disch := decide) only [gpr32, e2, vector_set!_getElem!_ne, vector_set!_getElem!_self, hk32] at hrip
  have hk' : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using hk
  have hc := ma_jle hk'
  by_cases hk0 : k = 0
  · rw [if_pos (hc.mpr hk0)] at hrip
    have hkn : k.toNat = 0 := by simp [hk0]
    rw [hkn] at hgpr
    have e := hgpr
    xstep Hc; xstep Hc
    ihave HN : cnt (Gr[7]!) $$ [HN]
    · iexists k; isplitr; · ipureintro; exact hk
      rw [ptsN_eq_bytes]; iexact HN
    split at hrip
    · iapply (ma_exit hpr' (Or.inl rfl) hcfg hrip (by rg) (by keep) (by rg) (by rg)) $$ Hc [HL HN] Hr K
      iapply (bn_pack' ha) $$ HL HN
    · xstep Hc
      have hv : (gpr32 f 0).toNat ≤ 128 := by
        simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        decide
      icases HN with ⟨%k', %hk', HN⟩
      rw [ptsN_eq_bytes] at *
      xstep Hc with HN writes (bytesOf 4 (gpr32 f 0))
      wstore 4
      ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := Gr[7]! + 0#64 <<< 2#2) 0 4 (by omega) (by simp) $$ HL
      rw [ptsN_eq_bytes 4 _ w']
      xstep Hc with H0 writes (bytesOf 4 (gpr32 f 2))
      wstore 4
      ihave HL := HW $$ %_ [H0]
      · rw [ptsN_eq_bytes]; iexact H0
      have e := hgpr
      xstep Hc; xstep Hc
      simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
      simp at hrip
      xstep Hc; xstep Hc; xstep Hc
      ihave HN : cnt (Gr[7]!) $$ [HN]
      · iexists _; isplitr; · ipureintro; exact hv
        rw [ptsN_eq_bytes]; iexact HN
      iapply (ma_tail hpr' ha (m := 1) hcfg hrip (by rg) (by rg) (by keep) (by rg) (by rg) (by omega)
        (by omega) (by rg)) $$ Hc HL HN Hr K
  · rw [if_neg (fun h => hk0 (hc.mp h))] at hrip
    have e := hgpr
    xstep Hc
    have e3 := hgpr
    xstep Hc
    have e4 := hgpr
    xstep Hc
    have e5 := hgpr
    xstep Hc; xstep Hc
    simp (disch := decide) only [gpr32, e, e2, e3, e4, e5, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, hk32, sext32_le128 hk] at hgpr
    have hn : k.toNat ≤ 128 := hk
    ihave HN : cnt (Gr[7]!) $$ [HN]
    · iexists k; isplitr; · ipureintro; exact hk
      rw [ptsN_eq_bytes]; iexact HN
    have h2 : (f .GPR)[2]! = Gr[7]! + BitVec.ofNat 64 (4 * 0) := by rg; simp
    have h10 : (f .GPR)[10]! = Gr[7]! + BitVec.ofNat 64 (4 * k.toNat) := by
      rg; rw [shl2_ofNat (by omega)]
    have hkpos : 0 < k.toNat := by
      rcases Nat.eq_zero_or_pos k.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hk0
      · exact h
    have hcs' : Keep Gr (f .GPR) := by keep
    iapply (ma_loop hpr' ha hn) $$ Hc %f %0 %⟨hcfg, hrip, by rg, by rg, hcs', h2, h10, by rg, by rg, hkpos, by rg⟩
      HL HN Hr K
end SafeJIT.X86.Sep
