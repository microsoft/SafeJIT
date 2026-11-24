import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_shr1` (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_shr1`, `0x408710`–`0x408760`. -/
def bnShr1Code : List Byte :=
  [0x4c, 0x63, 0x87, 0x00, 0x02, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc6, 0x45,
   0x85, 0xc0, 0x7f, 0x07, 0xc3, 0x0f, 0x1f, 0x00, 0x48, 0x89, 0xd0, 0x31, 0xc9, 0x39, 0xc6, 0x7e,
   0x06, 0x8b, 0x0c, 0x87, 0xc1, 0xe1, 0x1f, 0x8b, 0x54, 0x87, 0xfc, 0xd1, 0xea, 0x09, 0xca, 0x89,
   0x54, 0x87, 0xfc, 0x48, 0x8d, 0x50, 0x01, 0x4c, 0x39, 0xc0, 0x75, 0xdc, 0x83, 0xee, 0x01, 0x48,
   0x63, 0xc6, 0x8b, 0x04, 0x87, 0x85, 0xc0, 0x75, 0x06, 0x89, 0xb7, 0x00, 0x02, 0x00, 0x00, 0xc3]

variable [G : EngineGS]

theorem bn_shr1_code : textCode ⊢ codeAt 0x408710#64 bnShr1Code := textCode_code (by decide +kernel)

theorem sx_pred {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 128) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 1#32))) =
      BitVec.ofNat 64 (n - 1) := by
  have key : ∀ x : BitVec 64, x ≤ 128#64 → x ≠ 0 →
      BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x - 1#32))) = x - 1 := by
    intro x; bv_decide
  rw [key _ (by bv_omega) (by bv_omega)]; bv_omega

theorem sr_jle {x y : BitVec 64} (hx : x ≤ 128#64) (hy : y ≤ x) :
    (BitVec.ofBool (BitVec.setWidth 32 x - BitVec.setWidth 32 y == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.setWidth 32 x - BitVec.setWidth 32 y).msb ≠
        BitVec.ofBool ((BitVec.setWidth 32 x).ssubOverflow (BitVec.setWidth 32 y))) ↔ x = y := by
  bv_decide

theorem sr_jg {k : BitVec 32} (hk : k.toNat ≤ 128) (hk0 : ¬k.toNat = 0) :
    BitVec.ofBool (k == 0) = 0#1 ∧ BitVec.ofBool k.msb = 0 := by
  have : k ≤ 128#32 := by bv_omega
  have : k ≠ 0 := by intro h; subst h; exact hk0 rfl
  constructor <;> bv_decide

section shr1
variable {E : CoPset} {Φ : Byte → IP} {sp ra a : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `__bn_shr1`'s exit (`0x40874c`): trim the top limb. -/
theorem sr_exit (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {n : Nat}
    (hn : 1 ≤ n) (hn' : n ≤ 128) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40874c#64)
    (h4 : (f .GPR)[4]! = sp) (hcs : Keep Gr (f .GPR)) (h7 : (f .GPR)[7]! = a)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) :
    ⊢ codeAt 0x408710#64 bnShr1Code -∗ limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have h0 : (f .GPR)[0]! = BitVec.ofNat 64 (n - 1) := by
    rg; simp (disch := decide) only [gpr32, e1, hG, vector_set!_getElem!_self, h6]; exact sx_pred hn hn'
  have h6' : BitVec.setWidth 32 (f .GPR)[6]! = BitVec.ofNat 32 (n - 1) := by
    simp (disch := decide) only [gpr32, hgpr, e1, hG, vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show n - 1 < 2 ^ 32 by omega)]
    omega
  have hcs1 : Keep Gr (f .GPR) := by keep
  have h4' : (f .GPR)[4]! = sp := by rg; exact h4
  have h7' : (f .GPR)[7]! = a := by rg; exact h7
  clear hcs e1 h4 h7
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[7]! + G1[0]! <<< 2#2) (4 * (n - 1)) 4 (by omega)
    (by rw [h0, shl2_ofNat (by omega), h7']) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  have hcs := hcs1
  subst h4' h7'
  xstep Hc; xstep Hc
  split at hrip
  · xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack' ha) $$ HL HN
  · icases HN with ⟨%k, %hk, HN⟩
    have hv : (gpr32 f 6).toNat ≤ 128 := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6']
      simp; omega
    rw [ptsN_eq_bytes 4 _ k]
    xstep Hc with HN writes (bytesOf 4 (gpr32 f 6))
    wstore 4
    xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack ha hv) $$ HL HN

set_option maxHeartbeats 4000000 in
/-- `__bn_shr1`'s loop body (`0x408737`), shifting limb `i - 1`. -/
theorem sr_body (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {n : Nat}
    (hn' : n ≤ 128) :
    ⊢ codeAt 0x408710#64 bnShr1Code -∗
      ∀ f i, ⌜Cfg f ∧ f .RIP = 0x408737#64 ∧ (f .GPR)[4]! = sp ∧ Keep Gr (f .GPR) ∧ (f .GPR)[7]! = a ∧
          (f .GPR)[0]! = BitVec.ofNat 64 i ∧ (f .GPR)[8]! = BitVec.ofNat 64 n ∧
          (f .GPR)[6]! = BitVec.ofNat 64 n ∧ 1 ≤ i ∧ i ≤ n⌝ -∗
      limbs a -∗ cnt a -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => bnAt a) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %i %⟨hcfg, hrip, h4, hcs, h7, h0, h8, h6, hi1, hin⟩ HL HN Hr K
  generalize hG : f .GPR = G0 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[0]! <<< 2#2 + 0xfffffffffffffffc#64) (4 * (i - 1)) 4
    (by omega) (by rw [h0, shl2_ofNat (by omega), h7]; bv_omega) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  xstep Hc; xstep Hc
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  ihave ⟨⟨%w', H0⟩, HW⟩ := limbs_word (b := G0[7]! + G0[0]! <<< 2#2 + 0xfffffffffffffffc#64) (4 * (i - 1)) 4
    (by omega) (by rw [h0, shl2_ofNat (by omega), h7]; bv_omega) $$ HL
  rw [ptsN_eq_bytes 4 _ w']
  xstep Hc with H0 writes (bytesOf 4 (gpr32 f 2))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, h8] at hrip
  by_cases hie : i = n
  · subst hie
    simp at hrip
    iapply (sr_exit hpr' ha hi1 hn' hcfg hrip (by rg; exact h4) (by keep) (by rg; exact h7) (by rg; exact h6))
      $$ Hc HL HN Hr K
  have hc : (BitVec.ofNat 64 i - BitVec.ofNat 64 n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [hc, if_pos (by decide)] at hrip
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e3, e2, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0, h6] at hrip
  have hj := sr_jle (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 i + 1#64) (by bv_omega) (by bv_omega)
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 1) := by rg; rw [h0]; bv_omega
  have g4 : (f .GPR)[4]! = sp := by rg; exact h4
  have g7 : (f .GPR)[7]! = a := by rg; exact h7
  have g8 : (f .GPR)[8]! = BitVec.ofNat 64 n := by rg; exact h8
  have g6 : (f .GPR)[6]! = BitVec.ofNat 64 n := by rg; exact h6
  have gcs : Keep Gr (f .GPR) := by keep
  have hl' : BitVec.ofNat 64 n = BitVec.ofNat 64 i + 1#64 ↔ i + 1 = n := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this
      omega
    · intro h; subst h; bv_omega
  split at hrip
  · rename_i h
    have hl := hl'.1 (hj.1 h)
    iapply IH $$ %f %(i + 1) %⟨hcfg, hrip, g4, gcs, g7, g0, g8, g6, by omega, by omega⟩ HL HN Hr K
  rename_i h
  have hl : ¬i + 1 = n := fun h' => h (hj.2 (hl'.2 h'))
  clear e e2 e3 hcs h0 h4 h6 h7 h8
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[7]! + G1[0]! <<< 2#2) (4 * (i + 1)) 4
    (by omega) (by rw [g0, shl2_ofNat (by omega), g7]) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  have hcs := gcs
  xstep Hc
  iapply IH $$ %f %(i + 1) %⟨hcfg, hrip, by rg; exact g4, by keep, by rg; exact g7, by rg; exact g0,
    by rg; exact g8, by rg; exact g6, by omega, by omega⟩ HL HN Hr K

end shr1

set_option maxHeartbeats 4000000 in
spec_holds bn_shr1_spec := by
  replace hrip : f .RIP = 0x408710#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hr K
  ihave #Hc := bn_shr1_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes]
  xstep Hc with HN (v := k)
  wload 4
  rw [sext32_le128 hk] at hgpr
  ihave HN : cnt Gr[7]! $$ [HN]
  · iexists k; isplitr; · ipureintro; exact hk
    rw [ptsN_eq_bytes]; iexact HN
  xstep Hc; xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  have hn : k.toNat < 2 ^ 32 := by omega
  by_cases hk0 : k.toNat = 0
  · rw [hk0, if_neg (by decide)] at hrip
    xret
    iapply K $$ %f %(by xret_k) [HL HN] Hr
    iapply (bn_pack' ha) $$ HL HN
  have hsw : BitVec.setWidth 32 (BitVec.ofNat 64 k.toNat) = k := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show k.toNat < 2 ^ 64 by omega)]
  rw [hsw, if_pos (sr_jg hk hk0)] at hrip
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e2, e1, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  have hj := sr_jle (x := BitVec.ofNat 64 k.toNat) (y := 1#64) (by bv_omega) (by bv_omega)
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 1 := by rg
  have g4 : (f .GPR)[4]! = Gr[4]! := by rg
  have g7 : (f .GPR)[7]! = Gr[7]! := by rg
  have g8 : (f .GPR)[8]! = BitVec.ofNat 64 k.toNat := by rg
  have g6 : (f .GPR)[6]! = BitVec.ofNat 64 k.toNat := by rg
  have gcs : Keep Gr (f .GPR) := by keep
  split at hrip
  · iapply (sr_body hpr' ha hk) $$ Hc %f %1 %⟨hcfg, hrip, g4, gcs, g7, g0, g8, g6, le_refl _, by omega⟩ HL HN Hr K
  rename_i h
  have hl : 1 < k.toNat := by
    rcases Nat.lt_or_ge 1 k.toNat with h' | h'
    · exact h'
    exfalso; apply h; apply hj.2; rw [show k.toNat = 1 by omega]
  clear e e1 e2 hcs
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[7]! + G1[0]! <<< 2#2) 4 4
    (by omega) (by rw [g0, g7]; rfl) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 (v := w)
  wload 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  have hcs := gcs
  xstep Hc
  iapply (sr_body hpr' ha hk) $$ Hc %f %1 %⟨hcfg, hrip, by rg; exact g4, by keep, by rg; exact g7, by rg; exact g0,
    by rg; exact g8, by rg; exact g6, le_refl _, by omega⟩ HL HN Hr K

end SafeJIT.X86.Sep
