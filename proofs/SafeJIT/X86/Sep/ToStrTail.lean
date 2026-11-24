import SafeJIT.X86.Sep.ToStrCode

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! The tail of `to_string` (`0x4065b1`): the string in the output buffer becomes a string object. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem tsPut_len {ds : List Byte} {off n : Nat} {w : BitVec (8 * n)} :
    (tsPut ds off n w).length = min off ds.length + n + (ds.length - (off + n)) := by
  simp [tsPut, bytesOf_length]; omega

omit G in
theorem ts_can_at {a x : Addr} {ds : List Byte} {off : Nat}
    (huser : ∀ i, i < ds.length → UserAddr (a + BitVec.ofNat 64 i)) (h : off < ds.length)
    (e : x = a + BitVec.ofNat 64 off) : Canonical x :=
  e ▸ (huser off h).canonical

omit G in
theorem ts_writes_at' {μ : Mem} {a x : Addr} {len off n : Nat} (hn : off + n ≤ len) (hl : len < 2 ^ 64)
    (e : x = a + BitVec.ofNat 64 off) (w : BitVec (8 * n)) : Writes a len μ (μ.store x n w) :=
  e ▸ ts_writes_at hn hl w

omit G in
theorem Holds.tsPut' {μ : Mem} {a x : Addr} {p : Perm} {ds : List Byte} (h : Holds μ a p ds)
    (hw : ds.length < 2 ^ 64) {off n : Nat} (hn : off + n ≤ ds.length)
    (e : x = a + BitVec.ofNat 64 off) (w : BitVec (8 * n)) :
    Holds (μ.store x n w) a p (SafeJIT.X86.Sep.tsPut ds off n w) :=
  e ▸ h.tsPut hw hn w

set_option hygiene false in
/-- The side goals of a byte access at offset `o` of the region `hdat`, the address by `rs`. -/
macro "tsbside " o:term:max " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | exact ts_can_at huser (off := $o) (by simp only [tsPut_len, $rs,*] at *; omega)
      (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega)
  | exact hdat.ts_ld_at hfit (off := $o) (by simp only [tsPut_len, $rs,*] at *; omega)
      (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega)
  | exact hdat.ts_rd_at hfit rfl (off := $o) (by simp only [tsPut_len, $rs,*] at *; omega)
      (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega)
  | exact hdat.ts_wr_at hfit rfl (off := $o) (by simp only [tsPut_len, $rs,*] at *; omega)
      (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega)
  | exact ts_writes_at' (off := $o) (by simp only [tsPut_len, $rs,*] at *; omega)
      (by simp only [tsPut_len, $rs,*] at *; omega) (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega) _
  | exact hdat.tsPut' (by simp only [tsPut_len, $rs,*] at *; omega) (off := $o)
      (by simp only [tsPut_len, $rs,*] at *; omega) (by first | (simp only [gpr32, $rs,*]; done) | (simp only [gpr32, $rs,*]; bv_omega) | bv_omega) _
  | (simp only [tsPut_len, $rs,*] at *; omega))

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
macro "tsrfact" " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, $rs,*]
  try first | rfl | decide | bv_omega))

/-- The continuation of the inline copy. -/
abbrev tsCpK (E : CoPset) (Φ : Byte → IP) (sp p : Addr) (B : List Byte) (len : Nat)
    (r4 r15 : BitVec 64) : IP :=
  iprop(∀ f' D', ⌜Cfg f' ∧ f' .RIP = 0x406605#64 ∧ (f' .GPR)[4]! = r4 ∧ (f' .GPR)[15]! = r15 ∧
    D'.length = len⌝ -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D' -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
theorem ts_cp4 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp p : Addr} {B D : List Byte} {len : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4068e0#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h5 : (f .GPR)[5]! = sp - 120) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 len)
    (h6 : (f .GPR)[6]! = p + 8) (hB : B.length = 64) (hl : 4 ≤ len) (hl8 : len < 8)
    (hD : D.length = len) :
    ⊢ codeAt 0x406350#64 tsCode -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D -∗
      tsCpK E Φ sp p B len (f .GPR)[4]! (f .GPR)[15]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hd K
  xstep Hc with Hb (v := leBytes 4 fun j => B.getD (0 + j) 0)
  all_goals try tsbside 0 [h4]
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [h3]
  have a6 : (f .GPR)[6]! = p + 8 := by tsrfact [h6]
  have a4 : (f .GPR)[4]! = G0[4]! := by tsrfact []
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a15 : (f .GPR)[15]! = G0[15]! := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG1, a3]; bv_omega
  have b6 : (f .GPR)[6]! = p + 8 := by tsrfact [a6]
  have b4 : (f .GPR)[4]! = G0[4]! := by tsrfact [a4]
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
  have b15 : (f .GPR)[15]! = G0[15]! := by tsrfact [a15]
  clear hgpr a3 a4 a5 a6 a15
  generalize hG1b : f .GPR = G1b at *
  obtain ⟨w1, hw1⟩ : ∃ w, w = gpr32 f 0 := ⟨_, rfl⟩
  xstep Hc with Hd writes (tsPut D 0 4 w1)
  all_goals try (subst hw1; tsbside 0 [b6, hD])
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [b3]
  have c4 : (f .GPR)[4]! = G0[4]! := by tsrfact [b4]
  have c5 : (f .GPR)[5]! = sp - 120 := by tsrfact [b5]
  have c6 : (f .GPR)[6]! = p + 8 := by tsrfact [b6]
  have c15 : (f .GPR)[15]! = G0[15]! := by tsrfact [b15]
  clear hgpr b3 b4 b5 b6 b15
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb (v := leBytes 4 fun j => B.getD (len - 4 + j) 0)
  all_goals try tsbside (len - 4) [c5, c3]
  have d4 : (f .GPR)[4]! = G0[4]! := by tsrfact [c4]
  have d6 : (f .GPR)[6]! = p + 8 := by tsrfact [c6]
  have d3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [c3]
  have d15 : (f .GPR)[15]! = G0[15]! := by tsrfact [c15]
  clear hgpr c3 c4 c5 c6 c15
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with Hd writes (tsPut (tsPut D 0 4 w1) (len - 4) 4 (gpr32 f 0))
  all_goals try tsbside (len - 4) [d6, d3, hD]
  xstep Hc
  iapply K $$ %f %_ %⟨hcfg, hrip, ?_, ?_, ?_⟩ Hb Hd
  · tsrfact [d4]
  · tsrfact [d15]
  · simp only [tsPut_len, hD]; omega

theorem ts_ult {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b)) = 1#1) ↔ a < b := by
  simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h]

theorem ts_uge {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b)) = 0#1) ↔ b ≤ a := by
  simp only [BitVec.usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h] <;> omega

theorem ts_b4 (y : Nat) (h : y < 8) :
    (BitVec.ofBool (BitVec.setWidth 8 (BitVec.ofNat 64 y) &&& 4#8 == 0) = 0#1) ↔ 4 ≤ y := by
  have H : ∀ z : Fin 8, (BitVec.ofBool (BitVec.setWidth 8 (BitVec.ofNat 64 z.val) &&& 4#8 == 0) = 0#1)
      ↔ 4 ≤ z.val := by decide
  exact H ⟨y, h⟩

theorem ts_b2 (y : Nat) (h : y < 4) :
    (BitVec.ofBool (BitVec.setWidth 8 (BitVec.ofNat 64 y) &&& 2#8 == 0) = 0#1) ↔ 2 ≤ y := by
  have H : ∀ z : Fin 4, (BitVec.ofBool (BitVec.setWidth 8 (BitVec.ofNat 64 z.val) &&& 2#8 == 0) = 0#1)
      ↔ 2 ≤ z.val := by decide
  exact H ⟨y, h⟩

set_option maxHeartbeats 4000000 in
theorem ts_cploop {E : CoPset} {Φ : Byte → IP} {sp p : Addr} {B : List Byte} {len m : Nat}
    (hB : B.length = 64) (hm : m + 1 ≤ len) (hm8 : m % 8 = 0) (hl : len < 64) :
    ∀ (n k : Nat) (f : Regs) (D : List Byte), m = 8 * (k + n + 1) → Cfg f → f .RIP = 0x406641#64 →
    (f .GPR)[0]! = BitVec.ofNat 64 (8 * k) → (f .GPR)[3]! = BitVec.ofNat 64 m →
    (f .GPR)[5]! = sp - 120 → (f .GPR)[6]! = p + 8 → D.length = len →
    ⊢ codeAt 0x406350#64 tsCode -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D -∗
      tsCpK E Φ sp p B len (f .GPR)[4]! (f .GPR)[15]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k f D hmk hcfg hrip h0 h3 h5 h6 hD
    generalize hG : f .GPR = G0 at *
    iintro #Hc Hb Hd K
    xstep Hc
    have a0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k) := by tsrfact [h0]
    have a2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * k) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG, h0]; bv_omega
    have a3 : (f .GPR)[3]! = BitVec.ofNat 64 m := by tsrfact [h3]
    have a4 : (f .GPR)[4]! = G0[4]! := by tsrfact []
    have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
    have a6 : (f .GPR)[6]! = p + 8 := by tsrfact [h6]
    have a15 : (f .GPR)[15]! = G0[15]! := by tsrfact []
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    have b0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG1, a0]; bv_omega
    have b2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * k) := by tsrfact [a2]
    have b3 : (f .GPR)[3]! = BitVec.ofNat 64 m := by tsrfact [a3]
    have b4 : (f .GPR)[4]! = G0[4]! := by tsrfact [a4]
    have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
    have b6 : (f .GPR)[6]! = p + 8 := by tsrfact [a6]
    have b15 : (f .GPR)[15]! = G0[15]! := by tsrfact [a15]
    clear hgpr a0 a2 a3 a4 a5 a6 a15 hzf hcf hsf hpf hof
    generalize hG2 : f .GPR = G2 at *
    xstep Hc with Hb (v := leBytes 8 fun j => B.getD (8 * k + j) 0)
    all_goals try tsbside (8 * k) [b5, b2]
    have c0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by tsrfact [b0]
    have c2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * k) := by tsrfact [b2]
    have c3 : (f .GPR)[3]! = BitVec.ofNat 64 m := by tsrfact [b3]
    have c4 : (f .GPR)[4]! = G0[4]! := by tsrfact [b4]
    have c5 : (f .GPR)[5]! = sp - 120 := by tsrfact [b5]
    have c6 : (f .GPR)[6]! = p + 8 := by tsrfact [b6]
    have c15 : (f .GPR)[15]! = G0[15]! := by tsrfact [b15]
    clear hgpr b0 b2 b3 b4 b5 b6 b15
    generalize hG3 : f .GPR = G3 at *
    obtain ⟨w, hw⟩ : ∃ w, w = G3[7]! := ⟨_, rfl⟩
    xstep Hc with Hd writes (tsPut D (8 * k) 8 w)
    all_goals try (subst hw; tsbside (8 * k) [c6, c2, hD])
    have e0 : gpr32 f 0 = BitVec.ofNat 32 (8 * k + 8) := by simp only [gpr32, hgpr, c0]; bv_omega
    have e3 : gpr32 f 3 = BitVec.ofNat 32 m := by simp only [gpr32, hgpr, c3]; bv_omega
    have d0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by rw [hgpr, c0]
    have d3 : (f .GPR)[3]! = BitVec.ofNat 64 m := by rw [hgpr, c3]
    have d4 : (f .GPR)[4]! = G0[4]! := by rw [hgpr, c4]
    have d5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr, c5]
    have d6 : (f .GPR)[6]! = p + 8 := by rw [hgpr, c6]
    have d15 : (f .GPR)[15]! = G0[15]! := by rw [hgpr, c15]
    clear hgpr c0 c2 c3 c4 c5 c6 c15
    generalize hG4 : f .GPR = G4 at *
    xstep Hc
    have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * k + 8) := by rw [hgpr, d0]
    have r3 : (f .GPR)[3]! = BitVec.ofNat 64 m := by rw [hgpr, d3]
    have r4 : (f .GPR)[4]! = G0[4]! := by rw [hgpr, d4]
    have r5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr, d5]
    have r6 : (f .GPR)[6]! = p + 8 := by rw [hgpr, d6]
    have r15 : (f .GPR)[15]! = G0[15]! := by rw [hgpr, d15]
    clear hgpr d0 d3 d4 d5 d6 d15
    generalize hG5 : f .GPR = G5 at *
    xstep Hc
    rw [e0, e3] at hrip
    rcases n with _ | n
    · rw [if_neg (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
      xstep Hc
      iapply K $$ %f %_ %⟨hcfg, hrip, ?_, ?_, ?_⟩ Hb Hd
      · rw [hgpr, r4]
      · rw [hgpr, r15]
      · simp only [tsPut_len, hD]; omega
    rw [if_pos (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
    have M := ih n (by omega) (k + 1) f (tsPut D (8 * k) 8 w) (by omega) hcfg hrip
      (by rw [hgpr, r0]; congr 1) (by rw [hgpr, r3]) (by rw [hgpr, r5]) (by rw [hgpr, r6])
      (by simp only [tsPut_len, hD]; omega)
    rw [hgpr, r4, r15] at M
    iapply M $$ Hc Hb Hd K

theorem ts_and8 (x : Nat) (h : x < 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x) &&& 4294967288#32) =
      BitVec.ofNat 64 (8 * (x / 8)) := by
  have H : ∀ y : Fin 64, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 y.val) &&& 4294967288#32) =
      BitVec.ofNat 64 (8 * (y.val / 8)) := by decide +kernel
  exact H ⟨x, h⟩

set_option maxHeartbeats 4000000 in
theorem ts_cp8 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp p : Addr} {B D : List Byte} {len : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406628#64)
    (h5 : (f .GPR)[5]! = sp - 120) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 len)
    (h6 : (f .GPR)[6]! = p + 8) (hB : B.length = 64) (hl : 8 ≤ len) (hl64 : len < 64)
    (hD : D.length = len) :
    ⊢ codeAt 0x406350#64 tsCode -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D -∗
      tsCpK E Φ sp p B len (f .GPR)[4]! (f .GPR)[15]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hd K
  xstep Hc
  have a0 : (f .GPR)[0]! = BitVec.ofNat 64 len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG, h3]; bv_omega
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [h3]
  have a4 : (f .GPR)[4]! = G0[4]! := by tsrfact []
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a6 : (f .GPR)[6]! = p + 8 := by tsrfact [h6]
  have a15 : (f .GPR)[15]! = G0[15]! := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 (len - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG1, a3]; bv_omega
  have b0 : (f .GPR)[0]! = BitVec.ofNat 64 len := by tsrfact [a0]
  have b4 : (f .GPR)[4]! = G0[4]! := by tsrfact [a4]
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
  have b6 : (f .GPR)[6]! = p + 8 := by tsrfact [a6]
  have b15 : (f .GPR)[15]! = G0[15]! := by tsrfact [a15]
  clear hgpr a0 a3 a4 a5 a6 a15 hzf hcf hsf hpf hof
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb (v := leBytes 8 fun j => B.getD (len - 8 + j) 0)
  all_goals try tsbside (len - 8) [b5, b0]
  have c0 : (f .GPR)[0]! = BitVec.ofNat 64 len := by tsrfact [b0]
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 (len - 1) := by tsrfact [b3]
  have c4 : (f .GPR)[4]! = G0[4]! := by tsrfact [b4]
  have c5 : (f .GPR)[5]! = sp - 120 := by tsrfact [b5]
  have c6 : (f .GPR)[6]! = p + 8 := by tsrfact [b6]
  have c15 : (f .GPR)[15]! = G0[15]! := by tsrfact [b15]
  clear hgpr b0 b3 b4 b5 b6 b15
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨w2, hw2⟩ : ∃ w, w = G3[2]! := ⟨_, rfl⟩
  xstep Hc with Hd writes (tsPut D (len - 8) 8 w2)
  all_goals try (subst hw2; tsbside (len - 8) [c6, c0, hD])
  have e3 : gpr32 f 3 = BitVec.ofNat 32 (len - 1) := by simp only [gpr32, hgpr, c3]; bv_omega
  have d3 : (f .GPR)[3]! = BitVec.ofNat 64 (len - 1) := by rw [hgpr, c3]
  have d4 : (f .GPR)[4]! = G0[4]! := by rw [hgpr, c4]
  have d5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr, c5]
  have d6 : (f .GPR)[6]! = p + 8 := by rw [hgpr, c6]
  have d15 : (f .GPR)[15]! = G0[15]! := by rw [hgpr, c15]
  clear hgpr c0 c3 c4 c5 c6 c15
  generalize hG4 : f .GPR = G4 at *
  xstep Hc
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (len - 1) := by rw [hgpr, d3]
  have r4 : (f .GPR)[4]! = G0[4]! := by rw [hgpr, d4]
  have r5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr, d5]
  have r6 : (f .GPR)[6]! = p + 8 := by rw [hgpr, d6]
  have r15 : (f .GPR)[15]! = G0[15]! := by rw [hgpr, d15]
  clear hgpr d3 d4 d5 d6 d15
  generalize hG5 : f .GPR = G5 at *
  xstep Hc
  rw [e3, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl] at hrip
  by_cases hs : len - 1 < 8
  · rw [if_pos (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
    iapply K $$ %f %_ %⟨hcfg, hrip, ?_, ?_, ?_⟩ Hb Hd
    · rw [hgpr, r4]
    · rw [hgpr, r15]
    · simp only [tsPut_len, hD]; omega
  rw [if_neg (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
  have hj : (f .GPR)[3]! = BitVec.ofNat 64 (len - 1) := by rw [hgpr, r3]
  xstep Hc
  have s3 : (f .GPR)[3]! = BitVec.ofNat 64 (8 * ((len - 1) / 8)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hj]
    exact ts_and8 _ (by omega)
  have s4 : (f .GPR)[4]! = G0[4]! := by tsrfact [r4]
  have s5 : (f .GPR)[5]! = sp - 120 := by tsrfact [r5]
  have s6 : (f .GPR)[6]! = p + 8 := by tsrfact [r6]
  have s15 : (f .GPR)[15]! = G0[15]! := by tsrfact [r15]
  clear hgpr r3 r4 r5 r6 r15
  generalize hG6 : f .GPR = G6 at *
  xstep Hc
  have t0 : (f .GPR)[0]! = BitVec.ofNat 64 (8 * 0) := by tsrfact []
  have t3 : (f .GPR)[3]! = BitVec.ofNat 64 (8 * ((len - 1) / 8)) := by tsrfact [s3]
  have t5 : (f .GPR)[5]! = sp - 120 := by tsrfact [s5]
  have t6 : (f .GPR)[6]! = p + 8 := by tsrfact [s6]
  have M := ts_cploop (E := E) (Φ := Φ) (sp := sp) (p := p) (B := B) (len := len)
    (m := 8 * ((len - 1) / 8)) hB (by omega) (by omega) hl64 ((len - 1) / 8 - 1) 0 f (tsPut D (len - 8) 8 w2) (by omega)
    hcfg hrip t0 t3 t5 t6 (by simp only [tsPut_len, hD]; omega)
  rw [show (f .GPR)[4]! = G0[4]! by tsrfact [s4], show (f .GPR)[15]! = G0[15]! by tsrfact [s15]] at M
  iapply M $$ Hc Hb Hd K

set_option maxHeartbeats 4000000 in
theorem ts_cp2 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp p : Addr} {B D : List Byte} {len : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4068c0#64)
    (h5 : (f .GPR)[5]! = sp - 120) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 len)
    (h6 : (f .GPR)[6]! = p + 8) (hB : B.length = 64) (hl : 2 ≤ len) (hl8 : len < 8)
    (hD : D.length = len) :
    ⊢ codeAt 0x406350#64 tsCode -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D -∗
      tsCpK E Φ sp p B len (f .GPR)[4]! (f .GPR)[15]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hd K
  xstep Hc
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]; rw [hG, h3]; bv_omega
  have b4 : (f .GPR)[4]! = G0[4]! := by tsrfact []
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have b6 : (f .GPR)[6]! = p + 8 := by tsrfact [h6]
  have b15 : (f .GPR)[15]! = G0[15]! := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hb (v := leBytes 2 fun j => B.getD (len - 2 + j) 0)
  all_goals try tsbside (len - 2) [b5, b3]
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [b3]
  have c4 : (f .GPR)[4]! = G0[4]! := by tsrfact [b4]
  have c6 : (f .GPR)[6]! = p + 8 := by tsrfact [b6]
  have c15 : (f .GPR)[15]! = G0[15]! := by tsrfact [b15]
  clear hgpr b3 b4 b5 b6 b15
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨w, hw⟩ : ∃ w, w = G2[0]!.setWidth 16 := ⟨_, rfl⟩
  xstep Hc with Hd writes (tsPut D (len - 2) 2 w)
  all_goals try (subst hw; tsbside (len - 2) [c6, c3, hD])
  xstep Hc
  iapply K $$ %f %_ %⟨hcfg, hrip, ?_, ?_, ?_⟩ Hb Hd
  · tsrfact [c4]
  · tsrfact [c15]
  · simp only [tsPut_len, hD]; omega

set_option maxHeartbeats 4000000 in
theorem ts_copy {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp p : Addr} {B D : List Byte} {len : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4065e3#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h5 : (f .GPR)[5]! = sp - 120) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 len)
    (h6 : (f .GPR)[6]! = p + 8) (hB : B.length = 64) (hl64 : len < 64)
    (hD : D.length = len) :
    ⊢ codeAt 0x406350#64 tsCode -∗ bytesAt (sp - 120) rwPerm B -∗ bytesAt (p + 8) rwPerm D -∗
      tsCpK E Φ sp p B len (f .GPR)[4]! (f .GPR)[15]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hb Hd K
  have e3 : gpr32 f 3 = BitVec.ofNat 32 len := by simp only [gpr32, hG, h3]; bv_omega
  xstep Hc
  xstep Hc
  rw [e3, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl] at hrip
  by_cases h8 : 8 ≤ len
  · rw [if_pos (by rw [ts_uge (by omega) (by omega)]; omega)] at hrip
    have M := ts_cp8 (E := E) (Φ := Φ) hcfg hrip (by rw [hgpr, h5]) (by rw [hgpr, h3])
      (by rw [hgpr, h6]) hB h8 hl64 hD
    rw [hgpr] at M
    iapply M $$ Hc Hb Hd K
  rw [if_neg (by rw [ts_uge (by omega) (by omega)]; omega)] at hrip
  xstep Hc
  xstep Hc
  rw [h3] at hrip
  by_cases h4' : 4 ≤ len
  · rw [if_pos (by rw [ts_b4 _ (by omega)]; omega)] at hrip
    have M := ts_cp4 (E := E) (Φ := Φ) hcfg hrip (by rw [hgpr, h4]) (by rw [hgpr, h5]) (by rw [hgpr, h3])
      (by rw [hgpr, h6]) hB h4' (by omega) hD
    rw [hgpr] at M
    iapply M $$ Hc Hb Hd K
  rw [if_neg (by rw [ts_b4 _ (by omega)]; omega)] at hrip
  have e3' : gpr32 f 3 = BitVec.ofNat 32 len := by simp only [gpr32, hgpr, h3]; bv_omega
  xstep Hc
  xstep Hc
  rw [e3'] at hrip
  by_cases h0 : len = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    iapply K $$ %f %D %⟨hcfg, hrip, by rw [hgpr], by rw [hgpr], hD⟩ Hb Hd
  rw [show (BitVec.ofNat 32 len == 0) = false by simp; bv_omega, if_neg (by decide)] at hrip
  xstep Hc with Hb (v := leBytes 1 fun j => B.getD (0 + j) 0)
  all_goals try tsbside 0 [hgpr, h4]
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 len := by tsrfact [h3]
  have a4 : (f .GPR)[4]! = G0[4]! := by tsrfact []
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a6 : (f .GPR)[6]! = p + 8 := by tsrfact [h6]
  have a15 : (f .GPR)[15]! = G0[15]! := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨w, hw⟩ : ∃ w, w = G1[0]!.setWidth 8 := ⟨_, rfl⟩
  xstep Hc with Hd writes (tsPut D 0 1 w)
  all_goals try (subst hw; tsbside 0 [a6, hD])
  xstep Hc
  xstep Hc
  rw [a3] at hrip
  by_cases h2 : 2 ≤ len
  · rw [if_pos (by rw [ts_b2 _ (by omega)]; omega)] at hrip
    have M := ts_cp2 (E := E) (Φ := Φ) (D := tsPut D 0 1 w) hcfg hrip (by rw [hgpr, a5]) (by rw [hgpr, a3])
      (by rw [hgpr, a6]) hB h2 (by omega) (by simp only [tsPut_len, hD]; omega)
    rw [hgpr, a4, a15] at M
    iapply M $$ Hc Hb Hd K
  rw [if_neg (by rw [ts_b2 _ (by omega)]; omega)] at hrip
  iapply K $$ %f %_ %⟨hcfg, hrip, by rw [hgpr, a4], by rw [hgpr, a15], ?_⟩ Hb Hd
  simp only [tsPut_len, hD]; omega
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- Out of memory (`0x406b86`), with RSP at `sp - 216`. -/
theorem ts_oom {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp0 : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406b86#64) (h4' : (f .GPR)[4]! = sp0 - 216) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp0 - 336) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  generalize hsp : sp0 - 208 = sp at *
  have h4 : G0[4]! = sp - 8 := by rw [h4', ← hsp]; bv_omega
  rw [show sp0 - 336 = sp - 128 by rw [← hsp]; bv_omega]
  clear h4' hsp
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  ihave #Hc := ts_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc
  have h7 : (f .GPR)[7]! = 0x4183ec#64 := by tsrfact []
  have h2 : (f .GPR)[2]! = 14#64 := by tsrfact []
  have h6 : (f .GPR)[6]! = 1#64 := by tsrfact []
  have h4 : (f .GPR)[4]! = sp - 8 := by tsrfact [h4]
  clear hgpr
  oomtail 0x406ba1#64 0x406bab#64

end SafeJIT.X86.Sep
