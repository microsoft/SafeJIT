import SafeJITX86.Sep.ToStrNum1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the fixed-point forms `0.000ddd` and `dd.ddd`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option hygiene false in
/-- The six side goals of a byte store `writes (tsPut _ o _ _)` into the region `hdat`, the address
by `rs`. -/
macro "tsbw " o:term:max " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  exact ts_can_at huser (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega) | bv_omega)
  exact hdat.ts_rd_at hfit rfl (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega) | bv_omega)
  exact hdat.ts_wr_at hfit rfl (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega) | bv_omega)
  exact ts_writes_at' (off := $o) (by omega) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega) | bv_omega) _
  exact hdat.tsPut' (by omega) (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega) | bv_omega) _
  simp only [tsPut_len]; omega))

set_option hygiene false in
/-- Close a goal about `z ≤ 5` by cases. -/
macro "tszc" : tactic => `(tactic| (
  rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | omega))

set_option hygiene false in
/-- A 32-bit register fact from the `set!` chain in `hgpr`. -/
macro "tsg32" " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [gpr32]
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32,
    BitVec.setWidth_setWidth_of_le, $rs,*]
  try first | bv_omega | tszc))

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x406749`: `memcpy(o, digits, K)`, then `*(o + K) = 0`. -/
theorem tn_749 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (o K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406749#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h1 : (f .GPR)[1]! = sp - 120 + BitVec.ofNat 64 o) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (hK : K ≤ 32) (ho : o + K < 64) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  iterate 3 xstep Hc
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406759#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 = sp - 224 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply tn_cpy 16 o K (by omega) (by omega) hcfg hrip (by tsrfact [h4]) (by tsrfact [h4])
    (by tsrfact [h1])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h15]; simp; omega) $$ Ht Hl Hb Hr
  iintro %f2 %B2 %⟨hcfg2, hrip2, ⟨r1, r8, hg2⟩, hl2⟩ Hl Hb Hr
  ihave Hr := ts_slot1 $$ Hr
  rw [hra1] at hrip2
  have k : (f2 .GPR)[4]! = sp - 216 ∧ (f2 .GPR)[5]! = sp - 120 ∧
      (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 o ∧ (f2 .GPR)[15]! = BitVec.ofNat 64 K := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ⟨by rw [h4]; bv_omega, h5, h1, h15⟩
  obtain ⟨k4, k5, k0, k15⟩ := k
  clear hg2 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  iapply tn_end (B := B2) (o + K) hpr' hsl hcfg hrip (by tsrfact [k4]) (by tsrfact [k5])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k0, k15]; bv_omega)
    (by omega) hL (by omega) $$ HC HΦ
  unfold nmS; iframe

set_option maxHeartbeats 4000000 in
/-- `0x406744`: `o += z` after the zeros. -/
theorem tn_744 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (o z K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406744#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h1 : (f .GPR)[1]! = sp - 120 + BitVec.ofNat 64 o) (h2 : gpr32 f 2 = BitVec.ofNat 32 z)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (hK : K ≤ 32) (ho : o + z + K < 64) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ HS
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h2
  xstep Hc
  xstep Hc
  have k1 : (f .GPR)[1]! = sp - 120 + BitVec.ofNat 64 (o + z) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hG, h2, h1]; bv_omega
  iapply tn_749 (o + z) K hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h5])
    k1 (by tsrfact [h15]) hK (by omega) hL hB $$ HC HΦ HS

set_option maxHeartbeats 8000000 in
/-- `0x406730`: the zeros of `0.000ddd`, two at a time. -/
theorem tn_730 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ a z K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406730#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a) (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ)
    (h1 : (f .GPR)[1]! = sp - 120 + BitVec.ofNat 64 (σ + 2)) (h2 : gpr32 f 2 = BitVec.ofNat 32 z)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K) (ha : a + 2 ≤ z) (hz : z ≤ 5) (hza : (z - a) % 2 = 0)
    (hK : K ≤ 32) (ho : σ + 2 + z + K < 64) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h2
  xstep Hc with Hb writes (tsPut B (σ + 2 + a) 1 0x30#8)
  tsbw (σ + 2 + a) [h12, h0]
  have hB1 : (tsPut B (σ + 2 + a) 1 0x30#8).length = 64 := by simp only [tsPut_len, hB]; omega
  generalize tsPut B (σ + 2 + a) 1 0x30#8 = B1 at *
  xstep Hc with Hb writes (tsPut B1 (σ + 3 + a) 1 0x30#8)
  tsbw (σ + 3 + a) [h12, h0]
  xstep Hc
  have c0 : gpr32 f 0 = BitVec.ofNat 32 (a + 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h0]; bv_omega
  have c2 : gpr32 f 2 = BitVec.ofNat 32 z := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  xstep Hc
  xstep Hc
  rw [c0, c2] at hrip
  have hc := (by decide +kernel : ∀ a, a < 6 → ∀ z, z < 6 →
    ((BitVec.ofBool (BitVec.ofNat 32 z - BitVec.ofNat 32 (a + 2) == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 z - BitVec.ofNat 32 (a + 2)).msb =
        BitVec.ofBool ((BitVec.ofNat 32 z).ssubOverflow (BitVec.ofNat 32 (a + 2)))) ↔ a + 2 < z))
    a (by omega) z (by omega)
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; bv_omega
  have k2 : gpr32 f 2 = BitVec.ofNat 32 z := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  by_cases hlt : a + 2 < z
  · rw [if_pos (hc.2 hlt)] at hrip
    iapply tn_730 (B := tsPut B1 (σ + 3 + a) 1 0x30#8) σ (a + 2) z K hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h5])
      k0 (by tsrfact [h12]) (by tsrfact [h1]) k2
      (by tsrfact [h15]) (by omega) hz (by omega) hK ho hL (by simp only [tsPut_len, hB1]; omega) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (mt hc.1 hlt)] at hrip
  iapply tn_744 (B := tsPut B1 (σ + 3 + a) 1 0x30#8) (σ + 2) z K hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h1]) k2
    (by tsrfact [h15]) hK (by omega) hL (by simp only [tsPut_len, hB1]; omega) $$ HC HΦ
  unfold nmS; iframe
termination_by z - a

set_option maxHeartbeats 8000000 in
/-- `0x4066e4`: `0.` and `z = -n - 1 ≤ 5` zeros at offset `σ`, then the digits. -/
theorem tn_6e4 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ z K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4066e4#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ)
    (h13 : gpr32 f 13 = BitVec.ofNat 32 (4294967295 - z)) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (hz : z ≤ 5) (hK : K ≤ 32) (ho : σ + 2 + z + K < 64) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h13
  xstep Hc
  have i13 : BitVec.setWidth 32 (f .GPR)[13]! = BitVec.ofNat 32 (4294967295 - z) := by tsg32 [h13]
  xstep Hc
  have d2 : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 (4294967295 - z) := by tsg32 [i13]
  xstep Hc
  have d2' : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 (4294967295 - z) := by tsg32 [d2]
  xstep Hc with Hb writes (tsPut B σ 2 0x2e30#16)
  tsbw σ [h12]
  have d2'' : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 (4294967295 - z) := by tsg32 [d2']
  have hB1 : (tsPut B σ 2 0x2e30#16).length = 64 := by simp only [tsPut_len, hB]; omega
  generalize tsPut B σ 2 0x2e30#16 = B1 at *
  xstep Hc
  have e2 : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 z := by tsg32 [d2'']
  have c13 : gpr32 f 13 = BitVec.ofNat 32 (4294967295 - z) := by tsg32 [h13]
  have c2 : gpr32 f 2 = BitVec.ofNat 32 z := by simp only [gpr32]; exact e2
  xstep Hc
  xstep Hc
  rw [c13] at hrip
  by_cases hz0 : z = 0
  · rw [if_pos (by tszc)] at hrip
    iapply tn_749 (B := B1) (σ + 2) K hpr' hsl hcfg hrip (by tsg32 [h4]) (by tsg32 [h5]) (by tsg32 [h12])
      (by tsg32 [h15]) hK (by omega) hL hB1 $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by tszc)] at hrip
  have p2 : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 z := by tsg32 [d2'']
  xstep Hc
  xstep Hc with Hb writes (tsPut B1 (σ + 2) 1 0x30#8)
  tsbw (σ + 2) [h12]
  have hB2 : (tsPut B1 (σ + 2) 1 0x30#8).length = 64 := by simp only [tsPut_len, hB1]; omega
  generalize tsPut B1 (σ + 2) 1 0x30#8 = B2 at *
  have p0 : BitVec.setWidth 32 (f .GPR)[0]! = BitVec.ofNat 32 z - 1 := by tsg32 [p2]
  xstep Hc
  have p0' : BitVec.setWidth 32 (f .GPR)[0]! = (BitVec.ofNat 32 z - 1) &&& 1 := by tsg32 [p0]
  xstep Hc
  xstep Hc
  have q2 : gpr32 f 2 = BitVec.ofNat 32 z := by tsg32 [d2'']
  xstep Hc
  xstep Hc
  rw [q2] at hrip
  by_cases hz1 : z = 1
  · rw [if_pos (by tszc)] at hrip
    iapply tn_744 (B := B2) (σ + 2) z K hpr' hsl hcfg hrip (by tsg32 [h4]) (by tsg32 [h5]) (by tsg32 [h12])
      (by tsg32 [d2'']) (by tsg32 [h15]) hK (by omega) hL hB2 $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by tszc)] at hrip
  have q6 : gpr32 f 6 = (BitVec.ofNat 32 z - 1) &&& 1 := by tsg32 [p0']
  xstep Hc
  xstep Hc
  rw [q6] at hrip
  by_cases hodd : z % 2 = 1
  · rw [if_pos (by tszc)] at hrip
    iapply tn_730 (B := B2) σ 1 z K hpr' hsl hcfg hrip (by tsg32 [h4]) (by tsg32 [h5]) (by tsg32 [])
      (by tsg32 [h12]) (by tsg32 [h12]) (by tsg32 [d2'']) (by tsg32 [h15]) (by omega) hz (by omega) hK ho hL hB2 $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by tszc)] at hrip
  xstep Hc with Hb writes (tsPut B2 (σ + 3) 1 0x30#8)
  tsbw (σ + 3) [h12]
  have hB3 : (tsPut B2 (σ + 3) 1 0x30#8).length = 64 := by simp only [tsPut_len, hB2]; omega
  generalize tsPut B2 (σ + 3) 1 0x30#8 = B3 at *
  xstep Hc
  have r2 : gpr32 f 2 = BitVec.ofNat 32 z := by tsg32 [d2'']
  xstep Hc
  xstep Hc
  rw [r2] at hrip
  by_cases hz2 : z = 2
  · rw [if_pos (by tszc)] at hrip
    iapply tn_744 (B := B3) (σ + 2) z K hpr' hsl hcfg hrip (by tsg32 [h4]) (by tsg32 [h5]) (by tsg32 [h12])
      (by tsg32 [d2'']) (by tsg32 [h15]) hK (by omega) hL hB3 $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by tszc)] at hrip
  xstep Hc
  iapply tn_730 (B := B3) σ 2 z K hpr' hsl hcfg hrip (by tsg32 [h4]) (by tsg32 [h5]) (by tsg32 [])
    (by tsg32 [h12]) (by tsg32 [h12]) (by tsg32 [d2'']) (by tsg32 [h15]) (by omega) hz (by omega) hK ho hL hB3 $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
