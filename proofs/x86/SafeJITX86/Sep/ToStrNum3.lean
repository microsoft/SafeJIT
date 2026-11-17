import SafeJITX86.Sep.ToStrNum2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the fixed-point forms `dd.ddd`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_sx_ofNat (m : Nat) (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem tsn_ofNat_add2 (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  bv_omega

theorem tsn_and_m8 (x : BitVec 64) : x &&& 0xfffffffffffffff8#64 = x >>> 3 <<< 3 := by
  rw [BitVec.shiftLeft_ushiftRight]; rfl

theorem tsn_al8 (sp : BitVec 64) (σ : Nat) (hal : sp.toNat % 16 = 8) (hσ : σ ≤ 1) :
    (sp - 120#64 + BitVec.ofNat 64 σ + 8#64) &&& 0xfffffffffffffff8#64 = sp - 112#64 := by
  rw [tsn_and_m8]; bv_omega

set_option hygiene false in
/-- The side goals of a load at offset `o` of the region `hdat`, the address by `rs`. -/
macro "tsbl " o:term:max " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | exact ts_can_at huser (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega))
  | exact hdat.ts_ld_at hfit (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega))
  | exact hdat.ts_rd_at hfit rfl (off := $o) (by omega) (by first | (simp only [$rs,*]; done) | (simp only [$rs,*]; bv_omega)))

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40692c`: after the `n` integer digits at offset `σ`, `.` and the remaining `K - n` digits. -/
theorem tn_92c {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ n K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x40692c#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h8 : (f .GPR)[8]! = BitVec.ofNat 64 n)
    (h6 : (f .GPR)[6]! = sp - 216 + 16) (h14 : gpr32 f 14 = BitVec.ofNat 32 n)
    (h15 : gpr32 f 15 = BitVec.ofNat 32 K)
    (hσ : σ ≤ 1) (hn : n < K) (hK : K ≤ 30) (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h14 h15
  xstep Hc
  have i15 : BitVec.setWidth 32 (f .GPR)[15]! = BitVec.ofNat 32 K := by tsg32 [h15]
  have i14 : BitVec.setWidth 32 (f .GPR)[14]! = BitVec.ofNat 32 n := by tsg32 [h14]
  xstep Hc
  have j15 : BitVec.setWidth 32 (f .GPR)[15]! = BitVec.ofNat 32 (K - n) := by tsg32 [i14, i15]
  xstep Hc
  xstep Hc with Hb writes (tsPut B (σ + n) 1 0x2e#8)
  all_goals try (rw [show G0[12]! + G0[8]! = sp - 120 + BitVec.ofNat 64 (σ + n) by
    rw [h12, h8]; bv_omega])
  tsbw (σ + n) [hB]
  have k15 : BitVec.setWidth 32 (f .GPR)[15]! = BitVec.ofNat 32 (K - n) := by tsg32 [j15]
  xstep Hc
  have k15b : BitVec.setWidth 32 (f .GPR)[15]! = BitVec.ofNat 32 (K - n) := by tsg32 [k15]
  have sx : BitVec.signExtend 64 (gpr32 f 15) = BitVec.ofNat 64 (K - n) := by
    simp only [gpr32]; rw [k15b]; exact tsn_sx_ofNat _ (by omega)
  iterate 3 xstep Hc
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40694b#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [show G0[4]! - 8 = sp - 224 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply tn_cpy (16 + n) (σ + n + 1) (K - n) (by omega) (by simp only [tsPut_len]; omega) hcfg hrip
    (by tsrfact [h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h6, h8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h12, h8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [sx]; simp; omega) $$ Ht Hl Hb Hr
  iintro %f2 %B2 %⟨hcfg2, hrip2, ⟨r1, r8, hg2⟩, hl2⟩ Hl Hb Hr
  ihave Hr := ts_slot1 $$ Hr
  rw [hra1] at hrip2
  have k : (f2 .GPR)[4]! = sp - 216 ∧ (f2 .GPR)[5]! = sp - 120 ∧
      (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + n + 1) ∧
      (f2 .GPR)[15]! = BitVec.ofNat 64 (K - n) := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    refine ⟨by rw [h4]; bv_omega, h5, by rw [h12, h8]; bv_omega, sx⟩
  obtain ⟨k4, k5, k0, k15⟩ := k
  clear hg2 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have e2 : (f2 .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (σ + 1 + K) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k0, k15, tsn_ofNat_add2, show σ + n + 1 + (K - n) = σ + 1 + K by omega]
  iapply tn_end (B := B2) (ra := ra) (dq' := dq') (Gr := Gr) (σ + 1 + K) hpr' hsl hcfg hrip (by tsrfact [k4]) (by tsrfact [k5])
    e2 (by omega) hL (by simp only [tsPut_len] at hl2; omega) $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
