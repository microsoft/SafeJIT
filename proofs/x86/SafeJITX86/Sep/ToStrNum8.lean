import SafeJITX86.Sep.ToStrNum7
import SafeJITX86.Sep.LeafPtsN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: integers (`n ≥ K` digits before the point, zero padded). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_leB_congr : ∀ (n : Nat) (f g : Nat → Byte), (∀ j < n, f j = g j) →
    leBytes n f = leBytes n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [leBytes]
    rw [tsn_leB_congr n (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j hj => h _ (by omega)),
      h 0 (by omega)]

theorem tsn_ld_put8 {L : List Byte} (hL : 8 ≤ L.length) (w : BitVec 64) :
    leBytes 8 (fun j => (tsPut L 0 8 w).getD (0 + j) 0) = w := by
  rw [tsn_leB_congr 8 _ (fun j => (bytesOf 8 w).getD j 0)]
  · exact leBytes_bytesOf 8 w
  · intro j hj
    simp only [tsPut, List.take_zero, List.nil_append, Nat.zero_add, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [bytesOf_length]; omega)]

theorem tsn_and1 (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x &&& 1#32 == 0) = decide (x % 2 = 0) := by
  have ht : (BitVec.ofNat 32 x &&& 1#32).toNat = x % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    show x &&& 1 = x % 2
    exact Nat.and_one_is_mod x
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [ht] at this; simpa using this
  · intro h; apply BitVec.eq_of_toNat_eq; rw [ht, h]; simp

theorem tsn_pa1 (s : BitVec 64) (j : Nat) : s + BitVec.ofNat 64 j + 1#64 = s + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem tsn_pa0 (s : BitVec 64) (j : Nat) :
    s + BitVec.ofNat 64 j + 1#64 + 18446744073709551615#64 = s + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_assoc, show (1#64 + 18446744073709551615#64) = 0#64 by decide,
    BitVec.add_zero]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x406539`: `K ≤ (e + 1) mod 2^32 ≤ 21`: copy the `K` digits, then pad with zeros. -/
theorem tn_539 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ e K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406539#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h3 : gpr32 f 3 = BitVec.ofNat 32 K)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (h13 : gpr32 f 13 = BitVec.ofNat 32 e) (h14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1))
    (he32 : e < 2 ^ 32) (hσ : σ ≤ 1) (hK : K ≤ 30) (hKe : K ≤ (e + 1) % 2 ^ 32)
    (he : (e + 1) % 2 ^ 32 ≤ 21)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h3 h13 h14
  xstep Hc
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 K := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, hG, h15]
    rw [tsn_sw_ofNat K (by omega)]; exact tsn_sx_ofNat _ (by omega)
  have a3 : gpr32 f 3 = BitVec.ofNat 32 K := by tsg32n [h3]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
  have a15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by tsrfact [h15]
  have a13 : gpr32 f 13 = BitVec.ofNat 32 e := by tsg32n [h13]
  have a14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by tsg32n [h14]
  clear hgpr h3 h13 h14
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  obtain ⟨w, hw⟩ : ∃ w, w = G1[2]! := ⟨_, rfl⟩
  xstep Hc with Hl writes (tsPut L 0 8 w)
  all_goals try (subst hw; tsbside 0 [a4])
  simp only [gpr32, hG1] at a3 a13 a14
  have hl1 : (tsPut L 0 8 w).length = 96 := by rw [tsPut_length (by omega)]; exact hL
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40654d#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 224 by rw [a4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply tn_cpy 16 σ K (by omega) (by omega) hcfg hrip (by tsrfact [a4])
    (by tsrfact [a4]) (by tsrfact [a12])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [a2]; simp; omega) $$ Ht Hl Hb Hr
  iintro %f2 %B2 %⟨hcfg2, hrip2, ⟨r1, r8, hg2⟩, hl2⟩ Hl Hb Hr
  ihave Hr := ts_slot1 $$ Hr
  rw [hra1] at hrip2
  have k : (f2 .GPR)[4]! = sp - 216 ∧ (f2 .GPR)[5]! = sp - 120 ∧
      (f2 .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ ∧ (f2 .GPR)[15]! = BitVec.ofNat 64 K ∧
      BitVec.setWidth 32 (f2 .GPR)[3]! = BitVec.ofNat 32 K ∧
      BitVec.setWidth 32 (f2 .GPR)[13]! = BitVec.ofNat 32 e ∧
      BitVec.setWidth 32 (f2 .GPR)[14]! = BitVec.ofNat 32 (e + 1) := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    refine ⟨?_, a5, a12, a15, a3, a13, a14⟩
    rw [a4]; bv_omega
  obtain ⟨k4, k5, k12, k15, k3, k13, k14⟩ := k
  clear hg2 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hl (v := leBytes 8 fun j => (tsPut L 0 8 w).getD (0 + j) 0)
  all_goals try tsbside 0 [k4]
  rw [tsn_ld_put8 (by omega), hw, a2] at hgpr
  xstep Hc
  have l0 : (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + K) := by
    tsrfact [k12]
  have l4 : (f2 .GPR)[4]! = sp - 216 := by tsrfact [k4]
  have l5 : (f2 .GPR)[5]! = sp - 120 := by tsrfact [k5]
  have l3 : BitVec.setWidth 32 (f2 .GPR)[3]! = BitVec.ofNat 32 K := by tsrfact [k3]
  have l13 : BitVec.setWidth 32 (f2 .GPR)[13]! = BitVec.ofNat 32 e := by tsrfact [k13]
  have l14 : gpr32 f2 14 = BitVec.ofNat 32 (e + 1) := by simp only [gpr32]; tsrfact [k14]
  have l15 : gpr32 f2 15 = BitVec.ofNat 32 K := by simp only [gpr32]; tsrfact [k15]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  simp only [gpr32, hG3] at l14 l15
  xstep Hc
  xstep Hc
  simp only [gpr32, hG3, l14, l15] at hrip
  rw [show BitVec.ofNat 32 (e + 1) = BitVec.ofNat 32 ((e + 1) % 2 ^ 32) by
    apply BitVec.eq_of_toNat_eq; simp] at hrip
  by_cases hEq : (e + 1) % 2 ^ 32 = K
  · rw [if_pos (by rw [tsn_sle _ _ (by omega) (by omega)]; omega)] at hrip
    xstep Hc
    xstep Hc
    iapply tn_end (B := B2) (L := tsPut L 0 8 w) (σ + K) hpr' hsl hcfg hrip (by tsrfact [l4])
      (by tsrfact [l5]) (by tsrfact [l0]) (by omega) hl1 (by omega) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_sle _ _ (by omega) (by omega)]; omega)] at hrip
  have hw : e + 1 < 2 ^ 32 := by
    rcases Nat.lt_or_ge (e + 1) (2 ^ 32) with h | h
    · exact h
    · exfalso; rw [show e + 1 = 2 ^ 32 by omega] at hKe hEq; simp at hKe hEq; omega
  rw [Nat.mod_eq_of_lt hw] at hKe he hEq
  have m0 : (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + K) := by rw [hgpr, l0]
  have m4 : (f2 .GPR)[4]! = sp - 216 := by rw [hgpr, l4]
  have m5 : (f2 .GPR)[5]! = sp - 120 := by rw [hgpr, l5]
  have m3 : BitVec.setWidth 32 (f2 .GPR)[3]! = BitVec.ofNat 32 K := by rw [hgpr, l3]
  have m13 : BitVec.setWidth 32 (f2 .GPR)[13]! = BitVec.ofNat 32 e := by rw [hgpr, l13]
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc
  xstep Hc
  have hsub : BitVec.ofNat 32 e - BitVec.ofNat 32 K = BitVec.ofNat 32 (e - K) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have n13 : gpr32 f2 13 = BitVec.ofNat 32 (e - K) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG4, m13,
      m3, hsub, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
  have n0 : (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + K) := by tsrfact [m0]
  have n4 : (f2 .GPR)[4]! = sp - 216 := by tsrfact [m4]
  have n5 : (f2 .GPR)[5]! = sp - 120 := by tsrfact [m5]
  have n2 : (f2 .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (σ + e + 1) := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG4, m13,
      m3, hsub, m0]
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 (e - K)) = BitVec.ofNat 64 (e - K) by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  simp only [gpr32, hG5] at n13
  xstep Hc
  xstep Hc
  simp only [gpr32, hG5, n13, tsn_and1 (e - K) (by omega)] at hrip
  have q0 : (f2 .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (σ + K) := by tsrfact [n0]
  have q2 : (f2 .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (σ + e + 1) := by tsrfact [n2]
  have q4 : (f2 .GPR)[4]! = sp - 216 := by tsrfact [n4]
  have q5 : (f2 .GPR)[5]! = sp - 120 := by tsrfact [n5]
  by_cases hodd : (e - K) % 2 = 0
  · rw [if_neg (by simp [hodd])] at hrip
    clear hgpr
    generalize hG6 : f2 .GPR = G6 at *
    xstep Hc
    xstep Hc with Hb writes (tsPut B2 (σ + K) 1 0x30#8)
    all_goals try rw [q0, tsn_pa0]
    all_goals try tsbside (σ + K) [hl2, hB]
    have hB3 : (tsPut B2 (σ + K) 1 0x30#8).length = 64 := by simp only [tsPut_len]; omega
    generalize tsPut B2 (σ + K) 1 0x30#8 = B3 at hB3 ⊢
    xstep Hc
    xstep Hc
    rw [q2, q0, tsn_pa1, tsn_beq _ _ _ (by omega) (by omega)] at hrip
    have u4 : (f2 .GPR)[4]! = sp - 216 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
    have u5 : (f2 .GPR)[5]! = sp - 120 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q5
    by_cases hz : e = K
    · rw [show decide (σ + K + 1 = σ + e + 1) = true by simp; omega, if_pos (by decide)] at hrip
      iapply tn_end (B := B3) (L := tsPut L 0 8 w) (σ + e + 1) hpr' hsl hcfg hrip u4 u5
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q2) (by omega) hl1
        hB3 $$ HC HΦ
      unfold nmS; iframe
    rw [show decide (σ + K + 1 = σ + e + 1) = false by simp; omega, if_neg (by decide)] at hrip
    xstep Hc
    iapply tn_580 (L := tsPut L 0 8 w) hpr' hsl hl1 ((e - K) / 2 - 1) (σ + K + 1) f2 B3 hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q5)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [q0, tsn_pa1])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q2]; congr 2; omega)
      (by omega) hB3 $$ HC HΦ
    unfold nmS; iframe
  · rw [if_pos (by simp [hodd])] at hrip
    iapply tn_580 (L := tsPut L 0 8 w) hpr' hsl hl1 ((e - K - 1) / 2) (σ + K) f2 B2 hcfg hrip q4 q5 q0
      (by rw [q2]; congr 2; omega) (by omega) (by omega) $$ HC HΦ
    unfold nmS; iframe

set_option maxHeartbeats 8000000 in
/-- `0x406523`: `K` significant digits and exponent `e`; integers with `K ≤ e + 1 ≤ 21` are
printed as digits padded with zeros, everything else goes to `0x4066d0`. -/
theorem tn_523 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ e K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406523#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 K)
    (h13 : gpr32 f 13 = BitVec.ofNat 32 e) (h14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1))
    (he : e < 2 ^ 32) (hσ : σ ≤ 1) (hK : K ≤ 30)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h13 h14
  xstep Hc
  have i14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by tsg32n [h14]
  have i3 : gpr32 f 3 = BitVec.ofNat 32 K := by tsg32n [h3]; exact tsn_sw_ofNat K (by omega)
  xstep Hc
  xstep Hc
  rw [i14, i3] at hrip
  have u4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have u15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, hG, h3]
    rw [tsn_sw_ofNat K (by omega)]; exact tsn_sx_ofNat _ (by omega)
  have u13 : gpr32 f 13 = BitVec.ofNat 32 e := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  have u14 : gpr32 f 14 = BitVec.ofNat 32 ((e + 1) % 2 ^ 32) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h14]
    apply BitVec.eq_of_toNat_eq; simp
  by_cases hlt : (e + 1) % 2 ^ 32 < K ∨ 2 ^ 31 ≤ (e + 1) % 2 ^ 32
  · rw [if_pos (by rw [show BitVec.ofNat 32 (e + 1) = BitVec.ofNat 32 ((e + 1) % 2 ^ 32) by
      apply BitVec.eq_of_toNat_eq; simp, tsn_slt _ _ (by omega) (by omega)]; exact hlt)] at hrip
    iapply tn_6d0 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ e K hpr' hsl hal hcfg hrip
      u4 u5 u12 u13 (by rw [u14]; apply BitVec.eq_of_toNat_eq; simp) u15 he hσ (by omega)
      (by omega) hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [show BitVec.ofNat 32 (e + 1) = BitVec.ofNat 32 ((e + 1) % 2 ^ 32) by
      apply BitVec.eq_of_toNat_eq; simp, tsn_slt _ _ (by omega) (by omega)]; exact hlt)] at hrip
  have j14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have u3 : gpr32 f 3 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h3]
    exact tsn_sw_ofNat K (by omega)
  simp only [gpr32] at j14 u3 u13
  clear hgpr
  generalize hGx : f .GPR = Gx at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hGx, j14] at hrip
  rw [show BitVec.ofNat 32 (e + 1) = BitVec.ofNat 32 ((e + 1) % 2 ^ 32) by
    apply BitVec.eq_of_toNat_eq; simp] at hrip
  have v4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr]; exact u4
  have v5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr]; exact u5
  have v12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by rw [hgpr]; exact u12
  have v15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by rw [hgpr]; exact u15
  have v3 : gpr32 f 3 = BitVec.ofNat 32 K := by simp only [gpr32]; rw [hgpr]; exact u3
  have v13 : gpr32 f 13 = BitVec.ofNat 32 e := by simp only [gpr32]; rw [hgpr]; exact u13
  have v14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by simp only [gpr32]; rw [hgpr]; exact j14
  by_cases h21 : 21 < (e + 1) % 2 ^ 32
  · rw [if_pos (by rw [tsn_sgt ((e + 1) % 2 ^ 32) 21 (by omega) (by omega)]; exact h21)] at hrip
    have hw : e + 1 < 2 ^ 32 := by
      rcases Nat.lt_or_ge (e + 1) (2 ^ 32) with h | h
      · exact h
      · exfalso; rw [show e + 1 = 2 ^ 32 by omega] at h21; simp at h21
    rw [Nat.mod_eq_of_lt hw] at h21
    iapply tn_6d0 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ e K hpr' hsl hal hcfg hrip
      v4 v5 v12 v13 v14 v15 he hσ hK (by omega) hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_sgt ((e + 1) % 2 ^ 32) 21 (by omega) (by omega)]; exact h21)] at hrip
  iapply tn_539 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ e K hpr' hsl hcfg hrip
    v4 v5 v12 v3 v15 v13 v14 he hσ hK (by omega) (by omega) hL hB $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
