import SafeJIT.X86.Sep.ToStrNum6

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

theorem tsn_p1 (s : BitVec 64) (j : Nat) :
    s + BitVec.ofNat 64 j + 2#64 + 18446744073709551615#64 = s + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, show (2#64 + 18446744073709551615#64) = 1#64 by decide,
    BitVec.ofNat_add]

theorem tsn_p2 (s : BitVec 64) (j : Nat) :
    s + BitVec.ofNat 64 j + 2#64 = s + BitVec.ofNat 64 (j + 2) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem tsn_beq (s : BitVec 64) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (s + BitVec.ofNat 64 a - (s + BitVec.ofNat 64 b) == 0) = decide (a = b) := by
  have e : ∀ x y : BitVec 64, s + x - (s + y) = x - y := by intro x y; bv_omega
  rw [e]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro h'; apply h; have := congrArg BitVec.toNat h'; simp [BitVec.toNat_sub] at this; omega
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false from by simpa using this]; simp [h]

theorem tsn_slt (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
      BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ (a < b ∨ 2 ^ 31 ≤ a) := by
  have hob : ∀ x y : Bool, (BitVec.ofBool x = BitVec.ofBool y) ↔ x = y := by decide
  have hb' : b < 2 ^ 32 := by omega
  simp only [ne_eq, hob, BitVec.ssubOverflow, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb']
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> split <;> omega

theorem tsn_beq32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0 := by
      intro h'; apply h; have := congrArg BitVec.toNat h'; simp [BitVec.toNat_sub] at this; omega
    rw [show (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = false from by simpa using this]; simp [h]

theorem tsn_sgt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b < a := by
  have hob : ∀ x y : Bool, (BitVec.ofBool x = BitVec.ofBool y) ↔ x = y := by decide
  have h0 : ∀ x : Bool, (BitVec.ofBool x = 0#1) ↔ x = false := by decide
  have ha' : a < 2 ^ 32 := by omega
  have hb' : b < 2 ^ 32 := by omega
  rw [tsn_beq32 a b ha' hb', h0, hob, decide_eq_false_iff_not]
  simp only [BitVec.ssubOverflow, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> split <;> omega

theorem tsn_sle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have hob : ∀ x y : Bool, (BitVec.ofBool x = BitVec.ofBool y) ↔ x = y := by decide
  have h1 : ∀ x : Bool, (BitVec.ofBool x = 1#1) ↔ x = true := by decide
  have ha' : a < 2 ^ 32 := by omega
  have hb' : b < 2 ^ 32 := by omega
  rw [tsn_beq32 a b ha' hb', h1, ne_eq, hob, decide_eq_true_eq]
  simp only [BitVec.ssubOverflow, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> split <;> omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x406580`: the zero padding loop, two `'0'`s per iteration from offset `j`. -/
theorem tn_580 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) {L : List Byte}
    (hL : L.length = 96) :
    ∀ (m j : Nat) (f : Regs) (B : List Byte), Cfg f → f .RIP = 0x406580#64 →
    (f .GPR)[4]! = sp - 216 → (f .GPR)[5]! = sp - 120 →
    (f .GPR)[0]! = sp - 120 + BitVec.ofNat 64 j → (f .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (j + 2 * (m + 1)) →
    j + 2 * (m + 1) < 64 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro j f B hcfg hrip h4 h5 h0 h2 hj hB
    generalize hG : f .GPR = G0 at *
    iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
    ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
      (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
    xstep Hc with Hb writes (tsPut B j 1 0x30#8)
    all_goals try tsbside j [h0, hB]
    xstep Hc
    have hB1 : (tsPut B j 1 0x30#8).length = 64 := by simp only [tsPut_len]; omega
    generalize tsPut B j 1 0x30#8 = B1 at hB1 ⊢
    xstep Hc with Hb writes (tsPut B1 (j + 1) 1 0x30#8)
    all_goals try rw [h0, tsn_p1]
    all_goals try tsbside (j + 1) [hB1]
    xstep Hc
    xstep Hc
    rw [h0, h2, tsn_p2, tsn_beq _ _ _ (by omega) (by omega)] at hrip
    simp only [decide_true] at hrip
    rw [if_neg (by decide)] at hrip
    xstep Hc
    have u4 : (f .GPR)[4]! = sp - 216 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have u5 : (f .GPR)[5]! = sp - 120 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    have u2 : (f .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (j + 2 * (0 + 1)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
    iapply tn_end (B := tsPut B1 (j + 1) 1 0x30#8) (ra := ra) (dq' := dq') (Gr := Gr) _ hpr' hsl hcfg hrip
      u4 u5 u2 hj hL (by simp only [tsPut_len]; omega) $$ HC HΦ
    unfold nmS; iframe
  | succ m ih =>
    intro j f B hcfg hrip h4 h5 h0 h2 hj hB
    generalize hG : f .GPR = G0 at *
    iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
    ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
      (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
    xstep Hc with Hb writes (tsPut B j 1 0x30#8)
    all_goals try tsbside j [h0, hB]
    xstep Hc
    have hB1 : (tsPut B j 1 0x30#8).length = 64 := by simp only [tsPut_len]; omega
    generalize tsPut B j 1 0x30#8 = B1 at hB1 ⊢
    xstep Hc with Hb writes (tsPut B1 (j + 1) 1 0x30#8)
    all_goals try rw [h0, tsn_p1]
    all_goals try tsbside (j + 1) [hB1]
    xstep Hc
    xstep Hc
    rw [h0, h2, tsn_p2, tsn_beq _ _ _ (by omega) (by omega)] at hrip
    rw [show decide (j + 2 = j + 2 * (m + 1 + 1)) = false by simp; omega] at hrip
    rw [if_pos (by decide)] at hrip
    have u4 : (f .GPR)[4]! = sp - 216 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have u5 : (f .GPR)[5]! = sp - 120 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    have u2 : (f .GPR)[2]! = sp - 120 + BitVec.ofNat 64 (j + 2 + 2 * (m + 1)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h2]; congr 2; omega
    have u0 : (f .GPR)[0]! = sp - 120 + BitVec.ofNat 64 (j + 2) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h0, tsn_p2]
    iapply ih (j + 2) f (tsPut B1 (j + 1) 1 0x30#8) hcfg hrip u4 u5 u0 u2 (by omega)
      (by simp only [tsPut_len]; omega) $$ HC HΦ
    unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
