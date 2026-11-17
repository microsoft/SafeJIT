import SafeJITX86.Sep.ToStrNum8

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: trailing-zero trim, exponent parsing (`atoi`) and digit scan. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_dec1 (k : Nat) : BitVec.ofNat 64 (k + 1) + 18446744073709551615#64 = BitVec.ofNat 64 k := by
  rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
  rw [show (1#64 + 18446744073709551615#64) = 0#64 by decide, BitVec.add_zero]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40651e` with at most one digit left: on to `0x406523`. -/
theorem tn_51e_x {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {L B : List Byte} {f : Regs} (σ e K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (he : e < 2 ^ 32) (hσ : σ ≤ 1) (hL : L.length = 96) (hB : B.length = 64) (hK : K ≤ 1)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40651e#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 K)
    (h13 : gpr32 f 13 = BitVec.ofNat 32 e) (h14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h13 h14
  have h3' : BitVec.setWidth 32 G0[3]! = BitVec.ofNat 32 K := by
    rw [h3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  simp only [gpr32, hG, h3'] at hrip
  rw [if_neg (by rw [tsn_sgt K 1 (by omega) (by omega)]; omega)] at hrip
  iapply tn_523 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ e K hpr' hsl hal hcfg hrip
    (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h12]) (by tsrfact [h3]) (by tsg32n [h13])
    (by tsg32n [h14]) he hσ (by omega) hL hB $$ HC HΦ
  unfold nmS; iframe

set_option maxHeartbeats 8000000 in
/-- `0x40651e`: strip trailing `'0'` digits (keeping at least one). -/
theorem tn_51e {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {L B : List Byte} (σ e : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (he : e < 2 ^ 32) (hσ : σ ≤ 1) (hL : L.length = 96) (hB : B.length = 64) :
    ∀ (K : Nat) (f : Regs), K ≤ 30 → Cfg f → f .RIP = 0x40651e#64 →
    (f .GPR)[4]! = sp - 216 → (f .GPR)[5]! = sp - 120 →
    (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ → (f .GPR)[3]! = BitVec.ofNat 64 K →
    gpr32 f 13 = BitVec.ofNat 32 e → gpr32 f 14 = BitVec.ofNat 32 (e + 1) →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro K
  induction K with
  | zero =>
    intro f hK hcfg hrip h4 h5 h12 h3 h13 h14
    exact tn_51e_x σ e 0 hpr' hsl hal he hσ hL hB (by omega) hcfg hrip h4 h5 h12 h3 h13 h14
  | succ k ih =>
    intro f hK hcfg hrip h4 h5 h12 h3 h13 h14
    by_cases hk : k = 0
    · subst hk
      exact tn_51e_x σ e 1 hpr' hsl hal he hσ hL hB (by omega) hcfg hrip h4 h5 h12 h3 h13 h14
    generalize hG : f .GPR = G0 at *
    iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
    ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
      (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
    simp only [gpr32, hG] at h13 h14
    have h3' : BitVec.setWidth 32 G0[3]! = BitVec.ofNat 32 (k + 1) := by
      rw [h3]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    xstep Hc
    simp only [gpr32, hG, h3'] at hrip
    rw [if_pos (by rw [tsn_sgt (k + 1) 1 (by omega) (by omega)]; omega)] at hrip
    xstep Hc with Hl (v := leBytes 1 fun j => L.getD (15 + (k + 1) + j) 0)
    all_goals try tsbside (15 + (k + 1)) [h4, h3]
    xstep Hc
    xstep Hc
    split at hrip
    · iapply tn_523 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ e (k + 1) hpr' hsl hal hcfg hrip
        (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h12]) (by tsrfact [h3]) (by tsg32n [h13])
        (by tsg32n [h14]) he hσ (by omega) hL hB $$ HC HΦ
      unfold nmS; iframe
    have u4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
    have u5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
    have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
    have u0 : (f .GPR)[0]! = BitVec.ofNat 64 k := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h3]
      exact tsn_dec1 k
    have u13 : gpr32 f 13 = BitVec.ofNat 32 e := by tsg32n [h13]
    have u14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by tsg32n [h14]
    simp only [gpr32] at u13 u14
    clear hgpr
    generalize hGx : f .GPR = Gx at *
    xstep Hc
    iapply ih f (by omega) hcfg hrip (by tsrfact [u4]) (by tsrfact [u5]) (by tsrfact [u12])
      (by tsrfact [u0]) (by tsg32n [u13]) (by tsg32n [u14]) $$ HC HΦ
    unfold nmS; iframe

theorem tsn_tk0 (L : List Byte) (i n : Nat) (h : i + n < L.length) (hz : L.getD (i + n) 0 = 0) :
    (L.drop i).take (n + 1) = (L.drop i).take n ++ [0] := by
  rw [List.take_add_one, List.getElem?_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hz
  simp only [Option.getD_some] at hz
  rw [List.getElem?_eq_getElem (by omega), hz]; rfl

variable [SafeJIT.Holds atoi_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x4064f1`: the exponent `e = atoi(buf + c)` after the `'e'`, then the trim loop. -/
theorem tn_4f1 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ c n K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4064f1#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h1 : gpr32 f 1 = BitVec.ofNat 32 c)
    (h3 : gpr32 f 3 = BitVec.ofNat 32 K)
    (hσ : σ ≤ 1) (hK : K ≤ 30) (hc : 48 + c + n < 96) (hz : L.getD (48 + c + n) 0 = 0)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h1 h3
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  xstep Hc
  have a1 : (f .GPR)[1]! = BitVec.ofNat 64 c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, hG, h1]
    exact tsn_sx_ofNat _ (by omega)
  have a3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [h3]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc
  have b0 : (f .GPR)[0]! = sp - 216 + 48#64 := by tsrfact [a4]
  have b1 : (f .GPR)[1]! = BitVec.ofNat 64 c := by tsrfact [a1]
  have b3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [a3]
  have b4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
  have b12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [a12]
  clear hgpr
  generalize hGb : f .GPR = Gb at *
  xstep Hc
  xstep Hc
  have e4 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [b4]
  have e5 : (f .GPR)[5]! = sp - 120 := by tsrfact [b5]
  have e7 : (f .GPR)[7]! = sp - 216 + BitVec.ofNat 64 (48 + c) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b0, b1]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [b12]
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 K := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hGb, b3]
    exact tsn_sx_ofNat _ (by omega)
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406505#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [e4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have f4 : (f .GPR)[4]! = sp - 224 := by tsrfact [e4]
  have f5 : (f .GPR)[5]! = sp - 120 := by tsrfact [e5]
  have f7 : (f .GPR)[7]! = sp - 216 + BitVec.ofNat 64 (48 + c) := by tsrfact [e7]
  have f12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [e12]
  have f3 : (f .GPR)[3]! = BitVec.ofNat 64 K := by tsrfact [e3]
  clear hgpr
  have hW := tsWx_ge nj
  ihave ⟨Hd, HkL⟩ := tsn_subr L (48 + c) (n + 1) (by omega) $$ Hl
  rw [tsn_tk0 L (48 + c) n (by omega) hz]
  ihave ⟨Hs, Hs6⟩ := (slots_split (a := sp - 1808) (b := sp - 272) 192 6 (by bv_omega)).1 $$ Hs
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdg, Hsd⟩
  have S := atoi_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (dq := .own 1)
    (ps := rwPerm) (str := (L.drop (48 + c)).take n) hcfg hrip rfl rfl
  rw [f4, f7, show sp - 224 - 48 = sp - 272 by bv_omega] at S
  iapply S $$ Ht Hs6 He Hd Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs6, He, Hd⟩ Hr
  ihave Hl := HkL $$ [Hd]
  · iexact Hd
  ihave Hr := ts_slot1 $$ Hr
  ihave Hs := slots_cat 192 6 (by bv_omega) $$ Hs Hs6
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os; iframe
  have g4 : (f2 .GPR)[4]! = sp - 216 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = sp - 120 := (hk2 5 (by decide)).trans f5
  have g12 : (f2 .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := (hk2 12 (by decide)).trans f12
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 K := (hk2 3 (by decide)).trans f3
  clear S hk2 h42
  generalize hGf : f2 .GPR = G2 at *
  rw [hra1] at hrip2
  xstep Hc
  xstep Hc
  xstep Hc
  iapply tn_51e (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) σ (BitVec.setWidth 32 G2[0]!).toNat
    hpr' hsl hal (by omega) hσ hL hB K f2 hK hcfg hrip (by tsrfact [g4]) (by tsrfact [g5])
    (by tsrfact [g12]) (by tsrfact [g3])
    (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32, hGf]
        apply BitVec.eq_of_toNat_eq; simp)
    (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32, hGf]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
