import SafeJIT.X86.Sep.ToStrNum9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the scan of the `"%.*e"` output into significant digits. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt]

/-- The scan state at `0x4064e1`: `rcx = i`, `ebx = K` digits so far. -/
abbrev tsnScan (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' pm : Perm) (nj : Nat)
    (Gr : Vector (BitVec 64) 16) (σ i : Nat) (B L : List Byte) : Prop :=
  ∀ (f : Regs) (L' : List Byte) (K : Nat), Cfg f → f .RIP = 0x4064e1#64 →
    (f .GPR)[4]! = sp - 216 → (f .GPR)[5]! = sp - 120 → (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ →
    (f .GPR)[1]! = BitVec.ofNat 64 i → gpr32 f 3 = BitVec.ofNat 32 K → K ≤ i → L'.length = 96 →
    (∀ j, 48 ≤ j → L'.getD j 0 = L.getD j 0) →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L' B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 8000000 in
/-- `0x4064d3`: keep `al` as the next digit unless it is the `'.'`. -/
theorem tn_4d3 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ i K : Nat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4064d3#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h5 : (f .GPR)[5]! = sp - 120) (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ)
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 i) (h3 : gpr32 f 3 = BitVec.ofNat 32 K)
    (hK : K < i) (hi : i ≤ 30) (hL : L.length = 96)
    (Hk : tsnScan E Φ sp ra dq' pm' pm nj Gr σ i B L) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h3
  xstep Hc
  xstep Hc
  split at hrip
  · iapply Hk f L K hcfg hrip (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h12]) (by tsrfact [h1])
      (by tsg32n [h3]) (by omega) hL (fun _ _ => rfl) $$ HC HΦ
    unfold nmS; iframe
  have h3' : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by rw [hgpr]; exact h3
  xstep Hc
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 K := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, h3']
    exact tsn_sx_ofNat K (by omega)
  have a3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [h3]
  have a1 : (f .GPR)[1]! = BitVec.ofNat 64 i := by tsrfact [h1]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc
  have b3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 (K + 1) := by
    tsg32n [hGa, a3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have b2 : (f .GPR)[2]! = BitVec.ofNat 64 K := by tsrfact [a2]
  have b1 : (f .GPR)[1]! = BitVec.ofNat 64 i := by tsrfact [a1]
  have b4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
  have b12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [a12]
  clear hgpr
  generalize hGb : f .GPR = Gb at *
  obtain ⟨w, hw⟩ : ∃ w : BitVec 8, w = BitVec.setWidth 8 Gb[0]! := ⟨_, rfl⟩
  xstep Hc with Hl writes (tsPut L (16 + K) 1 w)
  all_goals try (subst hw; tsbside (16 + K) [b4, b2])
  iapply Hk f (tsPut L (16 + K) 1 w) (K + 1) hcfg hrip (by rw [hgpr]; exact b4) (by rw [hgpr]; exact b5)
    (by rw [hgpr]; exact b12) (by rw [hgpr]; exact b1) (by simp only [gpr32, hgpr]; exact b3) (by omega)
    (by rw [tsPut_length (by omega)]; exact hL)
    (fun j hj => by rw [tsPut_getD (by omega), if_neg (by omega)]) $$ HC HΦ
  unfold nmS; iframe

theorem tsn_le1 (g : Nat → Byte) : leBytes 1 g = g 0 := by
  simp only [leBytes]
  apply BitVec.eq_of_toNat_eq
  first | simp [HAppend.hAppend, BitVec.append, BitVec.toNat_append] | rfl | decide

theorem tsn_ldb (G : Vector (BitVec 64) 16) (g : Nat → Byte) :
    BitVec.setWidth 8 (G.set! 0 (BitVec.setWidth 64 (leBytes 1 g)))[Functions.RAX]! = g 0 := by
  simp (disch := decide) only [show Functions.RAX = 0 from rfl, vector_set!_getElem!_self]
  simp only [leBytes]
  apply BitVec.eq_of_toNat_eq
  first | simp [HAppend.hAppend, BitVec.append, BitVec.toNat_append] | rfl | decide

theorem tsn_bz (x y : BitVec 8) : (BitVec.ofBool (x - y == 0) = 0#1) ↔ x ≠ y := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := fun h' => h (by bv_omega)
    rw [show (x - y == 0) = false from beq_eq_false_iff_ne.mpr this]; simp [h]

set_option maxHeartbeats 8000000 in
/-- `0x4064e1`: load the next character; stop at the `'e'` (at `Ee` at the latest) and parse
the exponent with `atoi`, else go on with `0x4064d3`. -/
theorem tn_4e1 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {B : List Byte} (σ Ee len : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hσ : σ ≤ 1)
    (hB : B.length = 64) (hE : Ee < len) (hlen : len ≤ 30) :
    ∀ (m i : Nat) (L : List Byte), i + m = Ee → L.getD (48 + Ee) 0 = 0x65#8 → L.getD (48 + len) 0 = 0 →
      tsnScan E Φ sp ra dq' pm' pm nj Gr σ i B L := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i L hm hEe hz f L' K hcfg hrip h4 h5 h12 h1 h3 hK hL hLL
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h3
  xstep Hc
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h1]
    rw [BitVec.ofNat_add]
  have a3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [h3]
  have a1 : (f .GPR)[1]! = BitVec.ofNat 64 i := by tsrfact [h1]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have a12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc with Hl (v := leBytes 1 fun j => L'.getD (48 + i + j) 0)
  all_goals try tsbside (48 + i) [a4, a2]
  xstep Hc
  xstep Hc
  rw [tsn_ldb, Nat.add_zero] at hrip
  have hLi : L'.getD (48 + i) 0 = L.getD (48 + i) 0 := hLL _ (by omega)
  by_cases hEi : L'.getD (48 + i) 0 = 0x65#8
  · rw [if_neg (by rw [tsn_bz]; exact fun h => h hEi)] at hrip
    have c1 : BitVec.setWidth 32 (f .GPR)[1]! = BitVec.ofNat 32 i := by
      tsg32n [a1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have c3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [a3]
    have c4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
    have c5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
    have c12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [a12]
    clear hgpr
    generalize hGc : f .GPR = Gc at *
    xstep Hc
    iapply tn_4f1 (B := B) (L := L') (ra := ra) (dq' := dq') (Gr := Gr) σ (i + 1) (len - (i + 1)) K
      hpr' hsl hal hcfg hrip (by tsrfact [c4]) (by tsrfact [c5]) (by tsrfact [c12])
      (by tsg32n [hGc, c1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
      (by tsg32n [hGc, c3]) hσ (by omega) (by omega)
      (by rw [show 48 + (i + 1) + (len - (i + 1)) = 48 + len by omega, hLL _ (by omega)]; exact hz)
      hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_pos (by rw [tsn_bz]; exact hEi)] at hrip
  have hiE : i < Ee := by
    rcases Nat.lt_or_ge i Ee with h | h
    · exact h
    · exfalso; apply hEi; rw [show i = Ee by omega, hLL _ (by omega)]; exact hEe
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 (i + 1) := by tsrfact [a2]
  have c3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 K := by tsg32n [a3]
  have c4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
  have c5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a5]
  have c12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [a12]
  clear hgpr
  generalize hGc : f .GPR = Gc at *
  xstep Hc
  iapply tn_4d3 (B := B) (L := L') (ra := ra) (dq' := dq') (Gr := Gr) σ (i + 1) K hcfg hrip
    (by tsrfact [c4]) (by tsrfact [c5]) (by tsrfact [c12]) (by tsrfact [c2]) (by tsg32n [hGc, c3])
    (by omega) (by omega) hL
    (ih (m - 1) (by omega) (i + 1) L' (by omega) (by rw [hLL _ (by omega)]; exact hEe)
      (by rw [hLL _ (by omega)]; exact hz)) $$ HC HΦ
  unfold nmS; iframe

theorem tsn_bz1 (x y : BitVec 8) : (BitVec.ofBool (x - y == 0) = 1#1) ↔ x = y := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := fun h' => h (by bv_omega)
    rw [show (x - y == 0) = false from beq_eq_false_iff_ne.mpr this]; simp [h]

set_option maxHeartbeats 8000000 in
/-- `0x4064bd`: `al = buf[s]` is the first digit (after the sign, `s = σ`) or the `'e'`. -/
theorem tn_4bd {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ Ee len : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4064bd#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (L.getD (48 + σ) 0))
    (h1 : gpr32 f 1 = BitVec.ofNat 32 (σ + 1)) (h2 : gpr32 f 2 = BitVec.ofNat 32 σ)
    (hσ : σ ≤ 1) (hσE : σ ≤ Ee) (hE : Ee < len) (hlen : len ≤ 30)
    (hEe : L.getD (48 + Ee) 0 = 0x65#8) (hz : L.getD (48 + len) 0 = 0)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  simp only [gpr32, hG] at h1 h2
  have h0' : BitVec.setWidth 8 G0[Functions.RAX]! = L.getD (48 + σ) 0 := by
    rw [show Functions.RAX = 0 from rfl, h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [h0'] at hrip
  by_cases hEi : L.getD (48 + σ) 0 = 0x65#8
  · rw [if_pos (by rw [tsn_bz1]; exact hEi)] at hrip
    xstep Hc
    xstep Hc
    iapply tn_4f1 (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) σ (σ + 1) (len - (σ + 1)) 0
      hpr' hsl hal hcfg hrip (by tsrfact [h4]) (by tsrfact [h5]) (by tsrfact [h12])
      (by tsg32n [hG, h1]) (by tsg32n []; rfl) hσ (by omega) (by omega)
      (by rw [show 48 + (σ + 1) + (len - (σ + 1)) = 48 + len by omega]; exact hz) hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_bz1]; exact hEi)] at hrip
  have hσE' : σ < Ee := by
    rcases Nat.lt_or_ge σ Ee with h | h
    · exact h
    · exfalso; apply hEi; rw [show σ = Ee by omega]; exact hEe
  have p2 : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 σ := by rw [hgpr]; exact h2
  xstep Hc
  xstep Hc
  have d2 : BitVec.setWidth 32 (f .GPR)[2]! = BitVec.ofNat 32 (σ + 1) := by
    tsg32n [p2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have d3 : BitVec.setWidth 32 (f .GPR)[3]! = BitVec.ofNat 32 0 := by tsg32n []; rfl
  have d4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have d5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h5]
  have d12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by tsrfact [h12]
  clear hgpr
  generalize hGd : f .GPR = Gd at *
  xstep Hc
  xstep Hc
  iapply tn_4d3 (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) σ (σ + 1) 0 hcfg hrip
    (by tsrfact [d4]) (by tsrfact [d5]) (by tsrfact [d12])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32, hGd, d2]
        exact tsn_sx_ofNat _ (by omega))
    (by tsg32n [hGd, d3]) (by omega) (by omega) hL
    (tn_4e1 σ Ee len hpr' hsl hal hσ hB hE hlen (Ee - (σ + 1)) (σ + 1) L (by omega) hEe hz) $$ HC HΦ
  unfold nmS; iframe

set_option maxHeartbeats 8000000 in
/-- `0x4064a1`: the `"%.*e"` output in `buf` (an `'e'` at `Ee`, NUL at `len`): copy the sign,
collect the significant digits and parse the exponent. -/
theorem tn_4a1 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (Ee len : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4064a1#64) (h4 : (f .GPR)[4]! = sp - 216)
    (hE : Ee < len) (hlen : len ≤ 30)
    (hEe : L.getD (48 + Ee) 0 = 0x65#8) (hz : L.getD (48 + len) 0 = 0)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  xstep Hc with Hl (v := leBytes 1 fun j => L.getD (48 + j) 0)
  all_goals try tsbside 48 [h4]
  xstep Hc
  xstep Hc
  rw [tsn_ldb, Nat.add_zero] at hrip
  have a0 : (f .GPR)[0]! = BitVec.setWidth 64 (L.getD 48 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, tsn_le1]
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  by_cases hm : L.getD 48 0 = 0x2d#8
  · rw [if_pos (by rw [tsn_bz1]; exact hm)] at hrip
    have hE1 : 1 ≤ Ee := by
      rcases Nat.lt_or_ge 0 Ee with h | h
      · exact h
      · exfalso; rw [show Ee = 0 by omega, Nat.add_zero, hm] at hEe; exact absurd hEe (by decide)
    xstep Hc with Hb writes (tsPut B 0 1 0x2d#8)
    all_goals try tsbside 0 [a4, hB]
    xstep Hc with Hl (v := leBytes 1 fun j => L.getD (49 + j) 0)
    all_goals try tsbside 49 [a4]
    have b0 : (f .GPR)[0]! = BitVec.setWidth 64 (L.getD (48 + 1) 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, tsn_le1]
    have b4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
    clear hgpr
    generalize hGb : f .GPR = Gb at *
    iterate 5 xstep Hc
    iapply tn_4bd (B := tsPut B 0 1 0x2d#8) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) 1 Ee len
      hpr' hsl hal hcfg hrip (by tsrfact [b4]) (by tsrfact [b4]) (by tsrfact [b4]) (by tsrfact [b0])
      (by tsg32n []; rfl) (by tsg32n []; rfl) (by omega) hE1 hE hlen hEe hz hL
      (by rw [tsPut_length (by omega)]; exact hB) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_bz1]; exact hm)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  have q5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a4]
  xstep Hc
  iapply tn_4bd (B := B) (L := L) (ra := ra) (dq' := dq') (Gr := Gr) 0 Ee len hpr' hsl hal hcfg hrip
    (by tsrfact [a4]) (by tsrfact [q5]) (by tsrfact [q5]) (by tsrfact [a0]) (by tsg32n []; rfl)
    (by tsg32n []; rfl) (by omega) (by omega) hE hlen hEe hz hL hB $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
