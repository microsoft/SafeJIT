import SafeJIT.X86.Sep.SetElemGrow
import SafeJIT.X86.Sep.SetElemErr

set_option linter.unusedSectionVars false
/-! `rt_set_elem`'s index paths: an `int32` or a numeric index, bounds checks, then store,
fill or grow. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem se_ult (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a < BitVec.ofNat 32 b) ↔ a < b := by
  rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem se_usub (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b) = decide (a < b) := by
  simp [BitVec.usubOverflow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem se_ja (a k : Nat) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 k)) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 k == 0) = 0#1) ↔ k < a := by
  have key : ∀ x y : BitVec 32, (BitVec.ofBool (x.usubOverflow y) = 0#1 ∧
      BitVec.ofBool (x - y == 0) = 0#1) ↔ y < x := by intro x y; bv_decide
  rw [key, BitVec.lt_def]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk]

theorem se_z64 (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem se_rejoin {sp : Addr} {nj : Nat} {w : BitVec 64} (hsl : 8 * seWx nj ≤ sp.toNat) :
    ⊢ slots (sp - 48 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ bytesAt (sp - 48) rwPerm (qword w) -∗
      slots (sp - 48 + 8) 1 -∗ slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) := by
  iintro A B B2
  ihave B := ge_slot $$ B
  ihave B := slots_cat 1 1 (by bv_omega) $$ B B2
  iapply (se_split hsl).2; iframe

set_option hygiene false in
/-- A register fact `h : F[i]! = v` carried across steps that only set other registers. -/
local macro "se_keep" h:ident : tactic => `(tactic|
  first | (rw [hgpr]; exact $h) | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, $h:ident]))

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds js_error_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407d0f`: a non-negative index `i` into the array `p`: store in place, fill up to `i`, grow,
or throw if `i` is too large. -/
theorem se_idx {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr} {i : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407d0f#64) (hi : i < 2 ^ 32)
    (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 i) (h14 : (f .GPR)[14]! = Gr[14]!)
    (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk Gr[2]! -∗ codeAt 0x407c50#64 seElCode -∗ □ objAt p .arr -∗
      rtWorld -∗ seFr sp Gr -∗ slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv #Hc #Ha HW Fr Hs HJ Hra K
  ihave ⟨%os, %vs, Hraw, Hvs, Hos, HS, HE, HA, Hcl⟩ := rtWorld_arrA $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%cap, %d, %rest, %⟨hlc, hc0, hcap⟩, Hal, Hacap, Hpad, Hd, Hdm⟩
  have q12 : gpr32 f 12 = BitVec.ofNat 32 i := by rw [gpr32, h12]; exact se_w32 i
  generalize hF : f .GPR = F0 at *
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals pl_noniris (try (rw [h3]))
  all_goals pl_noniris pside
  have q12 : gpr32 f 12 = BitVec.ofNat 32 i := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]; exact se_w32 i
  have q2 : gpr32 f 2 = BitVec.ofNat 32 vs.length := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e1 := hgpr
  xstep Hc
  xstep Hc
  rw [q12, q2, se_usub i vs.length hi (by omega)] at hcf hrip
  by_cases hil : i < vs.length
  · rw [decide_eq_true hil, if_neg (by decide)] at hrip
    unfold mblock
    icases Hdm with ⟨%hdm, Hdh, Hdp, Hdb⟩
    ihave ⟨Hel, Hbc⟩ := arr_set vs rest i d hil $$ Hdb
    rw [ptsN_eq_bytes 8 (p + 16#64) d]
    xstep Hc with Hd (v := d)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, e1, h3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris pside
    rw [← ptsN_eq_bytes 8 (p + 16#64) d, ← ptsN_eq_bytes 4 (p + 4#64)]
    have gs : ∀ j, j ≠ 7 → j ≠ 2 → (f .GPR)[j]! = F0[j]! := by
      intro j h7 h2; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
    have g7 : (f .GPR)[7]! = d := by simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    iapply (se_store (i := i) hpr' hcfg hsl hrip hi ((gs 4 (by decide) (by decide)).trans h4)
      ((gs 5 (by decide) (by decide)).trans h5) g7 ((gs 12 (by decide) (by decide)).trans h12)
      ((gs 14 (by decide) (by decide)).trans h14) ((gs 15 (by decide) (by decide)).trans h15)) $$ Hc Hel
      [Hbc Hal Hacap Hpad Hd Hdh Hdp Hvs Hcl Hos HS HE HA] Fr Hs HJ Hra K
    · iintro Hw
      ihave Hdb := Hbc $$ Hw
      iapply Hcl $$ [-Hos HS HE HA] Hos HS HE HA
      unfold arrBody arrRaw
      iexists vs.set i Gr[2]!
      isplitl [Hal Hacap Hpad Hd Hdh Hdp Hdb]
      · iexists cap, d, rest
        rw [List.length_set]
        isplitr; · ipureintro; exact ⟨hlc, hc0, hcap⟩
        iframe; unfold mblock; iframe; ipureintro
        refine ⟨hdm.1, hdm.2.1, hdm.2.2.1, ?_⟩
        rw [← hdm.2.2.2]; simp [wordsBytes_length]
      iapply (valOks_set vs i Gr[2]! hil)
      iframe; iexact Hv
  · rw [decide_eq_false hil, if_pos (by decide)] at hrip
    have q12 : gpr32 f 12 = BitVec.ofNat 32 i := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]; exact se_w32 i
    xstep Hc
    xstep Hc
    rw [q12] at hrip
    have hR : ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
        ptsN (p + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (p + 12#64) 4 -∗
        ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
        ([∗list] v ∈ vs, valOk v) -∗ arrBody p := by
      iintro Hal Hacap Hpad Hd Hdm Hvs
      unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists cap, d, rest
      isplitr; · ipureintro; exact ⟨hlc, hc0, hcap⟩
      iframe
    rw [← ptsN_eq_bytes 4 (p + 4#64)]
    by_cases hbig : 99999999 < i
    · rw [if_pos ((se_ja i 99999999 hi (by decide)).2 hbig)] at hrip
      ihave Hb := hR $$ Hal Hacap Hpad Hd Hdm Hvs
      ihave HW := Hcl $$ Hb Hos HS HE HA
      iapply (se_cst (Or.inr ⟨rfl, rfl⟩) seBig_msg (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hcfg hsl hal hrip ?_) $$ HC HΦ Hc Hs HW
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    rw [if_neg (fun h => hbig ((se_ja i 99999999 hi (by decide)).1 h))] at hrip
    have e2 := hgpr
    rw [ptsN_eq_bytes 4 (p + 8#64)]
    xstep Hc with Hacap (v := BitVec.ofNat 32 cap)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, e2, e1, h3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris pside
    have e3 := hgpr
    rw [ptsN_eq_bytes 8 (p + 16#64) d]
    xstep Hc with Hd (v := d)
    all_goals pl_noniris (try (simp (disch := decide) only [hgpr, e3, e2, e1, h3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals pl_noniris pside
    rw [← ptsN_eq_bytes 8 (p + 16#64) d, ← ptsN_eq_bytes 4 (p + 8#64)]
    have q12 : gpr32 f 12 = BitVec.ofNat 32 i := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e3, e2, h12]; exact se_w32 i
    have q13 : gpr32 f 13 = BitVec.ofNat 32 cap := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3]
      rw [se_z64 cap (by omega)]; exact se_w32 cap
    have e4 := hgpr
    xstep Hc
    xstep Hc
    rw [q12, q13, se_usub i cap hi (by omega)] at hrip
    have gs : ∀ j, j ≠ 7 → j ≠ 13 → j ≠ 2 → (f .GPR)[j]! = F0[j]! := by
      intro j h7 h13 h2; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h13),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
    have g7 : (f .GPR)[7]! = d := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    have g2 : (f .GPR)[2]! = BitVec.ofNat 64 vs.length := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact se_z64 _ (by omega)
    have g13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact se_z64 _ (by omega)
    unfold mblock
    icases Hdm with ⟨%hdm, Hdh, Hdp, Hdb⟩
    have hli : vs.length ≤ i := by omega
    by_cases hic : i < cap
    · rw [decide_eq_true hic, if_pos (by decide)] at hrip
      iapply (se_fill (vs := vs) (rest := rest) (cap := cap) (i := i) hpr' hcfg hsl hrip hli hic hcap
        hdm.2.2.2 ⟨hdm.1, hdm.2.1, hdm.2.2.1⟩ g2 ((gs 3 (by decide) (by decide) (by decide)).trans h3)
        ((gs 4 (by decide) (by decide) (by decide)).trans h4) ((gs 5 (by decide) (by decide) (by decide)).trans h5)
        g7 ((gs 12 (by decide) (by decide) (by decide)).trans h12)
        ((gs 14 (by decide) (by decide) (by decide)).trans h14) ((gs 15 (by decide) (by decide) (by decide)).trans h15))
        $$ Hc Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs Hv [Hcl Hos HS HE HA] Fr Hs HJ Hra K
      iintro Hb
      iapply Hcl $$ Hb Hos HS HE HA
    · rw [decide_eq_false hic, if_neg (by decide)] at hrip
      iapply (se_grow (vs := vs) (rest := rest) (cap := cap) (i := i) (os := os) hpr' hcfg hsl hrip hli
        (by omega) hc0 (by omega) hdm.2.2.2 ⟨hdm.1, hdm.2.1, hdm.2.2.1⟩
        ((gs 3 (by decide) (by decide) (by decide)).trans h3)
        ((gs 4 (by decide) (by decide) (by decide)).trans h4) ((gs 5 (by decide) (by decide) (by decide)).trans h5)
        g7 ((gs 12 (by decide) (by decide) (by decide)).trans h12) g13
        ((gs 14 (by decide) (by decide) (by decide)).trans h14) ((gs 15 (by decide) (by decide) (by decide)).trans h15))
        $$ HC HΦ Hv Hc Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs Hcl Hos HS HE HA Fr Hs HJ Hra K

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407d08`: an `int32` index: negative throws, otherwise on to `se_idx`. -/
theorem se_int {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr} {x : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407d08#64)
    (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!)
    (h6 : (f .GPR)[6]! = x) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk Gr[2]! -∗ codeAt 0x407c50#64 seElCode -∗ □ objAt p .arr -∗
      rtWorld -∗ seFr sp Gr -∗ slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv #Hc #Ha HW Fr Hs HJ Hra K
  have q0 : gpr32 f 6 = BitVec.setWidth 32 x := by rw [gpr32, h6]
  generalize hF : f .GPR = F0 at *
  xstep Hc
  rw [q0] at hgpr
  have q6 : gpr32 f 6 = BitVec.setWidth 32 x := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  xstep Hc
  xstep Hc
  rw [q6] at hrip
  have g : ∀ j, j ≠ 12 → (f .GPR)[j]! = F0[j]! := by
    intro j h; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h)]
  by_cases hm : (BitVec.setWidth 32 x).msb = true
  · rw [hm, if_pos (by decide)] at hrip
    iapply (se_cst (Or.inl ⟨rfl, rfl⟩) seIdx_msg (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hcfg hsl hal hrip ((g 4 (by decide)).trans h4)) $$ HC HΦ Hc Hs HW
  · rw [show (BitVec.setWidth 32 x).msb = false by simpa using hm, if_neg (by decide)] at hrip
    have h12 : (f .GPR)[12]! = BitVec.ofNat 64 (BitVec.setWidth 32 x).toNat := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    iapply (se_idx (i := (BitVec.setWidth 32 x).toNat) hpr' hcfg hsl hal hrip (BitVec.isLt _)
      ((g 3 (by decide)).trans h3) ((g 4 (by decide)).trans h4) ((g 5 (by decide)).trans h5) h12
      ((g 14 (by decide)).trans h14) ((g 15 (by decide)).trans h15))
      $$ HC HΦ Hv Hc Ha HW Fr Hs HJ Hra K

variable [SafeJIT.Holds to_number_spec.Stmt]

set_option hygiene false in
local macro "se_c" : tactic => `(tactic|
  (iapply (se_cst (Or.inl ⟨rfl, rfl⟩) seIdx_msg (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hcfg hsl hal hrip (by se_keep h4F)) $$ HC HΦ Hc [A B B2] HW
   iapply (se_rejoin hsl) $$ A B B2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407cbc`: a non-`int32` index: `to_number`, then the range and integrality checks. -/
theorem seEl_num {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr} {x : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407cbc#64)
    (h3 : (f .GPR)[3]! = p) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = Gr[2]!)
    (h6 : (f .GPR)[6]! = x) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk Gr[2]! -∗ □ valOk x -∗ codeAt 0x407c50#64 seElCode -∗
      □ objAt p .arr -∗ rtWorld -∗ seFr sp Gr -∗ slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗
      joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ seElK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv #Hx #Hc #Ha HW Fr Hs HJ Hra K
  ihave #Hl := ge_lim $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨A, B⟩ := (se_split hsl).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, B2⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  have hs8' : F0[4]! - 8#64 = sp - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407cc4#64 := ⟨_, rfl⟩
  xstep Hc
  have e1 := hgpr
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals pl_noniris (try (rw [hs8]))
  all_goals pl_noniris (try (rw [hs8']))
  all_goals pl_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = F0[i]! := by
    intro i h0 h1; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7c : (f .GPR)[7]! = x := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
  have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold seWx at hsl; bv_omega)
  rw [h4c, h7c] at M
  iapply M $$ HC HΦ Hx A HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
  subst hra1
  have k : ∀ j ∈ [3, 5, 14, 15], (f3 .GPR)[j]! = F0[j]! := by
    intro j hj
    have hj' : j ∈ calleeSaved := by simp [calleeSaved] at hj ⊢; omega
    rw [hk3 j hj', g j (by simp at hj; omega) (by simp at hj; omega)]
  have h3F := (k 3 (by simp)).trans h3
  have h5F := (k 5 (by simp)).trans h5
  have h14F := (k 14 (by simp)).trans h14
  have h15F := (k 15 (by simp)).trans h15
  have h4F : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  clear M hk3 g hgpr h4c h7c hs8 hs8' e1 hrip h43 k h3 h4 h5 h14 h15 h6
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · se_c
  xstep Hc with Hl (v := 0x41efffffffe00000#64)
  all_goals pl_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  xstep Hc
  xstep Hc
  split at hrip
  · se_c
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · se_c
  xstep Hc
  split at hrip
  · have h12 : (f3 .GPR)[12]! = BitVec.ofNat 64 (f3 .GPR)[12]!.toNat := by simp
    have hi : (f3 .GPR)[12]!.toNat < 2 ^ 32 := by
      simp (disch := decide) only [hgpr, e0, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp [BitVec.toNat_setWidth]; omega
    iapply (se_idx (i := (f3 .GPR)[12]!.toNat) hpr' hcfg hsl hal hrip hi (by se_keep h3F) (by se_keep h4F)
      (by se_keep h5F) h12 (by se_keep h14F) (by se_keep h15F))
      $$ HC HΦ Hv Hc Ha HW Fr [A B B2] HJ Hra K
    iapply (se_rejoin hsl) $$ A B B2
  · se_c

end heap
end SafeJIT.X86.Sep
