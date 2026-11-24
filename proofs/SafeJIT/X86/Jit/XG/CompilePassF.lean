import SafeJIT.X86.Jit.XG.CompilePassJ
import SafeJIT.X86.Jit.XG.CompilePassL
import SafeJIT.X86.BridgeStack

/-! # `compile_pass`: the exit (`0x411963`: free the nine blocks, restore, return `r15`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

macro "xcps" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt]

/-- `free(x)` entered with the return address at `S - 8`. -/
theorem xcp_fr {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra S x : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a030#64) (h4 : (f .GPR)[4]! = S - 8#64) (h7 : (f .GPR)[7]! = x) :
    ⊢ textCode -∗ allocInv -∗ freeable x -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = S ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗ allocInv -∗
        bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HA ⟨%n, %bs, Hb⟩ Hr K
  rw [bytesOf_qword, ← h4, ← h7]
  have Fx := free_spec (E := E) (Φ := Φ) (n := n) (bs := bs) (ra := ra) (dq' := .own 1)
    (pm' := rwPerm) rfl hcfg (by rw [hrip]; try rfl)
  iapply Fx $$ Ht HA Hb Hr
  iintro %f' %⟨hc', hr', h4', hk⟩ HA Hr
  rw [← bytesOf_qword]
  iapply K $$ %f' %⟨hc', hr', by rw [h4', h4]; bv_omega, hk⟩ HA Hr

set_option maxHeartbeats 16000000 in
/-- `0x411963` → return: free `pc_map`, `head`, `buf`, `fix`, `stype`, `ssrc`, `ltype`, `pkind`, `parg` (the
`struct J` at `S + 0x30`), pop the frame and return `R` (`r15`). -/
theorem xcp_exit {E : CoPset} {Φ : Byte → IP} {g : Regs} {Gr0 : Vector (BitVec 64) 16} {S S0 ra : Addr}
    {dq : DFrac} {pm : Perm} {R : Addr} {x1 x2 x3 x4 x5 x6 x7 x8 x9 : Addr} (hpm : pm.r = true)
    (hcfg : Cfg g) (hrip : g .RIP = 0x411963#64) (h4 : (g .GPR)[4]! = S) (h15 : (g .GPR)[15]! = R)
    (hS : S0 = S + 552#64) (hG4 : Gr0[4]! = S0) :
    ⊢ codeAt 0x411957#64 xcpTail -∗ textCode -∗ allocInv -∗ slots (S - 8#64) 1 -∗
      ptsN (S + 0x48#64) (.own 1) rwPerm 8 x1 -∗ freeable x1 -∗
      ptsN (S + 0x1a0#64) (.own 1) rwPerm 8 x2 -∗ freeable x2 -∗
      ptsN (S + 0x38#64) (.own 1) rwPerm 8 x3 -∗ freeable x3 -∗
      ptsN (S + 0x50#64) (.own 1) rwPerm 8 x4 -∗ freeable x4 -∗
      ptsN (S + 0x170#64) (.own 1) rwPerm 8 x5 -∗ freeable x5 -∗
      ptsN (S + 0x178#64) (.own 1) rwPerm 8 x6 -∗ freeable x6 -∗
      ptsN (S + 0x180#64) (.own 1) rwPerm 8 x7 -∗ freeable x7 -∗
      ptsN (S + 0x1b0#64) (.own 1) rwPerm 8 x8 -∗ freeable x8 -∗
      ptsN (S + 0x1b8#64) (.own 1) rwPerm 8 x9 -∗ freeable x9 -∗
      ptsN (S0 - 48) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[14]! -∗ ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[15]! -∗
      bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f' ∧ (f' .GPR)[0]! = R⌝ -∗ allocInv -∗ slots (S - 8#64) 1 -∗
        ptsN (S + 0x48#64) (.own 1) rwPerm 8 x1 -∗ ptsN (S + 0x1a0#64) (.own 1) rwPerm 8 x2 -∗
        ptsN (S + 0x38#64) (.own 1) rwPerm 8 x3 -∗ ptsN (S + 0x50#64) (.own 1) rwPerm 8 x4 -∗
        ptsN (S + 0x170#64) (.own 1) rwPerm 8 x5 -∗ ptsN (S + 0x178#64) (.own 1) rwPerm 8 x6 -∗
        ptsN (S + 0x180#64) (.own 1) rwPerm 8 x7 -∗ ptsN (S + 0x1b0#64) (.own 1) rwPerm 8 x8 -∗
        ptsN (S + 0x1b8#64) (.own 1) rwPerm 8 x9 -∗ slots (S0 - 48) 6 -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HA Hs P1 F1 P2 F2 P3 F3 P4 F4 P5 F5 P6 F6 P7 F7 P8 F8 P9 F9 Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  generalize hG : g .GPR = G0 at *
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs
  rw [ptsN_eq_bytes 8 _ w0]
  have k0 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → G0[i]! = G0[i]! := fun _ _ _ _ _ _ => rfl
  have h40 := h4
  -- round 1: mov 0x48(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x48#64) x1]
  have hb : G0[4]! + 0x48#64 = S + 0x48#64 := by rw [h40]
  xstep Hc with P1 (v := x1)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX0 : f .GPR = X0 at *
  obtain ⟨ra0, hra0⟩ : ∃ v : BitVec 64, v = 0x41196d#64 := ⟨_, rfl⟩
  have hs1 : X0[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h40]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra0)
  all_goals try (rw [hs1])
  all_goals try (subst hra0; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F1 H0
  clear hcfg hrip
  iintro %f1 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra0] at hrip
  have k1 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f1 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k0 i a b c d h7
  have h41 := h4n
  clear hkn hgpr e1 hs1 hb k0 h40 h4n
  generalize hG1 : f1 .GPR = G1 at *
  -- round 2: mov 0x1a0(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x1a0#64) x2]
  have hb : G1[4]! + 0x1a0#64 = S + 0x1a0#64 := by rw [h41]
  xstep Hc with P2 (v := x2)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX1 : f .GPR = X1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41197a#64 := ⟨_, rfl⟩
  have hs1 : X1[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h41]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs1])
  all_goals try (subst hra1; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F2 H0
  clear hcfg hrip
  iintro %f2 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra1] at hrip
  have k2 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f2 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k1 i a b c d h7
  have h42 := h4n
  clear hkn hgpr e1 hs1 hb k1 h41 h4n
  generalize hG2 : f2 .GPR = G2 at *
  -- round 3: mov 0x38(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x38#64) x3]
  have hb : G2[4]! + 0x38#64 = S + 0x38#64 := by rw [h42]
  xstep Hc with P3 (v := x3)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX2 : f .GPR = X2 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x411984#64 := ⟨_, rfl⟩
  have hs1 : X2[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h42]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs1])
  all_goals try (subst hra2; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F3 H0
  clear hcfg hrip
  iintro %f3 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra2] at hrip
  have k3 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f3 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k2 i a b c d h7
  have h43 := h4n
  clear hkn hgpr e1 hs1 hb k2 h42 h4n
  generalize hG3 : f3 .GPR = G3 at *
  -- round 4: mov 0x50(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x50#64) x4]
  have hb : G3[4]! + 0x50#64 = S + 0x50#64 := by rw [h43]
  xstep Hc with P4 (v := x4)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX3 : f .GPR = X3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x41198e#64 := ⟨_, rfl⟩
  have hs1 : X3[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h43]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs1])
  all_goals try (subst hra3; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F4 H0
  clear hcfg hrip
  iintro %f4 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra3] at hrip
  have k4 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f4 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k3 i a b c d h7
  have h44 := h4n
  clear hkn hgpr e1 hs1 hb k3 h43 h4n
  generalize hG4 : f4 .GPR = G4 at *
  -- round 5: mov 0x170(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x170#64) x5]
  have hb : G4[4]! + 0x170#64 = S + 0x170#64 := by rw [h44]
  xstep Hc with P5 (v := x5)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX4 : f .GPR = X4 at *
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x41199b#64 := ⟨_, rfl⟩
  have hs1 : X4[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h44]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra4)
  all_goals try (rw [hs1])
  all_goals try (subst hra4; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F5 H0
  clear hcfg hrip
  iintro %f5 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra4] at hrip
  have k5 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f5 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k4 i a b c d h7
  have h45 := h4n
  clear hkn hgpr e1 hs1 hb k4 h44 h4n
  generalize hG5 : f5 .GPR = G5 at *
  -- round 6: mov 0x178(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x178#64) x6]
  have hb : G5[4]! + 0x178#64 = S + 0x178#64 := by rw [h45]
  xstep Hc with P6 (v := x6)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX5 : f .GPR = X5 at *
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x4119a8#64 := ⟨_, rfl⟩
  have hs1 : X5[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h45]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra5)
  all_goals try (rw [hs1])
  all_goals try (subst hra5; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F6 H0
  clear hcfg hrip
  iintro %f6 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra5] at hrip
  have k6 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f6 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k5 i a b c d h7
  have h46 := h4n
  clear hkn hgpr e1 hs1 hb k5 h45 h4n
  generalize hG6 : f6 .GPR = G6 at *
  -- round 7: mov 0x180(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x180#64) x7]
  have hb : G6[4]! + 0x180#64 = S + 0x180#64 := by rw [h46]
  xstep Hc with P7 (v := x7)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX6 : f .GPR = X6 at *
  obtain ⟨ra6, hra6⟩ : ∃ v : BitVec 64, v = 0x4119b5#64 := ⟨_, rfl⟩
  have hs1 : X6[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h46]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra6)
  all_goals try (rw [hs1])
  all_goals try (subst hra6; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F7 H0
  clear hcfg hrip
  iintro %f7 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra6] at hrip
  have k7 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f7 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k6 i a b c d h7
  have h47 := h4n
  clear hkn hgpr e1 hs1 hb k6 h46 h4n
  generalize hG7 : f7 .GPR = G7 at *
  -- round 8: mov 0x1b0(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x1b0#64) x8]
  have hb : G7[4]! + 0x1b0#64 = S + 0x1b0#64 := by rw [h47]
  xstep Hc with P8 (v := x8)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX7 : f .GPR = X7 at *
  obtain ⟨ra7, hra7⟩ : ∃ v : BitVec 64, v = 0x4119c2#64 := ⟨_, rfl⟩
  have hs1 : X7[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h47]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra7)
  all_goals try (rw [hs1])
  all_goals try (subst hra7; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F8 H0
  clear hcfg hrip
  iintro %f8 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra7] at hrip
  have k8 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f8 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k7 i a b c d h7
  have h48 := h4n
  clear hkn hgpr e1 hs1 hb k7 h47 h4n
  generalize hG8 : f8 .GPR = G8 at *
  -- round 9: mov 0x1b8(%rsp),%rdi; call free
  rw [ptsN_eq_bytes 8 (S + 0x1b8#64) x9]
  have hb : G8[4]! + 0x1b8#64 = S + 0x1b8#64 := by rw [h48]
  xstep Hc with P9 (v := x9)
  all_goals try (rw [hb])
  all_goals try pside
  have e1 := hgpr
  generalize hX8 : f .GPR = X8 at *
  obtain ⟨ra8, hra8⟩ : ∃ v : BitVec 64, v = 0x4119cf#64 := ⟨_, rfl⟩
  have hs1 : X8[4]! - 8 = S - 8#64 := by rw [e1]; xcps; rw [h48]; rfl
  xstep Hc with H0 writes (bytesOf 8 ra8)
  all_goals try (rw [hs1])
  all_goals try (subst hra8; mside)
  iapply xcp_fr (S := S) hcfg hrip (by rw [hgpr]; xcps; exact hs1) (by rw [hgpr, e1]; xcps) $$ Ht HA F9 H0
  clear hcfg hrip
  iintro %f9 %⟨hcfg, hrip, h4n, hkn⟩ HA H0
  rw [hra8] at hrip
  have k9 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f9 .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hkn i a b c d, hgpr, e1]; xcps
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm d), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    all_goals exact k8 i a b c d h7
  have h49 := h4n
  clear hkn hgpr e1 hs1 hb k8 h48 h4n
  generalize hG9 : f9 .GPR = G9 at *
  -- add $0x1f8,%rsp; mov %r15,%rax; pop ×6; ret
  rw [ptsN_eq_bytes 8 (S0 - 48) Gr0[3]!, ptsN_eq_bytes 8 (S0 - 40) Gr0[5]!, ptsN_eq_bytes 8 (S0 - 32) Gr0[12]!,
    ptsN_eq_bytes 8 (S0 - 24) Gr0[13]!, ptsN_eq_bytes 8 (S0 - 16) Gr0[14]!, ptsN_eq_bytes 8 (S0 - 8) Gr0[15]!]
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = S0 - 48 := by rw [hgpr]; xcps; rw [h49]; subst hS; bv_omega
  have r0 : (f .GPR)[0]! = R := by
    rw [hgpr]; xcps; rw [k9 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = G0[i]! := by
    intro i a b c d h7; rw [hgpr]
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm a), vector_set!_getElem!_ne _ _ _ _ (Ne.symm d)]
    exact k9 i a b c d h7
  clear hgpr k9
  generalize hG8 : f .GPR = G8 at *
  have hp1 : S0 - 48 + 8 = S0 - 40 := by bv_omega
  have hp2 : S0 - 40 + 8 = S0 - 32 := by bv_omega
  have hp3 : S0 - 32 + 8 = S0 - 24 := by bv_omega
  have hp4 : S0 - 24 + 8 = S0 - 16 := by bv_omega
  have hp5 : S0 - 16 + 8 = S0 - 8 := by bv_omega
  have hp6 : S0 - 8 + 8 = S0 := by bv_omega
  xstep Hc with Q3 (v := Gr0[3]!)
  all_goals try (simp only [r4])
  all_goals try mside
  xstep Hc with Q5 (v := Gr0[5]!)
  all_goals try (simp only [r4, hp1])
  all_goals try mside
  xstep Hc with Q12 (v := Gr0[12]!)
  all_goals try (simp only [r4, hp1, hp2])
  all_goals try mside
  xstep Hc with Q13 (v := Gr0[13]!)
  all_goals try (simp only [r4, hp1, hp2, hp3])
  all_goals try mside
  xstep Hc with Q14 (v := Gr0[14]!)
  all_goals try (simp only [r4, hp1, hp2, hp3, hp4])
  all_goals try mside
  xstep Hc with Q15 (v := Gr0[15]!)
  all_goals try (simp only [r4, hp1, hp2, hp3, hp4, hp5])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (simp only [r4, hp1, hp2, hp3, hp4, hp5, hp6])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr0 S0 ra f ∧ (f .GPR)[0]! = R := by
    refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
    · rw [hgpr]; xcps; rw [r4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xcps
    · rw [hgpr]; xcps; exact r0
  ihave Q3 := ptsN_of_bytes $$ Q3
  ihave Q5 := ptsN_of_bytes $$ Q5
  ihave Q12 := ptsN_of_bytes $$ Q12
  ihave Q13 := ptsN_of_bytes $$ Q13
  ihave Q14 := ptsN_of_bytes $$ Q14
  ihave Q15 := ptsN_of_bytes $$ Q15
  ihave H0 := ptsN_of_bytes $$ H0
  iapply K $$ %f %hret HA [H0] P1 P2 P3 P4 P5 P6 P7 P8 P9 [Q3 Q5 Q12 Q13 Q14 Q15] Hr
  · rw [show S - 8#64 = S - 8 from rfl]
    iapply slots_succ.2
    isplitl [H0]
    · iexists _; iexact H0
    iapply slots_zero
  iapply slots_succ.2
  isplitl [Q3]
  · iexists _; iexact Q3
  rw [hp1]
  iapply slots_succ.2
  isplitl [Q5]
  · iexists _; iexact Q5
  rw [hp2]
  iapply slots_succ.2
  isplitl [Q12]
  · iexists _; iexact Q12
  rw [hp3]
  iapply slots_succ.2
  isplitl [Q13]
  · iexists _; iexact Q13
  rw [hp4]
  iapply slots_succ.2
  isplitl [Q14]
  · iexists _; iexact Q14
  rw [hp5]
  iapply slots_succ.2
  isplitl [Q15]
  · iexists _; iexact Q15
  iapply slots_zero

end SafeJIT.X86.Sep.XCp
