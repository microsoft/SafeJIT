/-
`guard_array`: one iteration of the inlined `put32(j, 0xfffc)` loop.
-/
import SafeJITX86.Jit.XhGuardArrayL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xga_it {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    {n : Nat} (hf : xgaLN sp j G0 n f) (hn : n < 4) (hsl : 344 ≤ sp.toNat) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaLN sp j G0 (n + 1) f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ [xgaLB n]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h3, h5, h14, h12, h15⟩ := hf
  rw [if_neg (by omega)] at hrip
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  have g14 : gpr32 f 14 = 0xfffc#32 := by simp only [gpr32, hG, h14]; rfl
  xstep Hc
  rw [g14] at hgpr
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (8 * n) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [g5] at hgpr
  have e1 := hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  have e2 := hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have e3 := hgpr
  have g13 : gpr32 f 13 = 0xfffc#32 := by
    simp only [gpr32, hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  xstep Hc
  rw [g13] at hgpr
  have hv13 : (f .GPR)[13]!.setWidth 8 = xgaLB n := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have e4 := hgpr
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 40 := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h4]
  have hk3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h3]
  have hk5 : (f .GPR)[5]! = BitVec.ofNat 64 (8 * n) := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h5]
  have hk14 : (f .GPR)[14]! = 0xfffc#64 := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h14]
  have hk12 : (f .GPR)[12]! = G0[12]! := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h12]
  have hk15 : (f .GPR)[15]! = G0[15]! := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, h15]
  have hk13 : (f .GPR)[13]!.setWidth 8 = xgaLB n := by rw [← hv13, hgpr, e4]
  have hk7 : (f .GPR)[7]! = b := by simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  clear hgpr e1 e2 e3 e4 hv13
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hpb := ptsN_of_bytes $$ Hpb
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    have hgo : ∀ (f' : Regs) (nc : Nat), Cfg f' → f' .RIP = 0x40d2c5#64 → (f' .GPR)[4]! = sp - 40 →
        (f' .GPR)[3]! = j → (f' .GPR)[7]! = b → (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nc →
        (f' .GPR)[6]! = BitVec.ofNat 64 nc →
        (f' .GPR)[5]! = BitVec.ofNat 64 (8 * n) → (f' .GPR)[14]! = 0xfffc#64 → (f' .GPR)[12]! = G0[12]! →
        (f' .GPR)[15]! = G0[15]! → (f' .GPR)[13]!.setWidth 8 = xgaLB n →
        bs.length < nc → nc ≤ max 4096 (2 * (bs.length + 1)) → nc < 2 ^ 31 →
        ⊢ □ codeAt (4247904#64) xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
          slots (sp - 336) 37 -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
          ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
          ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗ gbuf b bs.length bs -∗
          (∀ f', ⌜xgaLN sp j G0 (n + 1) f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ [xgaLB n]) -∗
            WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }} := by
      intro f' nc c1 r1 q4 q3 q7 q2 q6 q5 q14 q12 q15 q13 qn qn2 qn3
      iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
      iapply xga_xr2 (E := E) (Φ := Φ) (pm := pm) (os := os) (code := bs) (nc := nc)
        c1 r1 q4 hsl q3 q7 q2 q6 qn qn3 $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
      iintro %f2 %b2 %⟨c2, r2, q42, q72, q22, qk2⟩ Hs HW Hpb Hlen Hcap Bc
      ihave K := (xp_close_grow (P := xgaLN sp j G0 (n + 1))
        (Ψ := fun f' => iprop(WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})) (y := xgaLB n) (nc := nc) qn2 hl) $$ K
      iapply xga_jl (G0 := G0) (b := b2) (cap := nc) (code := bs) (n := n) c2 r2 q42
        (by rw [qk2 3 (by decide), q3]) q72 q22 (by rw [qk2 5 (by decide), q5]) (by rw [qk2 14 (by decide), q14])
        (by rw [qk2 12 (by decide), q12]) (by rw [qk2 15 (by decide), q15]) (by rw [qk2 13 (by decide), q13])
        hn qn qn3 $$ Hc Hlen Bc
      iintro %f3 %hJ Hlen Bc
      iapply K $$ %f3 %b2 %hJ Hs HW Hpb Hlen Hcap Bc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply hgo f 4096 hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk7])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk5])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk14])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk12])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk15])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk13])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    · have h' : (BitVec.ofNat 32 bs.length == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [h'] at hrip
      rw [if_neg (by decide)] at hrip
      have hx3 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by unfold gpr32 at hx ⊢; rw [hgpr]; exact hx
      xstep Hc
      rw [hx3] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply hgo f (2 * bs.length) hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk7])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk5])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk14])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk12])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk15])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk13])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    ihave K := (xp_close_room (P := xgaLN sp j G0 (n + 1))
      (Ψ := fun f' => iprop(WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}))
      (y := xgaLB n) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xga_jl (G0 := G0) (b := b) (cap := cap) (code := bs) (n := n) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk7])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk2])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk15])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk13])
      hn (by omega) (by omega) $$ Hc Hlen Bc K

end SafeJIT.X86.Sep
