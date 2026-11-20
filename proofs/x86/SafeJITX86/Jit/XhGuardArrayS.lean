/-
`guard_array`: the `shl rdi, 16; shr rdi, 16` block (`0x40d180`–`0x40d1fc`): two `emit`s,
each followed by an inlined `put8(j, 0x10)`.
-/
import SafeJITX86.Jit.XhGuardArrayC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- Ready for the second `call emit` (`0x40d1da`). -/
def xgaJ1 (sp j : Addr) (G0 : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x40d1da#64 ∧ (f .GPR)[4]! = sp - 56 ∧ (f .GPR)[7]! = j ∧
    (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 ∧ (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 ∧
    (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xc1 ∧ (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 5 ∧
    (f .GPR)[9]!.setWidth 8 = (if false then 1#8 else 0#8) ∧ ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!

set_option maxHeartbeats 8000000 in
theorem xga_j1 {G0 : Vector (BitVec 64) 16} {f : Regs} {sp j b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d1b4#64) (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hlt : code.length < cap) (hc : cap < 2 ^ 31) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ slots (sp - 56) 2 -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xgaJ1 sp j G0 f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x10#8]) -∗
        ptsN (sp - 56) (.own 1) rwPerm 8 7#64 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 0#64 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc S2 Hlen Bc K
  ihave ⟨⟨%w0, P0⟩, S1⟩ := slots_succ.1 $$ S2
  ihave S1 := slots_mv (b := sp - 48) (by bv_omega) $$ S1
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ S1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length)]
  xstep Hc
  have e1 := hgpr
  have hl : gpr32 f 1 = BitVec.ofNat 32 (code.length + 1) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  have hl' : gpr32 f 1 = BitVec.ofNat 32 (code.length + 1) := by
    rw [← hl]; simp only [gpr32, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try (rw [hl'])
  all_goals try pside
  have e2 := hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x10#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, h0, h2])
  all_goals try pside
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 40 := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, h4]
  rw [ptsN_eq_bytes 8 (sp - 48) w1]
  xstep Hc with P1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4a, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (rw [h4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 48 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self, h4a, h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 56) w0]
  xstep Hc with P0 writes (bytesOf 8 (7 : BitVec 64))
  all_goals try (rw [h4b, show sp - 48 - 8 = sp - 56 by bv_omega])
  all_goals try (rw [h4, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  ihave P0 := ptsN_of_bytes $$ P0
  ihave P1 := ptsN_of_bytes $$ P1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  have hJ : xgaJ1 sp j G0 f := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4b]; bv_omega
    all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]; done)
    all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    intro i hi
    rw [← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne]
  iapply K $$ %f %hJ Hlen Bc P0 P1

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The first `put8(j, 0x10)` (`0x40d1a1`, after the first `emit` returned), up to the second
`call emit`. -/
theorem xga_s1 {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    {va vd : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d1a1#64) (h4 : (f .GPR)[4]! = sp - 56) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 35 -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 va -∗ ptsN (sp - 48) (.own 1) rwPerm 8 vd -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaJ1 sp j G0 f'⌝ -∗ slots (sp - 336) 35 -∗ xjOs os -∗ xjBuf j (bs ++ [0x10#8]) -∗
        ptsN (sp - 56) (.own 1) rwPerm 8 7#64 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 0#64 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs Pa Pd HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b, ptsN_eq_bytes 8 (sp - 56) va, ptsN_eq_bytes 8 (sp - 48) vd]
  xstep Hc with Pa (v := va)
  all_goals try (rw [h4])
  all_goals try mside
  have e1 := hgpr
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  have e2 := hgpr
  xstep Hc with Pd (v := vd)
  all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rw [show sp - 56 + 8 = sp - 48 by bv_omega])
  all_goals try mside
  have e3 := hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 40 := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := (fun i hi => by
      rw [← hk i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne])
  clear hgpr e1 e2 e3
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  ihave Pa := slots_of_ptsN $$ Pa
  ihave Pd := slots_of_ptsN $$ Pd
  ihave P2 := slots_cat 1 1 (by bv_omega) $$ Pa Pd
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave Hs := slots_cat 35 2 (by bv_omega) $$ Hs P2
    have hgo : ∀ (f' : Regs) (nc : Nat), Cfg f' → f' .RIP = 0x40d3de#64 → (f' .GPR)[4]! = sp - 40 →
        (f' .GPR)[3]! = j → (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nc → (f' .GPR)[6]! = BitVec.ofNat 64 nc →
        (∀ i ∈ calleeSaved, (f' .GPR)[i]! = G0[i]!) → bs.length < nc → nc ≤ max 4096 (2 * (bs.length + 1)) →
        nc < 2 ^ 31 →
        ⊢ □ codeAt (4247904#64) xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
          slots (sp - 336) 37 -∗ xjOs os -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
          ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
          ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗ gbuf b bs.length bs -∗
          (∀ f', ⌜xgaJ1 sp j G0 f'⌝ -∗ slots (sp - 336) 35 -∗ xjOs os -∗ xjBuf j (bs ++ [0x10#8]) -∗
            ptsN (sp - 56) (.own 1) rwPerm 8 7#64 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 0#64 -∗
            WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }} := by
      intro f' nc c1 r1 q4 q3 q2 q6 qk qn qn2 qn3
      iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
      iapply xga_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (code := bs) (nc := nc)
        (Or.inl ⟨rfl, rfl⟩) c1 r1 q4 hsl q3 q2 q6 qn qn3 $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
      iintro %f2 %b2 %⟨c2, r2, q42, q02, q22, qk2⟩ Hs HW Hpb Hlen Hcap Bc
      ihave ⟨Hs, P2⟩ := (slots_split (b := sp - 56) 35 2 (by bv_omega)).1 $$ Hs
      ihave K := (xp_close_grow (P := xgaJ1 sp j G0)
        (Ψ := fun f' => iprop(ptsN (sp - 56) (.own 1) rwPerm 8 7#64 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 0#64 -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})) (y := 0x10#8) (nc := nc) qn2 hl) $$ K
      iapply xga_j1 (G0 := G0) (b := b2) (cap := nc) (code := bs) c2 r2 q42
        (by rw [qk2 3 (by decide), q3]) q02 q22 (fun i hi => by rw [qk2 i hi, qk i hi]) qn qn3 $$ Hc P2 Hlen Bc
      iintro %f3 %hJ Hlen Bc P0 P1
      iapply K $$ %f3 %b2 %hJ Hs HW Hpb Hlen Hcap Bc P0 P1
    by_cases hz : bs.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      iapply hgo f 4096 hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    · have h' : (BitVec.ofNat 32 bs.length == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [h', if_pos (by decide)] at hrip
      have hx3 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by unfold gpr32 at hx ⊢; rw [hgpr]; exact hx
      xstep Hc
      rw [hx3] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply hgo f (2 * bs.length) hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [← hkr i hi]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xgaJ1 sp j G0)
      (Ψ := fun f' => iprop(ptsN (sp - 56) (.own 1) rwPerm 8 7#64 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 0#64 -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}))
      (y := 0x10#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xga_j1 (G0 := G0) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [← hkr i hi]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
      (by omega) (by omega) $$ Hc P2 Hlen Bc K

end SafeJIT.X86.Sep
