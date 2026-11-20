/-
`guard_array`: the two inlined `deopt_if(j, CC_NE)` (`0x40d27b`, `0x40d33e`).
-/
import SafeJITX86.Jit.XhGuardArrayBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xga_xjGF {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ xjGuards j s.guards s.nguardsTotal ∗ xjFailed j s.failed ∗
      (∀ bs gs t b, xjBuf j bs -∗ xjGuards j gs t -∗ xjFailed j b -∗
        xjSt j pmp { s with buf := bs, guards := gs, nguardsTotal := t, failed := b }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1; iframe H5; iframe H6
  iintro %bs %gs %t %b H1 H5 H6
  iframe
  ipureintro; exact h

private theorem xga_take_set {α} (vs : List α) (n : Nat) (w : α) (h : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.length_cons] at h ⊢
      rw [ih n (by omega)]; simp

variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xga_d1 {f : Regs} {pm : Perm} {sp j pmp : Addr} {k : Nat} {r15 : BitVec 64} {os : OS} {s : Jit.JS}
    (hf : xgaR sp j k r15 f) (hrip : f .RIP = 0x40d27b#64) (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
      xgaQ E Φ sp j pmp k r15 os (fun r => r = 0x40d180#64) (xgaDe s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h12, h15⟩ := hf
  generalize hG : f .GPR = G0 at *
  unfold xgaQ
  iintro #Hc #HR #HΦ Hs Hos HS K
  ihave ⟨HB, HGd, HF, Hback⟩ := xga_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try mside
  all_goals try pside
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  rw [hsx] at hgpr
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e1 := hgpr
  xstep Hc
  rw [hx5] at hzf
  xstep Hc
  by_cases hn : s.guards.length = 64
  · rw [hn, if_pos (by decide)] at hrip
    have hD : xgaDe s = { s with failed := true } := by unfold xgaDe; rw [if_pos hn]
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (j + 344#64)]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    all_goals try pside
    xstep Hc
    ihave HF := ptsN_of_bytes $$ HF
    rw [hD]
    have hR : xgaR sp j k r15 f := ⟨hcfg, by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]⟩
    iapply K $$ %f %⟨hR, hrip⟩ Hs Hos
    ihave Gn := ptsN_of_bytes $$ Gn
    iapply Hback $$ %s.buf %s.guards %s.nguardsTotal %true HB [Gv Gn Gt]
    · iexists vs
      iframe
      ipureintro; exact ⟨hg1, hg2, hg3⟩
    · rw [if_pos rfl]; iexact HF
  · have hn' : s.guards.length < 64 := by omega
    have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try (rw [hx0])
    all_goals try pside
    ihave ⟨Ha, Hb, S48⟩ := (xga_open sp (sp - 240) 12 24 rfl (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d2a1#64 := ⟨_, rfl⟩
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; rw [show sp - 40 - 8 = sp - 48 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
    have h7c : (f .GPR)[7]! = j := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h3]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 5 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
    have hk1 : ∀ i ∈ [3, 5, 12, 15], (f .GPR)[i]! = (Vector.set! G0 5 (BitVec.ofNat 64 s.guards.length))[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
      (j := j) (bs := s.buf) (cc := some 5) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
      h7c h6c (by intro c hc; cases hc; decide) (by omega)
    rw [h4c, show sp - 48 - 192 = sp - 240 by bv_omega] at M
    iapply M $$ HR HΦ Hb Hos HB H0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hb, Hos, HB⟩ H0
    subst hra1
    ihave H0 := xeb_slot $$ H0
    clear M hgpr hcfg hrip
    generalize hG2 : f2 .GPR = G2 at *
    have q3 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
    have q5 : G2[5]! = BitVec.ofNat 64 s.guards.length := by
      rw [hk2 5 (by decide), hk1 5 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_self]
    have q12 : G2[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide), hk1 12 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
    have q15 : G2[15]! = r15 := by rw [hk2 15 (by decide), hk1 15 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    have q4 : G2[4]! = sp - 40 := by rw [h42]; bv_omega
    clear hk2 hk1 h4c h7c h6c
    have hbl : (s.buf ++ Jit.branchFwdB (some 5)).length - 4 = s.buf.length + 2 := by
      simp [Jit.branchFwdB, Jit.le32]
    rw [hbl] at hax
    ihave ⟨Wn, Kw⟩ := xga_word_at _ s.guards.length (j + 56#64) (by omega) $$ Gv
    have hadr : G2[3]! + G2[5]! <<< 2#2 + 56#64 = j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      rw [q3, q5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0 : gpr32 f2 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
      simp only [gpr32, hG2]; exact hax
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx0])
    all_goals try pside
    have r3 : (f .GPR)[3]! = j := by rw [hgpr]; exact q3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [r3])
    all_goals try (rw [q3])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    xstep Hc
    have hR : xgaR sp j k r15 f := ⟨hcfg, by rw [hgpr]; exact q4, by rw [hgpr]; exact q3,
      by rw [hgpr]; exact q12, by rw [hgpr]; exact q15⟩
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 (s.buf.length + 2)) Wn
    ihave Hs := (xga_open sp (sp - 240) 12 24 rfl (by bv_omega)).2 $$ [Ha Hb H0]
    · iframe
    have hD : xgaDe s = { s with
        buf := s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]
        guards := s.guards ++ [s.buf.length + 2]
        nguardsTotal := s.nguardsTotal + 1 } := by unfold xgaDe; rw [if_neg hn]
    have hbf : Jit.branchFwdB (some 5) = [0x0f, 0x85, 0, 0, 0, 0] := by decide
    rw [hbf] at *
    rw [hD]
    iapply K $$ %f %⟨hR, hrip⟩ Hs Hos
    iapply Hback $$ %(s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]) %(s.guards ++ [s.buf.length + 2]) %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt]
    · iexists vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))
      simp only [List.length_append, List.length_singleton]
      iframe
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xga_take_set _ _ _ (by omega), hg3]; simp
    · iexact HF


set_option maxHeartbeats 8000000 in
theorem xga_d2 {f : Regs} {pm : Perm} {sp j pmp : Addr} {k : Nat} {r15 : BitVec 64} {os : OS} {s : Jit.JS}
    (hf : xgaR sp j k r15 f) (hrip : f .RIP = 0x40d33e#64) (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
      xgaQ E Φ sp j pmp k r15 os (fun r => r = 0x40d36f#64) (xgaDe s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h12, h15⟩ := hf
  generalize hG : f .GPR = G0 at *
  unfold xgaQ
  iintro #Hc #HR #HΦ Hs Hos HS K
  ihave ⟨HB, HGd, HF, Hback⟩ := xga_xjGF $$ HS
  unfold xjGuards
  icases HGd with ⟨%vs, %⟨hg1, hg2, hg3⟩, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try mside
  all_goals try pside
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  rw [hsx] at hgpr
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e1 := hgpr
  xstep Hc
  rw [hx5] at hzf
  xstep Hc
  by_cases hn : s.guards.length = 64
  · rw [hn, if_pos (by decide)] at hrip
    have hD : xgaDe s = { s with failed := true } := by unfold xgaDe; rw [if_pos hn]
    unfold xjFailed
    rw [ptsN_eq_bytes 1 (j + 344#64)]
    xstep Hc with HF writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    all_goals try mside
    all_goals try pside
    xstep Hc
    ihave HF := ptsN_of_bytes $$ HF
    rw [hD]
    have hR : xgaR sp j k r15 f := ⟨hcfg, by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12],
      by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]⟩
    iapply K $$ %f %⟨hR, hrip⟩ Hs Hos
    ihave Gn := ptsN_of_bytes $$ Gn
    iapply Hback $$ %s.buf %s.guards %s.nguardsTotal %true HB [Gv Gn Gt]
    · iexists vs
      iframe
      ipureintro; exact ⟨hg1, hg2, hg3⟩
    · rw [if_pos rfl]; iexact HF
  · have hn' : s.guards.length < 64 := by omega
    have hz : (BitVec.ofNat 32 s.guards.length - 64#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hz] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 (s.guards.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hc with Gn writes (bytesOf 4 (BitVec.ofNat 32 (s.guards.length + 1)))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try (rw [hx0])
    all_goals try pside
    ihave ⟨Ha, Hb, S48⟩ := (xga_open sp (sp - 240) 12 24 rfl (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d364#64 := ⟨_, rfl⟩
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; rw [show sp - 40 - 8 = sp - 48 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
    have h7c : (f .GPR)[7]! = j := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne, h3]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 5 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]; rfl
    have hk1 : ∀ i ∈ [3, 5, 12, 15], (f .GPR)[i]! = (Vector.set! G0 5 (BitVec.ofNat 64 s.guards.length))[i]! := fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
      (j := j) (bs := s.buf) (cc := some 5) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
      h7c h6c (by intro c hc; cases hc; decide) (by omega)
    rw [h4c, show sp - 48 - 192 = sp - 240 by bv_omega] at M
    iapply M $$ HR HΦ Hb Hos HB H0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hb, Hos, HB⟩ H0
    subst hra1
    ihave H0 := xeb_slot $$ H0
    clear M hgpr hcfg hrip
    generalize hG2 : f2 .GPR = G2 at *
    have q3 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
    have q5 : G2[5]! = BitVec.ofNat 64 s.guards.length := by
      rw [hk2 5 (by decide), hk1 5 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_self]
    have q12 : G2[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide), hk1 12 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
    have q15 : G2[15]! = r15 := by rw [hk2 15 (by decide), hk1 15 (by simp)]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    have q4 : G2[4]! = sp - 40 := by rw [h42]; bv_omega
    clear hk2 hk1 h4c h7c h6c
    have hbl : (s.buf ++ Jit.branchFwdB (some 5)).length - 4 = s.buf.length + 2 := by
      simp [Jit.branchFwdB, Jit.le32]
    rw [hbl] at hax
    ihave ⟨Wn, Kw⟩ := xga_word_at _ s.guards.length (j + 56#64) (by omega) $$ Gv
    have hadr : G2[3]! + G2[5]! <<< 2#2 + 56#64 = j + 56#64 + BitVec.ofNat 64 (4 * s.guards.length) := by
      rw [q3, q5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    have hx0 : gpr32 f2 0 = BitVec.ofNat 32 (s.buf.length + 2) := by
      simp only [gpr32, hG2]; exact hax
    xstep Hc with Wn writes (bytesOf 4 (BitVec.ofNat 32 (s.buf.length + 2)))
    all_goals try (rw [hadr])
    all_goals try (rw [hx0])
    all_goals try pside
    have r3 : (f .GPR)[3]! = j := by rw [hgpr]; exact q3
    rw [ptsN_eq_bytes 4 (j + 316#64) (BitVec.ofNat 32 s.nguardsTotal)]
    xstep Hc with Gt writes (bytesOf 4 (BitVec.ofNat 32 s.nguardsTotal + 1#32)) (v := BitVec.ofNat 32 s.nguardsTotal)
    all_goals try (rw [r3])
    all_goals try (rw [q3])
    all_goals try pside
    all_goals try (exact hdat.load4 hfit)
    rw [show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    have hR : xgaR sp j k r15 f := ⟨hcfg, by rw [hgpr]; exact q4, by rw [hgpr]; exact q3,
      by rw [hgpr]; exact q12, by rw [hgpr]; exact q15⟩
    ihave Gt := ptsN_of_bytes $$ Gt
    ihave Gn := ptsN_of_bytes $$ Gn
    ihave Gv := Kw $$ %(BitVec.ofNat 32 (s.buf.length + 2)) Wn
    ihave Hs := (xga_open sp (sp - 240) 12 24 rfl (by bv_omega)).2 $$ [Ha Hb H0]
    · iframe
    have hD : xgaDe s = { s with
        buf := s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]
        guards := s.guards ++ [s.buf.length + 2]
        nguardsTotal := s.nguardsTotal + 1 } := by unfold xgaDe; rw [if_neg hn]
    have hbf : Jit.branchFwdB (some 5) = [0x0f, 0x85, 0, 0, 0, 0] := by decide
    rw [hbf] at *
    rw [hD]
    iapply K $$ %f %⟨hR, hrip⟩ Hs Hos
    iapply Hback $$ %(s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]) %(s.guards ++ [s.buf.length + 2]) %(s.nguardsTotal + 1) %s.failed HB [Gv Gn Gt]
    · iexists vs.set s.guards.length (BitVec.ofNat 32 (s.buf.length + 2))
      simp only [List.length_append, List.length_singleton]
      iframe
      ipureintro
      refine ⟨by omega, by simp [hg2], ?_⟩
      rw [xga_take_set _ _ _ (by omega), hg3]; simp
    · iexact HF

