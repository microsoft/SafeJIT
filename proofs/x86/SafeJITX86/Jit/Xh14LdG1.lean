import SafeJITX86.Jit.Xh14LdLoop

/-! `load_double` (`0x40d490`): the generic path from `0x40d4f1` to `0x40d557`:
`tagOf T1; ALUI ALU_CMP 0 T0 TAG_INT` (with the inlined `put32` loop). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
variable {os : OS} {pm : Perm} {E : CoPset} {Φ : Byte → IP}

theorem xld_le32 : Jit.le32 (BitVec.ofInt 32 0xfff9) =
    [(xldV 0).setWidth 8, (xldV 1).setWidth 8, (xldV 2).setWidth 8, (xldV 3).setWidth 8] := by decide

theorem xld_tagOfB_len (r : Nat) : (Jit.tagOfB r).length ≤ 21 := by
  have h1 := xp_emitB_len 0 1 0x89 r false Jit.T0 0
  have h2 := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  simp only [Jit.tagOfB, List.length_append, List.length_singleton]; omega

set_option maxHeartbeats 16000000 in
theorem xld_g1 {f : Regs} {s j : Addr} {B : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d4f1#64) (h4 : (f .GPR)[4]! = s) (h3 : (f .GPR)[3]! = j)
    (hal : s.toNat % 16 = 0) (hsl : 304 ≤ s.toNat) (hl : B.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗ xjBuf j B -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d557#64 ∧ ∀ i ∈ [3, 4, 5, 15], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (s - 296) 37 -∗ xjOs os -∗ xjBuf j (xldB1 B) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hT := xld_tagOfB_len 10
  have hE0 := xp_emitB_len 0 0 0x81 7 false 11 0
  iintro #Hc #HR #HΦ Hs HW HB K
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qa, Sa⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d507#64 := ⟨_, rfl⟩
  xstep Hc with Sa writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra1; xq)
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have h13 : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h112 : G1[12]! = 0#64 := by rw [← hG1]; xrg
  have h114 : G1[14]! = 0xfff9#64 := by rw [← hG1]; xrg
  have h15 : G1[5]! = G0[5]! := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h115 : G1[15]! = G0[15]! := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h14 : G1[4]! = s - 8 := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have M := x14_tag (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := s - 296) (n := 36)
    (s := s) (ra := ra1) (j := j) (bs := B) (r := 10) hcfg hrip (by rw [hG1, h14])
    (fun i _ => by rw [hG1]) (by bv_omega) (by omega) (by omega) hal (by omega)
    (by rw [← h13, ← hG1]; xrg) (by xrg) (by omega) (by omega)
  iapply M $$ HR HΦ Hs Sa HW HB
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs HW HB
  subst hra1
  clear hgpr hcfg hrip M
  unfold xpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  have h23 : G2[3]! = j := (hk2 3 (by decide)).trans h13
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h42])
  all_goals try (subst hz0; xq)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨zb, hzb⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 zb)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hzb; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d525#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra2) (wa := zb) (wd := z0) (j := j) (bs := B ++ Jit.tagOfB 10) (pfx := 0) (w := 0)
    (opc := 0x81) (reg := 7) (mem := false) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega)
    (by have hr := hk2; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h23])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Sc (v := zb)
  all_goals try (rw [h43])
  all_goals try xq
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs Sb
  have hk4 : xpK G1 f := by have hr := hk3; xkr
  have h44 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; bv_omega
  clear hgpr
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := s - 152) 18 19 (by bv_omega)).1 $$ Hs
  iapply xld_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 0) hcfg hrip h44 h13 hk4 (by rw [h112]; try rfl) h114
    (by decide) (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fa %⟨hca, hra, h4a, hka⟩ Hs HW HB
  iapply xld_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 1) hca
    (by have h : fa .RIP = _ := hra; rw [h]; decide) h4a
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hka
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fb %⟨hcb, hrb, h4b, hkb⟩ Hs HW HB
  iapply xld_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 2) hcb
    (by have h : fb .RIP = _ := hrb; rw [h]; decide) h4b
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hkb
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fc %⟨hcc, hrc, h4c, hkc⟩ Hs HW HB
  iapply xld_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 3) hcc
    (by have h : fc .RIP = _ := hrc; rw [h]; decide) h4c
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hkc
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fd %⟨hcd, hrd, h4d, hkd⟩ Hs HW HB
  ihave Hs := slots_cat 18 19 (by bv_omega) $$ Hs1 Hs
  ihave Hs := slots_mv (b := s - 296) (by bv_omega) $$ Hs
  have hB1 : B ++ Jit.tagOfB 10 ++ Jit.emitB 0 0 0x81 7 false 11 0 ++ [(xldV 0).setWidth 8] ++
      [(xldV 1).setWidth 8] ++ [(xldV 2).setWidth 8] ++ [(xldV 3).setWidth 8] = xldB1 B := by
    simp only [xldB1, xld_le32, List.append_assoc, List.cons_append, List.nil_append]
  rw [hB1]
  iapply K $$ %fd %⟨hcd, by have h : fd .RIP = _ := hrd; rw [h]; decide, ?_⟩ Hs HW HB
  intro i hi
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [hkd 3 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]; exact h3.symm
  · rw [h4d, h4]
  · rw [hkd 5 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  · rw [hkd 15 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne, h115]

end SafeJIT.X86.Sep
