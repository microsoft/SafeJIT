/-
`guard_array`: the non-array path head (`0x409d20`–`0x409d54`): `tag_of(j, RDI)` and the
`emit` of `cmp r11d, imm32`, up to the immediate-byte loop.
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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xga_pb {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409d20#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (h7 : (f .GPR)[7]! = j) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409c60#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaLN sp j (f .GPR) 0 f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗
        xjBuf j (bs ++ Jit.tagOfB 7 ++ Jit.emitB 0 0 0x81 7 false 11 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  ihave ⟨Ha, Hb, S48⟩ := (xga_open sp (sp - 320) 2 34 rfl (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ S48
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409d32#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; rw [show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = j := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 7 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne]; try rfl
  have hc3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3]
  have hc5 : (f .GPR)[5]! = BitVec.ofNat 64 (8 * 0) := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne]; try rfl
  have hc14 : (f .GPR)[14]! = 0xfffc#64 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne]; try rfl
  have hc12 : (f .GPR)[12]! = G0[12]! := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  have hc15 : (f .GPR)[15]! = G0[15]! := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  have M := tag_of_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    (j := j) (bs := bs) (r := 7) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
    h7c h6c (by decide) (by omega)
  rw [h4c, show sp - 48 - 272 = sp - 320 by bv_omega] at M
  iapply M $$ HR HΦ Hb HW HB H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hb, HW, HB⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := (xga_open sp (sp - 320) 2 34 rfl (by bv_omega)).2 $$ [Ha Hb H0]
  · iframe
  clear M hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have q3 : G2[3]! = j := by rw [hk2 3 (by decide), hc3]
  have q5 : G2[5]! = BitVec.ofNat 64 (8 * 0) := by rw [hk2 5 (by decide), hc5]
  have q14 : G2[14]! = 0xfffc#64 := by rw [hk2 14 (by decide), hc14]
  have q12 : G2[12]! = G0[12]! := by rw [hk2 12 (by decide), hc12]
  have q15 : G2[15]! = G0[15]! := by rw [hk2 15 (by decide), hc15]
  have q4 : G2[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hk2 h4c h7c h6c hc3 hc5 hc14 hc12 hc15
  have hrip2' : f2 .RIP = 0x409d32#64 := by rw [hrip2]
  ihave ⟨Hs, Sa, Sd⟩ := (xga_open sp (sp - 56) 35 1 rfl (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%v0, Pa⟩, -⟩ := slots_succ.1 $$ Sa
  ihave ⟨⟨%v1, Pd⟩, -⟩ := slots_succ.1 $$ Sd
  rw [ptsN_eq_bytes 8 (sp - 48) v1, ptsN_eq_bytes 8 (sp - 56) v0]
  xstep Hc with Pd writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [q4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  have p1 := hgpr
  xstep Hc
  have p2 := hgpr
  xstep Hc
  have p3 := hgpr
  have h4b : (f .GPR)[4]! = sp - 48 := by
    simp (disch := decide) only [p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]; bv_omega
  xstep Hc with Pa writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (rw [h4b, show sp - 48 - 8 = sp - 56 by bv_omega])
  all_goals try (rw [q4, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  have p4 := hgpr
  xstep Hc
  have p5 := hgpr
  xstep Hc
  have p6 := hgpr
  xstep Hc
  have p7 := hgpr
  xstep Hc
  have p8 := hgpr
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  have hk : ∀ i ∈ [3, 5, 12, 14, 15], (f .GPR)[i]! = G2[i]! := fun i hi => by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      (simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne])
  iapply xga_ec (E := E) (Φ := Φ) (pm := pm) (os := os) (pfx := 0) (w := 0) (opc := 0x81) (reg := 7)
    (rm := 11) (mem := false) (disp := 0) (Or.inr (Or.inr (Or.inl rfl))) hcfg hrip
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4b]; bv_omega)
    hal hsl
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self, q3])
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [p8, p7, p6, p5, p4, p3, p2, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by have := xp_emitB_len 0 1 0x89 7 false Jit.T0 0; have := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
        simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega)
    $$ Hc HR HΦ Hs Pa Pd HW HB
  iintro %f3 %⟨c3, r3, q43, qk3⟩ Hs Pa Pd HW HB
  have r3' : f3 .RIP = 0x409d50#64 := by rw [r3]; rfl
  have qk : ∀ i ∈ [3, 5, 12, 14, 15], (f3 .GPR)[i]! = G2[i]! := fun i hi => by
    have hm : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [qk3 i hm, hk i hi]
  clear p1 p2 p3 p4 p5 p6 p7 p8 hgpr hcfg hrip hk qk3 r3
  rw [ptsN_eq_bytes 8 (sp - 56) (0xb : BitVec 64), ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with Pa (v := (0xb : BitVec 64))
  all_goals try (rw [q43])
  all_goals try mside
  have p1 := hgpr
  xstep Hc with Pd (v := (0 : BitVec 64))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, q43]; rw [show sp - 56 + 8 = sp - 48 by bv_omega])
  all_goals try mside
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  ihave Pa := slots_of_ptsN $$ Pa
  ihave Pd := slots_of_ptsN $$ Pd
  ihave P2 := slots_cat 1 1 (by bv_omega) $$ Pa Pd
  ihave Hs := slots_cat 35 2 (by bv_omega) $$ Hs P2
  have hJ : xgaLN sp j G0 0 f := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne, vector_set!_getElem!_self, q43]; bv_omega
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne]; rw [qk 3 (by simp), q3]
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne]; rw [qk 5 (by simp), q5]
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne]; rw [qk 14 (by simp), q14]
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne]; rw [qk 12 (by simp), q12]
    · simp (disch := decide) only [hgpr, p1, vector_set!_getElem!_ne]; rw [qk 15 (by simp), q15]
  iapply K $$ %f %hJ Hs HW
  simp only [List.append_assoc]
  iexact HB

end SafeJIT.X86.Sep
