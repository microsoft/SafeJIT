/-
`statement_inner` (`0x404080`): `while (cond) body` from after the keyword (`0x404426`).
-/
import SafeJITX86.Sep.CompStiI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40445b`: after `expect("(")`: the condition, `)`, and the exit jump. -/
theorem xst_wh_cond (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40445b#64)
    (hG : XsG G0 (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 32 -∗
      lpS (G0[4]! - 104) ⟨G0[4]! - 104, some e.len, [], []⟩ -∗
      slots (G0[4]! - 56) 1 -∗ xstSt fa G0[7]! src bs s e.label ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  have hL := e.label_inv hI
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H32 Hl H56 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c3 $$ HC
  -- `parse_prec(c, 1)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404468#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h5
  rw [bytesOf_qword ra1]
  iapply xsc_pp (e := e.label) (opn := B ++ chOpn L e.sp) hx hcfg hrip c4 c7 c6 (by decide) hL.1
    $$ PP HC HΦ Hsrc Lo S0 HW HGl HV HP HN
  iintro %f2 %⟨hX2, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e2, %hok2, HW, HGl, HV, HP, HN⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hX2.2.2.2 5 (by decide)]; exact r5
  obtain ⟨X2, I2, hs2, -, -⟩ := hok2
  simp only [Em.label_sp] at hs2
  clear hgpr s6 c4 c7 c6 r13 r5
  -- `expect(c, ")")`
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404475#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13
  have d6 : (f2 .GPR)[6]! = 0x412598#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have d13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  have d5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q5
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip d4 d7 xfd_rpar_ro (by decide) d6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG4 := XsG.of_ret d13 hX3
  have q5' : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hX3.2.2.2 5 (by decide)]; exact d5
  clear hgpr s6 d4 d7 d6 d13 d5
  -- `emit_jump(c, OP_JUMP_IF_FALSE)`
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  have g4' := hG4.1
  have g13' := hG4.2
  generalize hG5 : f3 .GPR = G5 at *
  have hs8'' : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4']; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404482#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8''])
  all_goals try (subst hra1; mside)
  have k4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8''
  have k7 : (f3 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13'
  have k6 : (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 34 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have k13 : (f3 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13'
  have k5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q5'
  have hcp : cPops 34 = 1 ∧ cPushes 34 = 0 := by decide
  rw [bytesOf_qword ra1]
  iapply xsc_ej (e := e2) (op := 34) hx hcfg hrip k4 k7 k6 (by decide) (by rw [hcp.1]; omega)
    $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f4 %⟨hX4, h40, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG6 := XsG.of_ret k13 hX4
  have q5'' : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e.len := by
    rw [hX4.2.2.2 5 (by decide)]; exact k5
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e2.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I3, X3⟩ := e2.emitJump_inv I2 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  have hs3 : (e2.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  rw [show e2.sp - 1 = e.sp by omega] at I3
  have hJ : (e2.emitIns 34 1 0 (u16b 65535)).JT0 e.len e.sp := (X2.trans X3).2.1 _ _ hL.2.2
  ihave Hcs := lvCs_mono (e' := e2.emitIns 34 1 0 (u16b 65535)) (emitIns_nc _ _ _ _ _)
    (emitIns_ni _ _ _ _ _) $$ Hcs
  iapply xst_wh_body (e3 := e2.emitIns 34 1 0 (u16b 65535)) (p := e2.len + 1) hx
    (hL.2.1.trans (X2.trans X3)) hs3 I3 hJ hC hX4.1 hX4.2.1 hG6 q5'' h40
    $$ HS HC HΦ Hsrc HF Lo H1 H32 Hl H56 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  simp only [xstSt, pStX, emitIns_nl]
  iframe

end

end SafeJIT.X86.Sep
