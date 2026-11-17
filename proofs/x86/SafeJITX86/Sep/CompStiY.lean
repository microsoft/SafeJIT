/-
`statement_inner` (`0x404080`): `for`: `;` after the init clause, the loop barrier and the
condition (`0x404573`, with the condition compiled at `0x404bf4`).
-/
import SafeJITX86.Sep.CompStiX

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
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404bf4`: the condition and the exit jump, then `0x4045aa`. -/
theorem xfor_cj (hx : XsE pm' G0 src bs n tb) {e2 : Em} (hX : e.Ext e2) (hs2 : e2.sp = e.sp)
    (hI : e2.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404bf4#64) (hG : XsG G0 (f .GPR))
    (h5 : (f .GPR)[5]! = G0[7]! + 32#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 e2.len) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e2.label ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  have hL := e2.label_inv hI
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  -- `parse_prec(c, 1)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404c01#64 := ⟨_, rfl⟩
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
  have r5 : (f .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h5
  have r12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 e2.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h12
  rw [bytesOf_qword ra1]
  iapply xsc_pp (e := e2.label) (opn := B ++ chOpn L e.sp) hx hcfg hrip c4 c7 c6 (by decide) hL.1
    $$ PP HC HΦ Hsrc Lo S0 HW HGl HV HP HN
  iintro %f2 %⟨hX2, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e4, %hok4, HW, HGl, HV, HP, HN⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := (hX2.2.2.2 5 (by decide)).trans r5
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 e2.len := by
    rw [hX2.2.2.2 12 (by decide)]; exact r12
  obtain ⟨X4, I4, hs4, -, -⟩ := hok4
  simp only [Em.label_sp] at hs4
  clear hgpr s6 c4 c7 c6 r13 r5 r12
  -- `emit_jump(c, OP_JUMP_IF_FALSE)`
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG5 : f2 .GPR = G5 at *
  have hs8' : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404c0e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have k4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have k7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13
  have k6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 34 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have k13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  have k5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q5
  have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 e2.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q12
  have hcp : cPops 34 = 1 ∧ cPushes 34 = 0 := by decide
  rw [bytesOf_qword ra1]
  iapply xsc_ej (e := e4) (op := 34) hx hcfg hrip k4 k7 k6 (by decide) (by rw [hcp.1]; omega)
    $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f4 %⟨hX4, h40, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG6 := XsG.of_ret k13 hX4
  have m5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := (hX4.2.2.2 5 (by decide)).trans k5
  have m12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 e2.len := by
    rw [hX4.2.2.2 12 (by decide)]; exact k12
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e4.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I5, X5⟩ := e4.emitJump_inv I4 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  have hs5 : (e4.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  rw [show e4.sp - 1 = e.sp by omega] at I5
  have hJ : (e4.emitIns 34 1 0 (u16b 65535)).JT0 e2.len e.sp := by
    rw [← hs2]; exact (X4.trans X5).2.1 _ _ hL.2.2
  ihave Hcs := lvCs_mono (e' := e4.emitIns 34 1 0 (u16b 65535)) (emitIns_nc _ _ _ _ _)
    (emitIns_ni _ _ _ _ _) $$ Hcs
  clear hgpr s6 k4 k7 k6 k13 k5 k12
  have hcfg4 := hX4.1
  have hrip4 := hX4.2.1
  have n4 := hG6.1
  have n13 := hG6.2
  have e0 : gpr32 f4 0 = BitVec.ofNat 32 (e4.len + 1) := by
    simp only [gpr32]; rw [h40]; apply BitVec.eq_of_toNat_eq; simp
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc
  xstep Hc
  have hR3 : (f4 .GPR)[3]!.setWidth 32 = xfCj (some (e4.len + 1)) := by
    xsreg; simp only [xfCj]; rw [e0]; generalize BitVec.ofNat 32 (e4.len + 1) = y; bv_decide
  iapply xfor_semi (e3 := e4.emitIns 34 1 0 (u16b 65535)) (cj := some (e4.len + 1)) (tg := e2.len)
    hx (hX.trans (hL.2.1.trans (X4.trans X5))) hs5 I5 hJ hC hcfg hrip (by xsg) (by xsreg; exact m5)
    (by xsreg; exact m12) hR3
    $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  simp only [xstSt, pStX, emitIns_nl]
  iframe

end

end SafeJIT.X86.Sep
