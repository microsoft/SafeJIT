/-
`statement_inner` (`0x404080`): `for`: the `let`/`const` tests (`0x404ac9`) and the entry
(`0x404532`).
-/
import SafeJIT.X86.Sep.CompStiZ
import SafeJIT.X86.Sep.CompFDO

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
/-- `0x404ade`: `accept(c, "const")` in the init clause. -/
theorem xfor_iconst (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404ade#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404aeb#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x418182#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_const_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  clear hgpr s6 c4 c7 c6 r13 hs8 hcfg hrip hG' h4 h13 hG
  have hcfg := hX2.1
  have hrip := hX2.2.1
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have kk : f2 .GPR = G3 := by rw [hgpr]
  rw [← kk] at hG2
  clear hgpr kk hG3
  split at hrip
  · iapply xfor_ivd (ls := ls) hx hI hC hcfg hrip hG2
      $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe
  · iapply xfor_iexp (ls := ls) hx hI hC hcfg hrip hG2
      $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404ac9`: `accept(c, "let")` in the init clause. -/
theorem xfor_ilet (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404ac9#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404ad6#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x41817e#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_let_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  clear hgpr s6 c4 c7 c6 r13 hs8 hcfg hrip hG' h4 h13 hG
  have hcfg := hX2.1
  have hrip := hX2.2.1
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have kk : f2 .GPR = G3 := by rw [hgpr]
  rw [← kk] at hG2
  clear hgpr kk hG3
  split at hrip
  · iapply xfor_ivd (ls := ls) hx hI hC hcfg hrip hG2
      $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe
  · iapply xfor_iconst (ls := ls) hx hI hC hcfg hrip hG2
      $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404532`: `for (init; cond; update) body` after the keyword: enter a scope, `expect("(")`,
and the init clause. -/
theorem xst_for (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404532#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c4 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `c->fs->scope_depth++`
  ihave ⟨%sd, Hsd, Hlk⟩ := xfd_lc_sd $$ Hlc
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  have d0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  have d0' : (f .GPR)[0]! = s := by xsreg; try exact d0
  rw [ptsN_eq_bytes 4 (s + 24664#64)]
  xstep Hc with Hsd writes (bytesOf 4 (sd + 1#32)) (v := sd)
  all_goals try (rw [d0'])
  all_goals try pside4
  ihave Hsd := ptsN_of_bytes $$ Hsd
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hlc := Hlk $$ %(sd + 1#32) Hsd
  have hG1 : XsG G0 (f .GPR) := by xsg
  have v6 : (f .GPR)[6]! = 0x418104#64 := by xsreg
  have v7 : (f .GPR)[7]! = G0[7]! := by xsreg; try exact h13
  clear d0 d0' hgpr
  -- `expect(c, "(")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have g4 := hG1.1
  have g13 := hG1.2
  generalize hG5 : f .GPR = G5 at *
  have hs8 : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40454d#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hs8
  have k7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact v7
  have k6 : (f .GPR)[6]! = 0x418104#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact v6
  have k13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip k4 k7 xfd_lpar_ro (by decide) k6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret k13 hX2
  clear hgpr k4 k7 k6 k13 hs8 hcfg hrip hG5 g4 g13 hG1 v6 v7
  have hcfg := hX2.1
  have hrip := hX2.2.1
  -- `accept(c, "var")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG2.1
  have h13 := hG2.2
  generalize hG3 : f2 .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40455a#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f2 .GPR)[6]! = 0x418082#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_var_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG4 := XsG.of_ret r13 hX3
  clear hgpr s6 c4 c7 c6 r13 hs8 hcfg hrip hG3 h4 h13 hG2
  have hcfg := hX3.1
  have hrip := hX3.2.1
  generalize hG4' : f3 .GPR = G4 at *
  xstep Hc
  xstep Hc
  have kk : f3 .GPR = G4 := by rw [hgpr]
  rw [← kk] at hG4
  clear hgpr kk hG4'
  split at hrip
  · iapply xfor_ilet (ls := ls) hx hI hC hcfg hrip hG4
      $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe
  -- `var_declaration(c, 1)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG4.1
  have h13 := hG4.2
  generalize hG' : f3 .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404573#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f3 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have r13 : (f3 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r5 : (f3 .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h13]
  rw [bytesOf_qword ra1]
  iapply xsc_vd hx hcfg hrip c4 c7 hI $$ PP HC HΦ Hsrc Lo S0 HW HGl HV [HT Hfs HE Hcs Hlc] HN HTl
  · simp only [pStX]; iframe
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨%e', %ls', %⟨hok, -⟩, HW, HGl, HV, HP, HN, HTl⟩
  subst hra1
  have hG6 := XsG.of_ret r13 hX4
  have q5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := (hX4.2.2.2 5 (by decide)).trans r5
  iapply xfor_cnd (ls := ls') hx hok.1 hok.2.2 hok.2.1 hC hX4.1 hX4.2.1 hG6 q5
    $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HP HN HTl HLp HX]
  simp only [xstSt]
  iframe

end

end SafeJIT.X86.Sep
