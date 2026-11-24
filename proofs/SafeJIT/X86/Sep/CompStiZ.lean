/-
`statement_inner` (`0x404080`): `for`: the entry (`0x404532`) and the init clause variants
(`0x404ac9`-`0x404b74`).
-/
import SafeJIT.X86.Sep.CompStiY
import SafeJIT.X86.Sep.CompStiD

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
/-- `0x404b66`: `let`/`const` in the init clause: `var_declaration(c, 0)`, then `0x404573`. -/
theorem xfor_ivd (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404b66#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b74#64 := ⟨_, rfl⟩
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
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r5 : (f .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h13]
  rw [bytesOf_qword ra1]
  iapply xsc_vd hx hcfg hrip c4 c7 hI $$ PP HC HΦ Hsrc Lo S0 HW HGl HV HP HN HTl
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨%e', %ls', %⟨hok, -⟩, HW, HGl, HV, HP, HN, HTl⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := (hX2.2.2.2 5 (by decide)).trans r5
  clear hgpr s6 c4 c7 r13 r5
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  iapply xfor_cnd (ls := ls') hx hok.1 hok.2.2 hok.2.1 hC hcfg hrip (by xsg) (by rw [hgpr]; exact q5)
    $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HP HN HTl HLp HX]
  simp only [xstSt]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404aef`: an expression (or nothing) as the init clause, then `0x404573`. -/
theorem xfor_iexp (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404aef#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `tok_is(&c->lex, ";")`
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #Hsm := ol_lit xst_semi_ro (by decide) $$ HC
  ihave ⟨%o, %ln, %t1, %t2, HLx, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 4 (by omega) hsl (a := G0[4]! - 368 - 32) (by bv_omega) $$ Lo
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG1 : f .GPR = G1 at *
  have hs8 : G1[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b00#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h13]
  have c6 : (f .GPR)[6]! = 0x41817c#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r5 : (f .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h13]
  have M := tok_is_x (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (src := src)
    (bs := bs) (t := t1) (p := pm) (s := [59]) hcfg hrip rfl hpm
  rw [c4, c7, c6] at M
  iapply M $$ Ht Hsrc Hsm T1 Hsp S0
  iintro %f2 %hX2 ⟨T1, Hsp⟩ S0
  subst hra1
  clear M
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 4 (by omega) hsl (a := G0[4]! - 368 - 32) (by bv_omega) $$ Hb Hsp
  have hG2 := XsG.of_ret r13 hX2
  have p5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := by rw [hX2.2.2.2 5 (by decide)]; exact r5
  clear hgpr s6 c4 c7 c6 r13 r5 hs8 hcfg hrip
  have hcfg := hX2.1
  have hrip := hX2.2.1
  generalize hG2' : f2 .GPR = G2 at *
  ihave HT := cTkX_intro $$ HLx T1 T2
  xstep Hc
  xstep Hc
  have kk : f2 .GPR = G2 := by rw [hgpr]
  rw [← kk] at hG2 p5
  clear hgpr kk hG2'
  split at hrip
  · iapply xfor_cnd (e2 := e) (ls := ls) hx (Em.Ext.refl e) rfl hI hC hcfg hrip hG2 p5
      $$ HS PP HC HΦ Hsrc HF Lo S0 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    simp only [xstSt, pStX]
    iframe
  -- `parse_prec(c, 1)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ S0
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG4 : f2 .GPR = G4 at *
  have hs8 : G4[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b15#64 := ⟨_, rfl⟩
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
    exact g13
  have c6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have r13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  have r5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact p5
  rw [bytesOf_qword ra1]
  iapply xsc_pp (e := e) (opn := B ++ chOpn L e.sp) hx hcfg hrip c4 c7 c6 (by decide) hI
    $$ PP HC HΦ Hsrc Lo S0 HW HGl HV [HT Hfs HE Hcs Hlc] HN
  · simp only [pStX]; iframe
  iintro %f3 %⟨hX3, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e1, %hok, HW, HGl, HV, HP, HN⟩
  subst hra1
  have hG3 := XsG.of_ret r13 hX3
  have q5 : (f3 .GPR)[5]! = G0[7]! + 32#64 := (hX3.2.2.2 5 (by decide)).trans r5
  clear hgpr s6 c4 c7 c6 r13 r5 hs8
  -- `emit_pop(c)`
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  have n4 := hG3.1
  have n13 := hG3.2
  generalize hG5 : f3 .GPR = G5 at *
  have hs8 : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [n4]; bv_omega
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b1d#64 := ⟨_, rfl⟩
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
    exact n13
  have r13 : (f3 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact n13
  have r5 : (f3 .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q5
  rw [bytesOf_qword ra1]
  iapply xsc_pop hx hcfg hrip c4 c7 hok.2.1 (by have := hok.2.2.1; omega) $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG6 := XsG.of_ret r13 hX4
  have m5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := (hX4.2.2.2 5 (by decide)).trans r5
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  obtain ⟨hX1, hs1, hI1, -⟩ := xst_StE_pop hok hbd.1
  ihave Hcs := lvCs_mono (emitPop_nc _) (emitPop_ni _) $$ Hcs
  clear hgpr s6 c4 c7 r13 r5 hs8
  have hcfg4 := hX4.1
  have hrip4 := hX4.2.1
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc
  iapply xfor_cnd (ls := ls) hx hX1 hs1 hI1 hC hcfg hrip (by xsg) (by rw [hgpr]; exact m5)
    $$ HS PP HC HΦ Hsrc HF Lo H1 H39 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  simp only [xstSt, pStX, emitPop_nl]
  iframe

end

end SafeJIT.X86.Sep
