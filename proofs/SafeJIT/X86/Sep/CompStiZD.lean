/-
`statement_inner` (`0x404080`): the dispatch on the statement keyword (`0x404180`).
-/
import SafeJIT.X86.Sep.CompStiZC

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
/-- The keyword tests `accept(c, str)` of the dispatch: on to `jt` (the jump) or `jf` (the
fall-through). -/
theorem xst_accb (hx : XsE pm' G0 src bs n tb) {f : Regs} (hcfg : Cfg f) {a r jt jf : Addr}
    {str : List Byte} (hro : RoHas a (str ++ [0])) (h0 : 0 ∉ str)
    (hrip : (f .RIP = 0x404180#64 ∧ a = 0x41817c#64 ∧ r = 0x40418d#64 ∧ jt = 0x404165#64 ∧
          jf = 0x404191#64 ∨
        f .RIP = 0x404191#64 ∧ a = 0x418082#64 ∧ r = 0x40419e#64 ∧ jt = 0x4041d0#64 ∧
          jf = 0x4041a2#64 ∨
        f .RIP = 0x4041d0#64 ∧ a = 0x41817e#64 ∧ r = 0x4041dd#64 ∧ jt = 0x404220#64 ∧
          jf = 0x4041e1#64 ∨
        f .RIP = 0x4041e1#64 ∧ a = 0x418182#64 ∧ r = 0x4041ee#64 ∧ jt = 0x404220#64 ∧
          jf = 0x4041f2#64 ∨
        f .RIP = 0x4041f2#64 ∧ a = 0x41811d#64 ∧ r = 0x4041ff#64 ∧ jt = 0x40422c#64 ∧
          jf = 0x404203#64 ∨
        f .RIP = 0x40422c#64 ∧ a = 0x418188#64 ∧ r = 0x404239#64 ∧ jt = 0x404297#64 ∧
          jf = 0x40423d#64 ∨
        f .RIP = 0x404297#64 ∧ a = 0x41818f#64 ∧ r = 0x4042a4#64 ∧ jt = 0x404411#64 ∧
          jf = 0x4042ac#64 ∨
        f .RIP = 0x404411#64 ∧ a = 0x418197#64 ∧ r = 0x40441e#64 ∧ jt = 0x40451d#64 ∧
          jf = 0x404426#64) ∨
      f .RIP = 0x40451d#64 ∧ a = 0x4181aa#64 ∧ r = 0x40452a#64 ∧ jt = 0x404a7c#64 ∧
          jf = 0x404532#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ rtWorld -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      (∀ f', ⌜Cfg f' ∧ (f' .RIP = jt ∨ f' .RIP = jf) ∧ XsG G0 (f' .GPR)⌝ -∗ xstLo G0 n tb -∗
        slots (G0[4]! - 368) 1 -∗ rtWorld -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc Lo H1 HW HV HT K
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = r := ⟨_, rfl⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  rcases hrip with hrip | ⟨hrip, ha, rfl, rfl, rfl⟩
  · ihave #Hc := xst_c2 $$ HC
    rcases hrip with ⟨hrip, ha, rfl, rfl, rfl⟩ | ⟨hrip, ha, rfl, rfl, rfl⟩ |
      ⟨hrip, ha, rfl, rfl, rfl⟩ | ⟨hrip, ha, rfl, rfl, rfl⟩ | ⟨hrip, ha, rfl, rfl, rfl⟩ |
      ⟨hrip, ha, rfl, rfl, rfl⟩ | ⟨hrip, ha, rfl, rfl, rfl⟩ | ⟨hrip, ha, rfl, rfl, rfl⟩
    all_goals
      xstep Hc
      xstep Hc
      have s6 := hgpr
      xstep Hc with S0 writes (bytesOf 8 ra1)
      all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
      all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
      all_goals try (rw [hs8])
      all_goals try (subst hra1; mside)
      have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
        rw [hgpr]
        simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
        exact hs8
      have c7 : (f .GPR)[7]! = G0[7]! := by
        rw [hgpr]
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
        exact h13
      have c6 : (f .GPR)[6]! = a := by
        rw [ha, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
      have r13 : (f .GPR)[13]! = G0[7]! := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
      rw [bytesOf_qword ra1]
      iapply xsc_acc hx hcfg hrip c4 c7 hro h0 c6
        $$ HC HΦ Hsrc Lo S0 HW HV HT
      iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, HT⟩
      subst hra1
      have hG4 := XsG.of_ret r13 hX3
      clear hgpr s6 c4 c7 c6 r13 hs8 hcfg hrip hG' h4 h13 hG ha
      have hcfg := hX3.1
      have hrip := hX3.2.1
      generalize hG4' : f3 .GPR = G4 at *
      xstep Hc
      xstep Hc
      have kk : f .GPR = G4 := by rw [hgpr]
      rw [← kk] at hG4
      split at hrip
      · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG4⟩ Lo H1 HW HV HT
      · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG4⟩ Lo H1 HW HV HT
  · ihave #Hc := xst_c3 $$ HC
    xstep Hc
    xstep Hc
    have s6 := hgpr
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [hs8])
    all_goals try (subst hra1; mside)
    have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
      rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
      exact hs8
    have c7 : (f .GPR)[7]! = G0[7]! := by
      rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
      exact h13
    have c6 : (f .GPR)[6]! = a := by
      rw [ha, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    have r13 : (f .GPR)[13]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
    rw [bytesOf_qword ra1]
    iapply xsc_acc hx hcfg hrip c4 c7 hro h0 c6
      $$ HC HΦ Hsrc Lo S0 HW HV HT
    iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, HT⟩
    subst hra1
    have hG4 := XsG.of_ret r13 hX3
    clear hgpr s6 c4 c7 c6 r13 hs8 hcfg hrip hG' h4 h13 hG ha
    have hcfg := hX3.1
    have hrip := hX3.2.1
    generalize hG4' : f3 .GPR = G4 at *
    xstep Hc
    xstep Hc
    have kk : f .GPR = G4 := by rw [hgpr]
    rw [← kk] at hG4
    split at hrip
    · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG4⟩ Lo H1 HW HV HT
    · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG4⟩ Lo H1 HW HV HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `var`: `var_declaration(c, 1)`, then `accept(c, ";")` (`0x4041af`). -/
theorem xst_dvar (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4041a2#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  have s6 := hgpr
  xstep Hc
  have s7 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4041af#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s7, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s7, s6]
    exact h13
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_vd hx hcfg hrip c4 c7 hI $$ PP HC HΦ Hsrc Lo S0 HW HGl HV [HT Hfs HE Hcs Hlc] HN HTl
  · simp only [pStX]; iframe
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨%e', %ls', %⟨hok, -⟩, HW, HGl, HV, HP, HN, HTl⟩
  subst hra1
  have hG6 := XsG.of_ret r13 hX4
  have hE1 : StE e e' B L L := ⟨hok.1, hok.2.2, hok.2.1, rfl⟩
  iapply xst_tacc (ls1 := ls') (ra := ra) (dq' := dq') (s := s) hx hE1 hX4.1 hX4.2.1 hG6
    $$ HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HP HN HTl HLp HX]
  · simp only [xstFr]; iframe
  simp only [xstSt]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `let`: `var_declaration(c, 0)`, then `accept(c, ";")` (`0x4041af`). -/
theorem xst_dlet (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404220#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  have s6 := hgpr
  xstep Hc
  have s7 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40422a#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s7, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s7, s6]
    exact h13
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_vd hx hcfg hrip c4 c7 hI $$ PP HC HΦ Hsrc Lo S0 HW HGl HV [HT Hfs HE Hcs Hlc] HN HTl
  · simp only [pStX]; iframe
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨%e', %ls', %⟨hok, -⟩, HW, HGl, HV, HP, HN, HTl⟩
  subst hra1
  have hG6 := XsG.of_ret r13 hX4
  have hE1 : StE e e' B L L := ⟨hok.1, hok.2.2, hok.2.1, rfl⟩
  clear hgpr s6 s7 c4 c7 r13 hs8 hcfg hrip hG' h4 h13 hG
  have hcfg := hX4.1
  have hrip := hX4.2.1
  generalize hG4' : f4 .GPR = G4 at *
  xstep Hc
  rw [← hgpr] at hG6
  iapply xst_tacc (ls1 := ls') (ra := ra) (dq' := dq') (s := s) hx hE1 hcfg hrip hG6
    $$ HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HP HN HTl HLp HX]
  · simp only [xstFr]; iframe
  simp only [xstSt]
  iframe

end

end SafeJIT.X86.Sep
