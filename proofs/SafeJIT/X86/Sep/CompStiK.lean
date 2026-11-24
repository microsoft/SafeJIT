/-
`statement_inner` (`0x404080`): `return e;` after the keyword: the value and `OP_RETURN`.
-/
import SafeJIT.X86.Sep.CompStiE
import SafeJIT.X86.Sep.CompFinLemmas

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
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
/-- `0x40427e`: `emit_op_effect(c, OP_RETURN, 1, 0)` after the value, then `accept(c, ";")`. -/
theorem xst_rret (hx : XsE pm' G0 src bs n tb) {e1 : Em}
    (hok : ExprOk e e1 (B ++ chOpn L e.sp) 1) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40427e#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e1 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404292#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 37 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have c1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  rw [bytesOf_qword ra1]
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xsc_eoe hx hcfg hrip c4 c7 c6 c2 c1 (by decide) (by rw [hok.2.2.1]; omega) (by decide)
    $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have hG2 := XsG.of_ret r13 hX
  ihave ⟨%hb, HE⟩ := emAt_ok $$ HE
  have ok2 := oins_ok hok (op := 37) (po := 1) (pu := 0) (args := []) (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) hb.2 hb.1 (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have ok3 : ExprOk e (e1.emitOpEffect 37 1 0) (B ++ chOpn L e.sp) 0 := ok2
  have hE := xst_StE_of_expr ok3
  clear hgpr s6 hG' c4 c7 c6 c2 c1
  generalize hG3 : f2 .GPR = G3 at *
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  xstep Hc
  iapply xst_tacc (ra := ra) (dq' := dq') (s := s) (ls1 := ls) hx hE hcfg hrip
    (by rw [hgpr]; exact hG2) $$ HC HΦ Hsrc [HF Lo H1 H39]
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  ihave Hcs := lvCs_mono (eoe_nc _ _ _ _) (eoe_ni _ _ _ _) $$ Hcs
  simp only [xstSt, pStX, eoe_nl]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40424d`: `return e;`: `++c->nest`, `parse_prec_inner(c, 1)`, `c->nest--`. -/
theorem xst_rexp (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40424d#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  iapply xst_ninc hx hcfg (Or.inr (Or.inl ⟨hrip, rfl⟩)) hG $$ HC HΦ HV Lo H1 HW HN
  iintro %f1 %⟨hcfg1, hrip1, hn1, kk⟩ HV Lo H1 HW HN
  have hG1 : XsG G0 (f1 .GPR) := ⟨(kk 4 (by decide)).trans hG.1, (kk 13 (by decide)).trans hG.2⟩
  clear kk hcfg hrip hG
  clear f
  obtain ⟨f, rfl⟩ : ∃ f', f' = f1 := ⟨_, rfl⟩
  ihave #Hc := xst_c2 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG1.1
  have h13 := hG1.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404276#64 := ⟨_, rfl⟩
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
  rw [bytesOf_qword ra1]
  iapply xsc_ppi hx hcfg hrip c4 c7 c6 (by decide) hI hn1 $$ PP HC HΦ Hsrc Lo S0 HW HGl HV HP HN
  iintro %f2 %⟨hX, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e1, %hok, HW, HGl, HV, HP, HN⟩
  subst hra1
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have hG2 := XsG.of_ret r13 hX
  have := hx.2.2.2.1
  iapply xst_ndec hX.1 (n := n) (by omega) (Or.inr (Or.inl ⟨hX.2.1, rfl⟩)) hG2.2 $$ HC HN
  iintro %f3 %⟨hcfg3, hrip3, hg3⟩ HN
  iapply xst_rret (ls := ls) hx hok hcfg3 hrip3 (by rw [hg3]; exact hG2) $$ HC HΦ Hsrc
    [HF Lo H1 H39] [HW HGl HV HP HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4043fa`: `return;`: `emit_const(c, undefined)`. -/
theorem xst_rundef (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4043fa#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40440c#64 := ⟨_, rfl⟩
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
  have h6c : (f .GPR)[6]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  ihave #Hu : valOk (f .GPR)[6]! $$ []
  · rw [h6c]; unfold valOk; iright; ileft; ipureintro; exact xff_undef
  rw [bytesOf_qword ra1]
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold lvCs
  icases Hcs with ⟨%cs, %hcs, Hcs⟩
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  iapply xsc_ec hx hcfg hrip c4 c7 (cs := cs) $$ HC HΦ Hu Lo S0 HW HV Hfs HE Hcs
  iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, Hfs, Hcs, HE⟩
  rw [h6c]
  subst hra1
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := xff_const_ok (e0 := e) (e := e) (val := 0xfffa000000000003#64)
    ⟨Em.Ext.refl _, hI, by simp, rfl, Em.PS.refl _⟩ hcs hcl hb1.2 hb1.1
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have hG2 := XsG.of_ret r13 hX
  clear hgpr s6 hG' c4 c7 h6c
  generalize hG3 : f2 .GPR = G3 at *
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  xstep Hc
  iapply xst_rret (ls := ls) hx ok1 hcfg hrip (by rw [hgpr]; exact hG2) $$ HC HΦ Hsrc
    [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt, pStX]
  iframe
  isplitr [Hlc]
  · unfold lvCs; rw [emitIns_ni]; iexists (addC cs 0xfffa000000000003#64); iframe Hcs
    ipureintro; rw [emitIns_nc]
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40423d`: `return`'s value: `undefined` if `cur` is `;` or `}`, else an expression. -/
theorem xst_rchk (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40423d#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc HFr ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, HPr⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  ihave K : ∀ f', ⌜Cfg f' ∧ (f' .RIP = 0x40424d#64 ∨ f' .RIP = 0x4043fa#64) ∧ XsG G0 (f' .GPR)⌝ -∗
      ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
      ptsN (G0[7]! + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
      ptsN (G0[7]! + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [HFr HW HGl HV HN HTl HLp HX HL H2t HPr P1 K4 K5 K6 K7 P2 KD]
  · iintro %f' %⟨hc', hr', hg'⟩ K0 K2 K3
    ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
    ihave HT := cTkX_intro $$ HL H1t H2t
    rcases hr' with hr' | hr'
    · iapply xst_rexp hx hI hc' hr' hg' $$ PP HC HΦ Hsrc HFr [HW HGl HV HT HPr HN HTl HLp HX]
      simp only [xstSt, pStX]
      iframe
    · iapply xst_rundef hx hI hc' hr' hg' $$ HC HΦ Hsrc HFr [HW HGl HV HT HPr HN HTl HLp HX]
      simp only [xstSt, pStX]
      iframe
  have h13 := hG.2
  have h4 := hG.1
  generalize hG' : f .GPR = Gr at *
  rw [show G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 by bv_omega,
    show G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64), ptsN_eq_bytes 4 (G0[7]! + 48#64),
    ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (rw [h13])
  all_goals try pside4
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]
  split at hrip
  rotate_left
  · iapply K $$ %f %⟨hcfg, Or.inl hrip, ⟨(kk 4 (by decide)).trans h4, (kk 13 (by decide)).trans h13⟩⟩
      K0 K2 K3
  have k13 : (f .GPR)[13]! = G0[7]! := (kk 13 (by decide)).trans h13
  have k4 : (f .GPR)[4]! = G0[4]! - 360 := (kk 4 (by decide)).trans h4
  clear kk hgpr s1 s2 s3 hG'
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with K3 (v := BitVec.ofNat 32 t1.len)
  all_goals try (rw [k13])
  all_goals try pside4
  have u1 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = G2[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, u1, vector_set!_getElem!_ne]
  have hG3 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans k4, (kk 13 (by decide)).trans k13⟩
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG3⟩ K0 K2 K3
  clear kk u1 hgpr
  have m13 := hG3.2
  have m4 := hG3.1
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with K2 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try (rw [m13])
  all_goals try mside
  have v1 := hgpr
  have h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try rw [h0]
  · exact (huser t1.off (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  have w1 := hgpr
  xstep Hc
  have w2 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = G4[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, w2, w1, v1, vector_set!_getElem!_ne]
  have hG5 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans m4, (kk 13 (by decide)).trans m13⟩
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG5⟩ K0 K2 K3
  clear kk w1 w2 v1 hgpr h0
  have n13 := hG5.2
  have n4 := hG5.1
  generalize hG6 : f .GPR = G6 at *
  xstep Hc
  have x1 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = G6[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, x1, vector_set!_getElem!_ne]
  have hG7 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans n4, (kk 13 (by decide)).trans n13⟩
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG7⟩ K0 K2 K3
  · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG7⟩ K0 K2 K3

end

end SafeJIT.X86.Sep
