/-
`statement_inner` (`0x404080`): `for`: after the body, set the loop barrier, snapshot the lexer
state, rewind to the update clause and compile it unless it is empty (`0x4047b7`).
-/
import SafeJIT.X86.Sep.CompStiQ
import SafeJIT.X86.Sep.CompTokIsX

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


private theorem xfr_lo64 (z : BitVec 512) (v : BitVec 64) :
    (setXmm z (BitVec.setWidth 128 v)).extractLsb' 0 64 = v := by
  unfold setXmm; bv_decide

private theorem xfr_lo128 (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  unfold setXmm; bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4047b7`: set the loop barrier, snapshot the lexer state into T and restore it from S. -/
theorem xfor_snap {qS qT : XLs} {e4 : Em} {f : Regs} (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4047b7#64) (hG : XsG G0 (f .GPR)) (h1 : (f .GPR)[1]! = s)
    (h5 : (f .GPR)[5]! = G0[7]! + 32#64) (h15 : (f .GPR)[15]! = qS.t1.ll) :
    ⊢ □ cCtx pm fa fn -∗ snS (G0[4]! - 360) qS -∗ (∃ q, snT (G0[4]! - 360) q) -∗
      xlsB G0[7]! qT -∗ emAt s e4 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4048f0#64 ∧ (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 7 → j ≠ 14 →
          (f' .GPR)[j]! = (f .GPR)[j]!) ∧ (f' .GPR)[7]! = G0[7]! + 32#64 ∧
          (f' .GPR)[6]! = 0x418529#64 ∧ (f' .GPR)[14]!.setWidth 32 = qT.t1.k⌝ -∗
        snS (G0[4]! - 360) qS -∗ snT (G0[4]! - 360) qT -∗ xlsB G0[7]! qS -∗ emAt s e4.label -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hal := hx.2.1
  unfold snS snT
  iintro #HC ⟨P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13⟩
    ⟨%q, A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13⟩
    ⟨B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18⟩ HE K
  ihave #Hc := xst_c5 $$ HC
  ihave ⟨%hl, Hlen, ⟨%b, Hbar⟩, KE⟩ := emAt_label $$ HE
  ihave Hlen : bytesAt (s + 24#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 e4.len)) $$ [Hlen]
  · rw [ptsN_eq_bytes]; iexact Hlen
  ihave Hbar : bytesAt (s + 24688#64) rwPerm (bytesOf 4 b) $$ [Hbar]
  · rw [ptsN_eq_bytes]; iexact Hbar
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hal32 : BitVec.extractLsb' 0 4 (Gr[4]! + 32#64) = 0#4 := by
    rw [h4, show G0[4]! - (360 : BitVec 64) + 32#64 = G0[4]! - BitVec.ofNat 64 328 by bv_omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_zero]
    omega
  have hal176 : BitVec.extractLsb' 0 4 (Gr[4]! + 176#64) = 0#4 := by
    rw [h4, show G0[4]! - (360 : BitVec 64) + 176#64 = G0[4]! - BitVec.ofNat 64 184 by bv_omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_zero]
    omega
  xstep Hc with Hlen (v := BitVec.ofNat 32 e4.len)
  all_goals try (rw [h1]; pside)
  xstep Hc with B3 (v := qT.t1.k)
  all_goals try (rw [h13]; pside)
  have e14 : (f .GPR)[14]!.setWidth 32 = qT.t1.k := by xsreg; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc with B0 (v := qT.v0)
  all_goals try qside h13
  xstep Hc with B7 (v := qT.t1.nm)
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = BitVec.ofNat 32 e4.len := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with Hbar writes (bytesOf 4 (BitVec.ofNat 32 e4.len))
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h1]; pside)
  xstep Hc with B1 (v := qT.b)
  all_goals try (rw [h13]; pside)
  xstep Hc with B15 (v := qT.t2.nm)
  all_goals try (rw [h13]; pside)
  xstep Hc with A0 writes (bytesOf 16 qT.v0)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try qside h4
  all_goals try exact hal32
  xstep Hc with P0 (v := qS.v0)
  all_goals try qside h4
  all_goals try exact hal176
  xstep Hc with A1 writes (bytesOf 8 qT.b)
  all_goals try (rw [h4]; pside)
  xstep Hc with B2 (v := qT.ln)
  all_goals try (rw [h13]; pside)
  xstep Hc with A5 writes (bytesOf 8 qT.t1.nm)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qT.ln := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with A2 writes (bytesOf 4 qT.ln)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h4]; pside)
  xstep Hc with B5 (v := qT.t1.o)
  all_goals try (rw [h13]; pside)
  xstep Hc with A11 writes (bytesOf 8 qT.t2.nm)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with A3 writes (bytesOf 8 qT.t1.o)
  all_goals try (rw [h4]; pside)
  xstep Hc with B6 (v := qT.t1.ll)
  all_goals try (rw [h13]; pside)
  xstep Hc with A4 writes (bytesOf 8 qT.t1.ll)
  all_goals try (rw [h4]; pside)
  xstep Hc with B8 (v := qT.t1.st)
  all_goals try (rw [h13]; pside)
  xstep Hc with A6 writes (bytesOf 8 qT.t1.st)
  all_goals try (rw [h4]; pside)
  xstep Hc with B9 (v := qT.t1.sl)
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = qT.t1.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with A7 writes (bytesOf 4 qT.t1.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h4]; pside)
  xstep Hc with B11 (v := qT.t2.k)
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = qT.t2.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with A8 writes (bytesOf 4 qT.t2.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h4]; pside)
  xstep Hc with B13 (v := qT.t2.o)
  all_goals try (rw [h13]; pside)
  xstep Hc with A9 writes (bytesOf 8 qT.t2.o)
  all_goals try (rw [h4]; pside)
  xstep Hc with B14 (v := qT.t2.ll)
  all_goals try (rw [h13]; pside)
  xstep Hc with A10 writes (bytesOf 8 qT.t2.ll)
  all_goals try (rw [h4]; pside)
  xstep Hc with B16 (v := qT.t2.st)
  all_goals try (rw [h13]; pside)
  xstep Hc with A12 writes (bytesOf 8 qT.t2.st)
  all_goals try (rw [h4]; pside)
  xstep Hc with B17 (v := qT.t2.sl)
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = qT.t2.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with A13 writes (bytesOf 4 qT.t2.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h4]; pside)
  -- restore S
  xstep Hc with B0 writes (bytesOf 16 qS.v0)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try qside h13
  xstep Hc with P1 (v := qS.b)
  all_goals try (rw [h4]; pside)
  xstep Hc with P11 (v := qS.t2.nm)
  all_goals try (rw [h4]; pside)
  xstep Hc with P5 (v := qS.t1.nm)
  all_goals try (rw [h4]; pside)
  xstep Hc with B6 writes (bytesOf 8 qS.t1.ll)
  all_goals try (rw [h15])
  all_goals try (rw [h13]; pside)
  xstep Hc with B1 writes (bytesOf 8 qS.b)
  all_goals try (rw [h13]; pside)
  xstep Hc with P2 (v := qS.ln)
  all_goals try (rw [h4]; pside)
  xstep Hc with B7 writes (bytesOf 8 qS.t1.nm)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = qS.ln := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B2 writes (bytesOf 4 qS.ln)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h13]; pside)
  xstep Hc with P3 (v := qS.t1.k)
  all_goals try (rw [h4]; pside)
  xstep Hc with B15 writes (bytesOf 8 qS.t2.nm)
  all_goals try (simp only [xfr_lo64, xfr_lo128])
  all_goals try (rw [h13]; pside)
  have e0 : gpr32 f 0 = qS.t1.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B3 writes (bytesOf 4 qS.t1.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h13]; pside)
  xstep Hc with P4 (v := qS.t1.o)
  all_goals try (rw [h4]; pside)
  xstep Hc with B5 writes (bytesOf 8 qS.t1.o)
  all_goals try (rw [h13]; pside)
  xstep Hc with P6 (v := qS.t1.st)
  all_goals try (rw [h4]; pside)
  xstep Hc with B8 writes (bytesOf 8 qS.t1.st)
  all_goals try (rw [h13]; pside)
  xstep Hc with P7 (v := qS.t1.sl)
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qS.t1.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B9 writes (bytesOf 4 qS.t1.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h13]; pside)
  xstep Hc with P8 (v := qS.t2.k)
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qS.t2.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B11 writes (bytesOf 4 qS.t2.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h13]; pside)
  xstep Hc with P9 (v := qS.t2.o)
  all_goals try (rw [h4]; pside)
  xstep Hc with B13 writes (bytesOf 8 qS.t2.o)
  all_goals try (rw [h13]; pside)
  xstep Hc with P10 (v := qS.t2.ll)
  all_goals try (rw [h4]; pside)
  xstep Hc with B14 writes (bytesOf 8 qS.t2.ll)
  all_goals try (rw [h13]; pside)
  xstep Hc with P12 (v := qS.t2.st)
  all_goals try (rw [h4]; pside)
  xstep Hc with B16 writes (bytesOf 8 qS.t2.st)
  all_goals try (rw [h13]; pside)
  xstep Hc with P13 (v := qS.t2.sl)
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qS.t2.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B17 writes (bytesOf 4 qS.t2.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [h13]; pside)
  have hP : Cfg f ∧ f .RIP = 0x4048f0#64 ∧ (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 7 → j ≠ 14 →
      (f .GPR)[j]! = Gr[j]!) ∧ (f .GPR)[7]! = G0[7]! + 32#64 ∧ (f .GPR)[6]! = 0x418529#64 ∧
      (f .GPR)[14]!.setWidth 32 = qT.t1.k := by
    refine ⟨hcfg, hrip, fun j h0 h6 h7 h14 => ?_, ?_, ?_, ?_⟩
    · rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h6), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h14)]
    · xsreg; exact h5
    · xsreg
    · xsreg; bv_decide
  ihave Hbar := ptsN_of_bytes $$ Hbar
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HE := KE $$ Hlen Hbar
  ispecialize K $$ %f %hP
  iapply K $$ [P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]
    [A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13] [B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18] HE
  · iframe
  · iframe
  · simp only [xlsB]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404bc4`: the update clause `parse_prec(c, 1); emit_pop(c)`, then `0x4048fd`. -/
theorem xfor_upd (hx : XsE pm' G0 src bs n tb) {e4 : Em} {l : Lp} {L' : List Lp} {cj : Option Nat}
    {tg : Nat} {qT : XLs} (hX : e.Ext e4) (hs4 : e4.sp = e.sp)
    (hI : e4.Inv (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))))
    (hJ : e4.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404bc4#64) (hG : XsG G0 (f .GPR))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg) (h3 : (f .GPR)[3]!.setWidth 32 = xfCj cj)
    (h14 : (f .GPR)[14]!.setWidth 32 = qT.t1.k) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ xlsOk src bs qT -∗ snT (G0[4]! - 360) qT -∗
      word4 (G0[4]! - 360 + 8#64) -∗ (∃ q, snS (G0[4]! - 360) q) -∗
      slots (G0[4]! - 360 + 208#64) 6 -∗ lpS (G0[4]! - 104) l -∗ slots (G0[4]! - 56) 1 -∗
      xstSt fa G0[7]! src bs s e4 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc HF Lo H1 HO HsT W8 HsS H6 Hl H56 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404bd1#64 := ⟨_, rfl⟩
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
  have r3 : (f .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h3
  have r12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h12
  have r14 : (f .GPR)[14]!.setWidth 32 = qT.t1.k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h14
  rw [bytesOf_qword ra1]
  iapply xsc_pp hx hcfg hrip c4 c7 c6 (by decide) hI $$ PP HC HΦ Hsrc Lo S0 HW HGl HV HP HN
  iintro %f2 %⟨hX2, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e1, %hok, HW, HGl, HV, HP, HN⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by rw [hX2.2.2.2 3 (by decide)]; exact r3
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX2.2.2.2 12 (by decide)]; exact r12
  have q14 : (f2 .GPR)[14]!.setWidth 32 = qT.t1.k := by rw [hX2.2.2.2 14 (by decide)]; exact r14
  clear hgpr s6 c4 c7 c6 r13 r3 r12 r14 hG' hs8
  clear hcfg hrip
  have hcfg := hX2.1
  have hrip := hX2.2.1
  -- `emit_pop(c)`
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404bd9#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13
  have d13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  have d3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q3
  have d12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q12
  have d14 : (f2 .GPR)[14]!.setWidth 32 = qT.t1.k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact q14
  rw [bytesOf_qword ra1]
  obtain ⟨X2, I2, hs2, -, P2⟩ := hok
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xsc_pop hx hcfg hrip d4 d7 I2 (by omega) $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG4 := XsG.of_ret d13 hX3
  have e3 : (f3 .GPR)[3]!.setWidth 32 = xfCj cj := by rw [hX3.2.2.2 3 (by decide)]; exact d3
  have e12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX3.2.2.2 12 (by decide)]; exact d12
  have e14 : (f3 .GPR)[14]!.setWidth 32 = qT.t1.k := by rw [hX3.2.2.2 14 (by decide)]; exact d14
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  obtain ⟨I3, X3, hs3⟩ := Em.emitPop_inv' I2 (P2.of_sp (by omega)) (by omega) hbd.1
  clear hgpr s6 d4 d7 d13 d3 d12 d14 hG3 hs8
  clear hcfg hrip
  have hcfg := hX3.1
  have hrip := hX3.2.1
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc
  ihave Hcs := lvCs_mono (emitPop_nc _) (emitPop_ni _) $$ Hcs
  ihave HS : xstSt fa G0[7]! src bs s e1.emitPop ls L' n tb $$
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xstSt, pStX, emitPop_nl]; iframe
  ihave ⟨⟨%q, -, HB⟩, HR⟩ := xf_st_open $$ HS
  iapply xfor_jb (e5 := e1.emitPop) hx (hX.trans (X2.trans X3)) (by omega) I3
    ((X2.trans X3).2.1 _ _ hJ) hL hcfg hrip (by rw [hgpr]; exact hG4) (by rw [hgpr]; exact e12)
    (by rw [hgpr]; exact e3) (by rw [hgpr]; exact e14)
    $$ HC HΦ HF Lo H1 HO HsT W8 HsS H6 Hl H56 [HB] HR
  iexists q; iexact HB

end

end SafeJIT.X86.Sep
