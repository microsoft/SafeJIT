/-
`statement_inner` (`0x404080`): `for`: after the condition, `expect(";")`, snapshot the lexer
state into S and enter the skip loop at depth 0 (`0x4045aa`).
-/
import SafeJIT.X86.Sep.CompStiW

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

private theorem xfx_lo64 (z : BitVec 512) (v : BitVec 64) :
    (setXmm z (BitVec.setWidth 128 v)).extractLsb' 0 64 = v := by
  unfold setXmm; bv_decide

private theorem xfx_lo128 (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  unfold setXmm; bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4045aa`: `expect(";")`, snapshot the lexer state into S (`t1.ll` in R15) and enter the skip
loop at `0x4046bd`. -/
theorem xfor_semi (hx : XsE pm' G0 src bs n tb) {e3 : Em} {cj : Option Nat} {tg : Nat}
    (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp))) (hJ : e3.JT0 tg e.sp)
    (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4045aa#64) (hG : XsG G0 (f .GPR))
    (h5 : (f .GPR)[5]! = G0[7]! + 32#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg) (h3 : (f .GPR)[3]!.setWidth 32 = xfCj cj) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ slots (G0[4]! - 360) 39 -∗
      xstSt fa G0[7]! src bs s e3 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have hal := hx.2.1
  have := stS_ge n tb
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 H39 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c4 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `expect(c, ";")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4045ba#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have k7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have k6 : (f .GPR)[6]! = 0x41817c#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have k13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have k5 : (f .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h5
  have k12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h12
  have k3 : (f .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h3
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip k4 k7 xst_semi_ro (by decide) k6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret k13 hX2
  have q5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := (hX2.2.2.2 5 (by decide)).trans k5
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX2.2.2.2 12 (by decide)]; exact k12
  have q3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hX2.2.2.2 3 (by decide)]; exact k3
  clear hgpr s6 k4 k7 k6 k13 k5 k12 k3
  -- the snapshot S
  ihave HSt : xstSt fa G0[7]! src bs s e3 ls L n tb $$ [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xstSt, pStX]; iframe
  ihave ⟨⟨%q, #HO, HB⟩, HRs⟩ := xf_st_open $$ HSt
  icases HB with ⟨B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17,
    B18⟩
  ihave ⟨H26, H13⟩ := (slots_split (a := G0[4]! - 360) (b := G0[4]! - 360 + 208#64) 26 13
    (by bv_omega)).1 $$ H39
  ihave ⟨H6, H7⟩ := (slots_split (a := G0[4]! - 360 + 208#64) (b := G0[4]! - 104) 6 7
    (by bv_omega)).1 $$ H13
  ihave ⟨Hlp, H56⟩ := (slots_split (a := G0[4]! - 104) (b := G0[4]! - 56) 6 1
    (by bv_omega)).1 $$ H7
  ihave ⟨W8, ⟨%q0, HsS⟩, HsT⟩ := xf_fopen _ $$ H26
  iunfold snS at HsS
  icases HsS with ⟨P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13⟩
  clear hcfg hrip
  have hcfg := hX2.1
  have hrip := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hal176 : BitVec.extractLsb' 0 4 (G3[4]! + 176#64) = 0#4 := by
    rw [g4, show G0[4]! - (360 : BitVec 64) + 176#64 = G0[4]! - BitVec.ofNat 64 184 by bv_omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_zero]
    omega
  xstep Hc with B1 (v := q.b)
  all_goals try (rw [g13]; pside)
  xstep Hc with B0 (v := q.v0)
  all_goals try qside g13
  xstep Hc with B7 (v := q.t1.nm)
  all_goals try (rw [g13]; pside)
  xstep Hc with B6 (v := q.t1.ll)
  all_goals try (rw [g13]; pside)
  xstep Hc with P1 writes (bytesOf 8 q.b)
  all_goals try (rw [g4]; pside)
  xstep Hc with B2 (v := q.ln)
  all_goals try (rw [g13]; pside)
  xstep Hc with P0 writes (bytesOf 16 q.v0)
  all_goals try (simp only [xfx_lo64, xfx_lo128])
  all_goals try qside g4
  all_goals try exact hal176
  xstep Hc with B15 (v := q.t2.nm)
  all_goals try (rw [g13]; pside)
  have e0 : gpr32 f2 0 = q.ln := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with P2 writes (bytesOf 4 q.ln)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [g4]; pside)
  xstep Hc with B3 (v := q.t1.k)
  all_goals try (rw [g13]; pside)
  xstep Hc with P5 writes (bytesOf 8 q.t1.nm)
  all_goals try (simp only [xfx_lo64, xfx_lo128])
  all_goals try (rw [g4]; pside)
  have e0 : gpr32 f2 0 = q.t1.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with P3 writes (bytesOf 4 q.t1.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [g4]; pside)
  xstep Hc with B5 (v := q.t1.o)
  all_goals try (rw [g13]; pside)
  xstep Hc with P11 writes (bytesOf 8 q.t2.nm)
  all_goals try (simp only [xfx_lo64, xfx_lo128])
  all_goals try (rw [g4]; pside)
  xstep Hc with P4 writes (bytesOf 8 q.t1.o)
  all_goals try (rw [g4]; pside)
  xstep Hc with B8 (v := q.t1.st)
  all_goals try (rw [g13]; pside)
  xstep Hc with P6 writes (bytesOf 8 q.t1.st)
  all_goals try (rw [g4]; pside)
  xstep Hc with B9 (v := q.t1.sl)
  all_goals try (rw [g13]; pside)
  have e0 : gpr32 f2 0 = q.t1.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with P7 writes (bytesOf 4 q.t1.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [g4]; pside)
  xstep Hc with B11 (v := q.t2.k)
  all_goals try (rw [g13]; pside)
  have e0 : gpr32 f2 0 = q.t2.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with P8 writes (bytesOf 4 q.t2.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [g4]; pside)
  xstep Hc with B13 (v := q.t2.o)
  all_goals try (rw [g13]; pside)
  xstep Hc with P9 writes (bytesOf 8 q.t2.o)
  all_goals try (rw [g4]; pside)
  xstep Hc with B14 (v := q.t2.ll)
  all_goals try (rw [g13]; pside)
  xstep Hc with P10 writes (bytesOf 8 q.t2.ll)
  all_goals try (rw [g4]; pside)
  xstep Hc with B16 (v := q.t2.st)
  all_goals try (rw [g13]; pside)
  xstep Hc with P12 writes (bytesOf 8 q.t2.st)
  all_goals try (rw [g4]; pside)
  xstep Hc with B17 (v := q.t2.sl)
  all_goals try (rw [g13]; pside)
  have e0 : gpr32 f2 0 = q.t2.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with P13 writes (bytesOf 4 q.t2.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (rw [g4]; pside)
  xstep Hc
  have hR : XfRg G0 q tg cj (f2 .GPR) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · xsreg; exact g4
    · xsreg; exact g13
    · xsreg; exact q5
    · xsreg
    · xsreg; exact q12
    · xsreg; exact q3
  ihave HsS : snS (G0[4]! - 360) q $$ [P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]
  · unfold snS; iframe
  ihave HSt := xf_st_close (src := src) (bs := bs) (q := q) $$ [HO HRs B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16
    B17 B18]
  · simp only [xlsB]; iframe; iexact HO
  ihave K := xfor_skip hx hX hs3 hI hJ hC $$ HS PP HC HΦ Hsrc HO
  iapply K $$ %f2 %((f2 .GPR)[14]!.setWidth 32) %⟨hcfg, hrip, hR, rfl⟩ [HF Lo H1 HsS HsT W8 Hlp H56]
    H6 HSt
  simp only [xforR]; iframe

end

end SafeJIT.X86.Sep
