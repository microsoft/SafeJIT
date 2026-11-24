/-
`statement_inner` (`0x404080`): `for`: restore the lexer state after the update clause, jump back
to the condition and patch its exit jump (`0x4048fd`).
-/
import SafeJIT.X86.Sep.CompStiP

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

private theorem xfq_lo64 (z : BitVec 512) (v : BitVec 64) :
    (setXmm z (BitVec.setWidth 128 v)).extractLsb' 0 64 = v := by
  unfold setXmm; bv_decide

private theorem xfq_lo128 (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  unfold setXmm; bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4048fd`: restore the lexer state saved before the update clause. -/
theorem xfor_rT {qT : XLs} {f : Regs} (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4048fd#64) (hG : XsG G0 (f .GPR))
    (h14 : (f .GPR)[14]!.setWidth 32 = qT.t1.k) :
    ⊢ □ cCtx pm fa fn -∗ snT (G0[4]! - 360) qT -∗ (∃ q, xlsB G0[7]! q) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x404992#64 ∧ (∀ j, j ≠ 6 → j ≠ 7 → j ≠ 0 →
          (f' .GPR)[j]! = (f .GPR)[j]!) ∧ (f' .GPR)[7]! = G0[7]! ∧
          (f' .GPR)[6]!.setWidth 32 = (f .GPR)[12]!.setWidth 32⌝ -∗
        snT (G0[4]! - 360) qT -∗ xlsB G0[7]! qT -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hal := hx.2.1
  unfold snT
  iintro #HC ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13⟩
    ⟨%q, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18⟩ K
  ihave #Hc := xst_c6 $$ HC
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hal32 : BitVec.extractLsb' 0 4 (Gr[4]! + 32#64) = 0#4 := by
    rw [h4, show G0[4]! - (360 : BitVec 64) + 32#64 = G0[4]! - BitVec.ofNat 64 328 by bv_omega]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_zero]
    omega
  xstep Hc with A1 (v := qT.b)
  all_goals try (rw [h4]; pside)
  have s1 := hgpr
  have e14 : gpr32 f 14 = qT.t1.k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  xstep Hc with B3 writes (bytesOf 4 qT.t1.k)
  all_goals try (simp only [e14])
  all_goals try (rw [h13]; pside)
  have e12 : gpr32 f 12 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc
  xstep Hc with A0 (v := qT.v0)
  all_goals try qside h4
  all_goals try exact hal32
  xstep Hc with A5 (v := qT.t1.nm)
  all_goals try (rw [h4]; pside)
  xstep Hc with B1 writes (bytesOf 8 qT.b)
  all_goals try (rw [h13]; pside)
  xstep Hc with A2 (v := qT.ln)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with A11 (v := qT.t2.nm)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B0 writes (bytesOf 16 qT.v0)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try qside h13
  have e0 : gpr32 f 0 = qT.ln := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B2 writes (bytesOf 4 qT.ln)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A3 (v := qT.t1.o)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B7 writes (bytesOf 8 qT.t1.nm)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with B5 writes (bytesOf 8 qT.t1.o)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A4 (v := qT.t1.ll)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B15 writes (bytesOf 8 qT.t2.nm)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with B6 writes (bytesOf 8 qT.t1.ll)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A6 (v := qT.t1.st)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B8 writes (bytesOf 8 qT.t1.st)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A7 (v := qT.t1.sl)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qT.t1.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B9 writes (bytesOf 4 qT.t1.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A8 (v := qT.t2.k)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qT.t2.k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B11 writes (bytesOf 4 qT.t2.k)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A9 (v := qT.t2.o)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B13 writes (bytesOf 8 qT.t2.o)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A10 (v := qT.t2.ll)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B14 writes (bytesOf 8 qT.t2.ll)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A12 (v := qT.t2.st)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  xstep Hc with B16 writes (bytesOf 8 qT.t2.st)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  xstep Hc with A13 (v := qT.t2.sl)
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h4]; pside)
  have e0 : gpr32 f 0 = qT.t2.sl := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  xstep Hc with B17 writes (bytesOf 4 qT.t2.sl)
  all_goals try (simp only [e0])
  clear e0
  all_goals try (simp only [xfq_lo64, xfq_lo128])
  all_goals try (rw [h13]; pside)
  have hP : Cfg f ∧ f .RIP = 0x404992#64 ∧ (∀ j, j ≠ 6 → j ≠ 7 → j ≠ 0 → (f .GPR)[j]! = Gr[j]!) ∧
      (f .GPR)[7]! = G0[7]! ∧ (f .GPR)[6]!.setWidth 32 = Gr[12]!.setWidth 32 := by
    refine ⟨hcfg, hrip, fun j h6 h7 h0 => ?_, ?_, ?_⟩
    · rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h6), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7)]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact h13
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e12]
      bv_decide
  ispecialize K $$ %f %hP
  iapply K $$ [A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]
  · iframe
  · simp only [xlsB]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4048fd`: restore the lexer state, jump back to the update clause and patch the condition's
exit jump. -/
theorem xfor_jb (hx : XsE pm' G0 src bs n tb) {e5 : Em} {l : Lp} {L' : List Lp} {cj : Option Nat}
    {tg : Nat} {qT : XLs} (hX : e.Ext e5) (hs5 : e5.sp = e.sp)
    (hI : e5.Inv (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))))
    (hJ : e5.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4048fd#64) (hG : XsG G0 (f .GPR))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg) (h3 : (f .GPR)[3]!.setWidth 32 = xfCj cj)
    (h14 : (f .GPR)[14]!.setWidth 32 = qT.t1.k) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ xlsOk src bs qT -∗ snT (G0[4]! - 360) qT -∗
      word4 (G0[4]! - 360 + 8#64) -∗ (∃ q, snS (G0[4]! - 360) q) -∗
      slots (G0[4]! - 360 + 208#64) 6 -∗ lpS (G0[4]! - 104) l -∗ slots (G0[4]! - 56) 1 -∗
      (∃ q, xlsB G0[7]! q) -∗ xfRs fa G0[7]! s e5 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  iintro #HC #HΦ HF Lo H1 HO HsT W8 ⟨%qS, HsS⟩ H6 Hl H56 HB HR
  ihave #Hc := xst_c6 $$ HC
  iapply xfor_rT hx hcfg hrip hG h14 $$ HC HsT HB
  clear hcfg hrip
  iintro %f1 %⟨hcfg, hrip, hk1, h71, h61⟩ HsT HB
  have g4 : (f1 .GPR)[4]! = G0[4]! - 360 :=
    (hk1 4 (by decide) (by decide) (by decide)).trans hG.1
  have g13 : (f1 .GPR)[13]! = G0[7]! := (hk1 13 (by decide) (by decide) (by decide)).trans hG.2
  have g3 : (f1 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hk1 3 (by decide) (by decide) (by decide)]; exact h3
  have g6 : (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 tg := h61.trans h12
  clear hk1 h61 h12 h3 h14 hG
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  generalize hG1 : f1 .GPR = G1 at *
  have hs8 : G1[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404997#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f1 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hs8
  have c7 : (f1 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h71
  have c6 : (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g6
  have c13 : (f1 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13
  have c3 : (f1 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
  rw [bytesOf_qword ra1]
  unfold xfRs
  icases HR with ⟨HW, HGl, HV, Hfs, HE, Hcs, Hlc, HN, HTl, HLp⟩
  have ht : tg < e5.len + 3 := by have := hJ.2; have := hI.2.2.2.2.2.2.1; omega
  iapply xsc_ejb (e := e5) (tg := tg) hx hcfg hrip c4 c7 c6 ht $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG4 := XsG.of_ret c13 hX3
  have q3 : (f3 .GPR)[3]!.setWidth 32 = xfCj cj := by rw [hX3.2.2.2 3 (by decide)]; exact c3
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hj := jb_eq e5 tg
  have hlen : e5.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
  rw [← hs5] at hJ
  obtain ⟨I5, X5⟩ := e5.jumpBack_inv hI hJ hlen
  have hs5' : (e5.jumpBack tg).sp = e.sp := by rw [hj.2.1, hs5]
  ihave Hcs := lvCs_mono (e' := e5.jumpBack tg) hj.2.2.1 (jb_ni e5 tg) $$ Hcs
  ihave H32 := xf_fclose (G0[4]! - 360) qS qT $$ [W8 HsS HsT]
  · iframe
  ihave H32 := slots_cat 26 6 (a := G0[4]! - 360) (by bv_omega) $$ H32 H6
  clear hgpr c4 c7 c6 c13 c3
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  have e3 : gpr32 f3 3 = xfCj cj := by simp only [gpr32]; exact q3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  simp only [e3] at hrip
  have hG5 : XsG G0 (f3 .GPR) := by rw [hgpr]; exact hG4
  cases cj with
  | none =>
    simp only [xfCj] at hrip
    simp only [show BitVec.ofBool (0xffffffff#32).msb = 1#1 by decide, if_true] at hrip
    simp only [Option.toList, List.map_nil, List.nil_append] at I5
    iapply xfor_chk (e6 := e5.jumpBack tg) (l := l) (L' := L') hx (hX.trans X5) hs5' I5 hL hcfg hrip
      hG5 $$ HC HF Lo H1 H32 Hl H56 [HO HB HW HGl HV Hfs HE Hcs Hlc HN HTl HLp]
    iapply xf_st_close; iframe; unfold xfRs; rw [hj.2.2.2]; iframe
  | some p =>
    have hk5 := I5.key_lt (List.mem_cons_self ..)
    have hp : p < 65538 := by rw [hj.1] at hk5; omega
    have hm : (BitVec.ofNat 32 p).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
    simp only [xfCj, hm] at hrip
    simp only [show (BitVec.ofBool false = 1#1) = False by decide, if_false] at hrip
    ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
    have z4 : (f3 .GPR)[4]! = G0[4]! - 360 := hG5.1
    have z13 : (f3 .GPR)[13]! = G0[7]! := hG5.2
    have z3 : gpr32 f3 3 = BitVec.ofNat 32 p := by
      simp only [gpr32, hgpr]; exact q3
    clear e3 hgpr hG3 hG4 hG5
    generalize hG7 : f3 .GPR = G7 at *
    have hs8 : G7[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [z4]; bv_omega
    xstep Hc
    have s6 := hgpr
    xstep Hc
    have s7 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4049a5#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [hs8])
    all_goals try (subst hra1; mside)
    have k4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s7, s6]
      exact hs8
    have k7 : (f3 .GPR)[7]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s7, s6]
      exact z13
    have k6 : (f3 .GPR)[6]! = BitVec.ofNat 64 p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s7, s6]
      rw [z3]; apply BitVec.eq_of_toNat_eq; simp; omega
    have k13 : (f3 .GPR)[13]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7, s6]; exact z13
    rw [bytesOf_qword ra1]
    iapply xsc_pj (e := e5.jumpBack tg) hcfg hrip k4 k7 k6 hk5 $$ HC S0 Hfs HE
    iintro %f4 %hX4 H1 Hfs HE
    subst hra1
    have hG6 := XsG.of_ret k13 hX4
    obtain ⟨I6, X6⟩ := Em.patch_inv' I5 hs5'.symm
    ihave Hcs := lvCs_mono (e := e5.jumpBack tg) (e' := (e5.jumpBack tg).patch p) rfl rfl $$ Hcs
    iapply xfor_chk (e6 := (e5.jumpBack tg).patch p) (l := l) (L' := L') hx
      (hX.trans (X5.trans X6)) (by rw [Em.patch_sp, hs5']) I6 hL hX4.1 hX4.2.1 hG6
      $$ HC HF Lo H1 H32 Hl H56 [HO HB HW HGl HV Hfs HE Hcs Hlc HN HTl HLp]
    iapply xf_st_close; iframe; unfold xfRs; rw [Em.patch_nl, hj.2.2.2]; iframe


end

end SafeJIT.X86.Sep
