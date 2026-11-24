/-
`statement_inner` (`0x404080`): `for`: after the header (`0x404719`): `expect(")")`, the loop
record, `loop_body`, and the patch of the `continue`s; then `0x4047b7`.
-/
import SafeJIT.X86.Sep.CompStiT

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



private theorem xfu_perm {α : Type} [DecidableEq α] (c B r1 r2 L : List α) :
    (c ++ B ++ (r1 ++ r2 ++ L)).Perm (r2 ++ (c ++ (r1 ++ (B ++ L)))) := by
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404719`: `expect(")")`, the loop record at `rsp + 0x100`, `loop_body`, the `continue`
patches, and then `0x4047b7`. -/
theorem xfor_body (hx : XsE pm' G0 src bs n tb) {e3 : Em} {cj : Option Nat} {tg : Nat}
    {qS : XLs} (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp))) (hJ : e3.JT0 tg e.sp)
    (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404719#64) (hG : XsG G0 (f .GPR))
    (h5 : (f .GPR)[5]! = G0[7]! + 32#64) (h15 : (f .GPR)[15]! = qS.t1.ll)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg) (h3 : (f .GPR)[3]!.setWidth 32 = xfCj cj)
    (h14 : (f .GPR)[14]!.setWidth 32 = 0) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ xlsOk src bs qS -∗ snS (G0[4]! - 360) qS -∗
      (∃ q, snT (G0[4]! - 360) q) -∗ word4 (G0[4]! - 360 + 8#64) -∗
      slots (G0[4]! - 360 + 208#64) 6 -∗ slots (G0[4]! - 104) 6 -∗ slots (G0[4]! - 56) 1 -∗
      xstSt fa G0[7]! src bs s e3 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have hal := hx.2.1
  have := stS_ge n tb
  iintro #HS #PP #HC #HΦ #Hsrc HF Lo H1 HOS HsS HsT W8 H6 Hlp H56
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c5 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `expect(c, ")")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404726#64 := ⟨_, rfl⟩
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
  have k6 : (f .GPR)[6]! = 0x418529#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have k13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have k5 : (f .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h5
  have k15 : (f .GPR)[15]! = qS.t1.ll := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h15
  have k12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h12
  have k3 : (f .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h3
  have k14 : (f .GPR)[14]!.setWidth 32 = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h14
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip k4 k7 xfd_rpar_ro (by decide) k6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret k13 hX2
  have q5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := (hX2.2.2.2 5 (by decide)).trans k5
  have q15 : (f2 .GPR)[15]! = qS.t1.ll := (hX2.2.2.2 15 (by decide)).trans k15
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX2.2.2.2 12 (by decide)]; exact k12
  have q3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hX2.2.2.2 3 (by decide)]; exact k3
  have q14 : (f2 .GPR)[14]!.setWidth 32 = 0 := by
    rw [hX2.2.2.2 14 (by decide)]; exact k14
  clear hgpr s6 k4 k7 k6 k13 k5 k15 k12 k3 k14
  -- the loop record
  ihave H6' := slots_any 6 _ $$ Hlp
  ihave ⟨%bs0, %hl0, Hz⟩ := anyBytes_open _ _ $$ H6'
  clear hcfg hrip
  have hcfg := hX2.1
  have hrip := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  have q14' : gpr32 f2 14 = 0 := by simp only [gpr32]; exact q14
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  simp only [q14'] at hgpr
  xstep Hc
  xstep Hc
  have r7 : (f2 .GPR)[7]! = G0[4]! - 104 := by
    xsreg; rw [g4]; bv_omega
  have r0 : ((f2 .GPR)[0]!).setWidth 32 = 0 := by
    xsreg; rfl
  have r1 : ((f2 .GPR)[1]!).toNat = 12 := by
    xsreg; rfl
  have r5 : (f2 .GPR)[5]! = G0[7]! + 32#64 := by xsreg; exact q5
  have r15 : (f2 .GPR)[15]! = qS.t1.ll := by xsreg; exact q15
  have r12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by xsreg; exact q12
  have r3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by xsreg; exact q3
  have hG1 : XsG G0 (f2 .GPR) := by xsg
  clear hgpr
  iapply (wp_stosl0 (a := 0x404719#64) (bs := xstC5) (d := G0[4]! - 104) (N := 12) (pd := rwPerm)
    (by rw [hl0]) hcfg hrip (by decide) r7 r0 r1 (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) rfl rfl) $$ Hc Hz
  inext
  iintro Hz %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  clear hcfg hrip
  simp only [vectorUpdate, Functions.RDI, Functions.RCX] at hg3
  have hG4 : XsG G0 (f3 .GPR) := by
    rw [hg3]; repeat (first | assumption | refine XsG.set ?_ (by decide) _)
  have m5 : (f3 .GPR)[5]! = G0[7]! + 32#64 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r5
  have m15 : (f3 .GPR)[15]! = qS.t1.ll := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r15
  have m12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r12
  have m3 : (f3 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r3
  have hrip : f3 .RIP = 0x404738#64 := by rw [hrip3]; rfl
  have hcfg := hcfg3
  clear hg3 hG1 r0 r1 r7 r5 r15 r12 r3 hrip3 hcfg3 hG2 g4 g13 hG3 q5 q15 q12 q3 q14
  ihave ⟨Q0, Q8, Q12, QB, QC⟩ := lp_zero _ $$ Hz
  -- `loop_body(c, &loop)` with `continue_target = -1`
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have n4 := hG4.1
  have n13 := hG4.2
  generalize hG5 : f3 .GPR = G5 at *
  have hs8' : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [n4]; bv_omega
  ihave Q8 := ptsN_cong (b := G0[4]! - 360 + 264#64) (by bv_omega) rfl $$ Q8
  ihave Q8 : bytesAt (G0[4]! - 360 + 264#64) rwPerm (bytesOf 4 (0 : BitVec 32)) $$ [Q8]
  · rw [ptsN_eq_bytes]; iexact Q8
  xstep Hc
  xstep Hc
  have s6 := hgpr
  xstep Hc with Q8 writes (bytesOf 4 (0xffffffff#32))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [n4])
  all_goals try pside4
  ihave Q8 := ptsN_of_bytes $$ Q8
  ihave Q8 := ptsN_cong (b := G0[4]! - 104 + 8#64) (by bv_omega) rfl $$ Q8
  have s7 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404753#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have c4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact hs8'
  have c7 : (f3 .GPR)[7]! = G0[7]! := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact n13
  have c6 : (f3 .GPR)[6]! = G0[4]! - 104 := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [n4]; bv_omega
  have c13 : (f3 .GPR)[13]! = G0[7]! := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact n13
  have c5 : (f3 .GPR)[5]! = G0[7]! + 32#64 := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact m5
  have c15 : (f3 .GPR)[15]! = qS.t1.ll := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact m15
  have c12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact m12
  have c3 : (f3 .GPR)[3]!.setWidth 32 = xfCj cj := by
    xsreg; try simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne]
    exact m3
  have hC3 : ChCt e3 (⟨G0[4]! - 104, none, [], []⟩ :: L) := by
    intro l hl t ht
    rcases List.mem_cons.1 hl with rfl | hl
    · cases ht
    · exact hC.ext hX hs3 rfl l hl t ht
  have hI3 : e3.Inv ((cj.toList.map (·, e.sp) ++ B) ++ chOpn L e3.sp) := by
    rw [hs3, List.append_assoc]; exact hI
  rw [bytesOf_qword ra1]
  iapply xsc_lb (e := e3) (B := cj.toList.map (·, e.sp) ++ B) (L := L) (ls := ls) (ct := none) hx
    hcfg hrip c4 c7 c6 (by bv_omega) (by bv_omega) hI3 hC3
    $$ HS HC HΦ Hsrc Lo S0 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX] [Q0 Q8 Q12 QB QC]
  · simp only [xstSt, pStX]; iframe
  · unfold lpS
    simp only [ctBv, pl32, List.map_nil]
    iframe Q8 QB QC
    isplitl [Q0]; · iexists _; iexact Q0
    iexists _; iexact Q12
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨%e5, %ls5, %l', %L2, %⟨⟨X5, hs5, I5, hL5⟩, -⟩, HW, HGl, HV, HP, HN,
    HTl, HLp, HX', Hl⟩
  subst hra1
  have hG6 := XsG.of_ret c13 hX4
  have d5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := (hX4.2.2.2 5 (by decide)).trans c5
  have d15 : (f4 .GPR)[15]! = qS.t1.ll := (hX4.2.2.2 15 (by decide)).trans c15
  have d12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX4.2.2.2 12 (by decide)]; exact c12
  have d3 : (f4 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hX4.2.2.2 3 (by decide)]; exact c3
  obtain ⟨-, hL2⟩ := lp_hd_ct hL5
  rw [hs3] at hs5 I5
  have hJ5 : e5.JT0 tg e.sp := X5.2.1 _ _ hJ
  rw [chOpn_cons, List.map_append] at I5
  have hIp := I5.perm (xfu_perm (cj.toList.map (·, e.sp)) B (l'.br.map (·, e.sp))
    (l'.co.map (·, e.sp)) (chOpn L2 e.sp))
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hco with ⟨%pb, %cap, %⟨hc1, hc2⟩, D1, D2, D3, D4⟩
  have hpl : (pl32 l'.co).length = l'.co.length := by simp [pl32]
  rw [hpl] at hc1 ⊢
  ihave D1 := ptsN_cong (b := G0[4]! - 360 + 288#64) (by bv_omega) rfl $$ D1
  ihave D2 := ptsN_cong (b := G0[4]! - 360 + 296#64) (by bv_omega) rfl $$ D2
  ihave D2 : bytesAt (G0[4]! - 360 + 296#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 l'.co.length))
    $$ [D2]
  · rw [ptsN_eq_bytes]; iexact D2
  clear hcfg hrip
  have hcfg := hX4.1
  have hrip := hX4.2.1
  have g4 := hG6.1
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc with D2 (v := BitVec.ofNat 32 l'.co.length)
  all_goals try (rw [g4]; pside)
  xstep Hc
  ihave D2 := ptsN_of_bytes $$ D2
  have hG8 : XsG G0 (f4 .GPR) := by rw [hgpr]; exact hG6
  have e5' : (f4 .GPR)[5]! = G0[7]! + 32#64 := by rw [hgpr]; exact d5
  have e15 : (f4 .GPR)[15]! = qS.t1.ll := by rw [hgpr]; exact d15
  have e12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by rw [hgpr]; exact d12
  have e3' : (f4 .GPR)[3]!.setWidth 32 = xfCj cj := by rw [hgpr]; exact d3
  have z13 := hG8.2
  clear hgpr hG7 d5 d15 d12 d3 g4
  generalize hG9 : f4 .GPR = G9 at *
  ihave Hfs : bytesAt (G0[7]! + 128#64) rwPerm (bytesOf 8 s) $$ [Hfs]
  · rw [ptsN_eq_bytes]; iexact Hfs
  split at hrip <;> rename_i hz
  · rw [xwh_jle _ (by omega), List.length_eq_zero_iff] at hz
    ihave #Hc7 := xst_c7 $$ HC
    xstep Hc7 with Hfs (v := s)
    all_goals try (rw [z13]; first | pside | mside)
    xstep Hc7
    ihave Hfs := ptsN_of_bytes $$ Hfs
    have hG10 : XsG G0 (f4 .GPR) := by xsg
    have z1 : (f4 .GPR)[1]! = s := by xsreg
    have z5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := by xsreg; exact e5'
    have z15 : (f4 .GPR)[15]! = qS.t1.ll := by xsreg; exact e15
    have z12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by xsreg; exact e12
    have z3 : (f4 .GPR)[3]!.setWidth 32 = xfCj cj := by xsreg; exact e3'
    have hI0 := hIp
    rw [hz, List.map_nil, List.nil_append] at hI0
    iapply xfor_tc (qS := qS) (e4 := e5) (l := l') (L' := L2) (cj := cj) (tg := tg) hx
      (hX.trans X5) hs5 hI0 hJ5 hL2 hcfg hrip hG10 z1 z5 z15 z12 z3
      $$ PP HC HΦ Hsrc HF Lo H1 HOS HsS HsT W8 H6 [Hnx Hct Hw Hbr D1 D2 D3 D4] H56
        [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX']
    · unfold lpS plAt; iframe Hnx Hct Hw Hbr
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D3 D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      iapply ptsN_cong (by bv_omega) rfl $$ D2
    · simp only [xstSt, pStX]; iframe
  · rw [xwh_jle _ (by omega)] at hz
    xstep Hc with Hfs (v := s)
    all_goals try (rw [z13]; first | pside | mside)
    xstep Hc
    have q3' : gpr32 f4 3 = xfCj cj := by simp only [gpr32]; xsreg; exact e3'
    xstep Hc
    simp only [q3'] at hgpr
    ihave Hfs := ptsN_of_bytes $$ Hfs
    have hG10 : XsG G0 (f4 .GPR) := by xsg
    have k0 : (f4 .GPR)[0]! = s := by xsreg
    have k2 : (f4 .GPR)[2]! = BitVec.ofNat 64 0 := by xsreg; done
    have k7 : (f4 .GPR)[7]!.setWidth 32 = xfCj cj := by
      xsreg; apply BitVec.eq_of_toNat_eq; simp
    have k5 : (f4 .GPR)[5]! = G0[7]! + 32#64 := by xsreg; exact e5'
    have k15 : (f4 .GPR)[15]! = qS.t1.ll := by xsreg; exact e15
    have k12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by xsreg; exact e12
    clear hgpr
    iapply xfor_co (pb := pb) (cap := cap) (br := l'.co)
      (R := cj.toList.map (·, e.sp) ++ (l'.br.map (·, e.sp) ++ (B ++ chOpn L2 e.sp))) hc1 hc2
      l'.co.length 0 f4 e5 (by omega) (by omega) hcfg hrip hG10 k0 k2
      (by rw [List.drop_zero, hs5]; exact hIp) $$ HC Hfs HE D1 D2 D4
    iintro %f' %e' %⟨hc', hr', hx', h1', hk', hext, hsp', hI', hnc, hnl, hni⟩ Hfs HE D1 D2 D4
    clear hcfg hrip
    have hcfg := hc'
    have hrip := hr'
    have w7 : gpr32 f' 7 = xfCj cj := by
      simp only [gpr32]
      rw [hk' 7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k7
    have w5 : (f' .GPR)[5]! = G0[7]! + 32#64 :=
      (hk' 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans k5
    have w15 : (f' .GPR)[15]! = qS.t1.ll :=
      (hk' 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans k15
    have w12 : (f' .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
      rw [hk' 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k12
    clear hk'
    generalize hG11 : f' .GPR = G11 at *
    xstep Hc
    simp only [w7] at hgpr
    have hG12 : XsG G0 (f' .GPR) := by xsg
    have t1 : (f' .GPR)[1]! = s := by xsreg; exact h1'
    have t5 : (f' .GPR)[5]! = G0[7]! + 32#64 := by xsreg; exact w5
    have t15 : (f' .GPR)[15]! = qS.t1.ll := by xsreg; exact w15
    have t12 : (f' .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by xsreg; exact w12
    have t3 : (f' .GPR)[3]!.setWidth 32 = xfCj cj := by
      xsreg; apply BitVec.eq_of_toNat_eq; simp
    ihave Hcs := lvCs_mono hnc hni $$ Hcs
    iapply xfor_tc (qS := qS) (e4 := e') (l := l') (L' := L2) (cj := cj) (tg := tg) hx
      (hX.trans (X5.trans hext)) (hsp'.trans hs5) hI' (hext.2.1 _ _ hJ5) hL2 hcfg hrip hG12
      t1 t5 t15 t12 t3
      $$ PP HC HΦ Hsrc HF Lo H1 HOS HsS HsT W8 H6 [Hnx Hct Hw Hbr D1 D2 D3 D4] H56
        [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX']
    · unfold lpS plAt; iframe Hnx Hct Hw Hbr
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D3 D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      iapply ptsN_cong (by bv_omega) rfl $$ D2
    · simp only [xstSt, pStX]; rw [hnl]; iframe

end

end SafeJIT.X86.Sep
