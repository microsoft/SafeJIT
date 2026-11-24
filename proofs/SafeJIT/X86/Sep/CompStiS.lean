/-
`statement_inner` (`0x404080`): `for`: after the body (`0x4047b7`): the barrier, the snapshot, and
`tok_is(&c->cur, ")")` deciding whether there is an update clause.
-/
import SafeJIT.X86.Sep.CompStiR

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


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4047b7`: the loop barrier, snapshot T, restore S, and compile the update clause unless the
next token is `)`; then `0x4048fd`. -/
theorem xfor_tc (hx : XsE pm' G0 src bs n tb) {e4 : Em} {l : Lp} {L' : List Lp} {cj : Option Nat}
    {tg : Nat} {qS : XLs} (hX : e.Ext e4) (hs4 : e4.sp = e.sp)
    (hI : e4.Inv (cj.toList.map (·, e.sp) ++ (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))))
    (hJ : e4.JT0 tg e.sp) (hL : L'.map Lp.hd = L.map Lp.hd)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4047b7#64) (hG : XsG G0 (f .GPR))
    (h1 : (f .GPR)[1]! = s) (h5 : (f .GPR)[5]! = G0[7]! + 32#64) (h15 : (f .GPR)[15]! = qS.t1.ll)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg) (h3 : (f .GPR)[3]!.setWidth 32 = xfCj cj) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstLo G0 n tb -∗
      slots (G0[4]! - 368) 1 -∗ xlsOk src bs qS -∗ snS (G0[4]! - 360) qS -∗
      (∃ q, snT (G0[4]! - 360) q) -∗ word4 (G0[4]! - 360 + 8#64) -∗
      slots (G0[4]! - 360 + 208#64) 6 -∗ lpS (G0[4]! - 104) l -∗ slots (G0[4]! - 56) 1 -∗
      xstSt fa G0[7]! src bs s e4 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hx.2.2.1
  have := stS_ge n tb
  have hLb := e4.label_inv hI
  have hJ' : e4.label.JT0 tg e.sp := hLb.2.1.2.1 _ _ hJ
  iintro #PP #HC #HΦ #Hsrc HF Lo H1 HOS HsS HsT W8 H6 Hl H56 HS
  ihave ⟨⟨%qT, HOT, HB⟩, HR⟩ := xf_st_open $$ HS
  unfold xfRs
  icases HR with ⟨HW, HGl, HV, Hfs, HE, Hcs, Hlc, HN, HTl, HLp⟩
  iapply xfor_snap (qS := qS) (qT := qT) (e4 := e4) hx hcfg hrip hG h1 h5 h15 $$ HC HsS HsT HB HE
  clear hcfg hrip
  iintro %f1 %⟨hcfg, hrip, hk1, h71, h61, h141⟩ HsS HsT HB HE
  ihave #Hc := xst_c5 $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #Hrp := ol_lit xfd_rpar_ro (by decide) $$ HC
  ihave HB := (xls_flat G0[7]! qS).2 $$ HB
  ihave ⟨HT, HX⟩ := xf_ls_close $$ [HOS HB]
  · iframe
  ihave ⟨%o, %ln, %t1, %t2, HLx, T1, T2⟩ := cTkX_eq.1 $$ HT
  have g4 : (f1 .GPR)[4]! = G0[4]! - 360 :=
    (hk1 4 (by decide) (by decide) (by decide) (by decide)).trans hG.1
  have g13 : (f1 .GPR)[13]! = G0[7]! :=
    (hk1 13 (by decide) (by decide) (by decide) (by decide)).trans hG.2
  have g3 : (f1 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hk1 3 (by decide) (by decide) (by decide) (by decide)]; exact h3
  have g12 : (f1 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hk1 12 (by decide) (by decide) (by decide) (by decide)]; exact h12
  clear hk1 h12 h3 h1 h5 h15 hG
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 4 (by omega) hsl (a := G0[4]! - 368 - 32) (by bv_omega) $$ Lo
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  generalize hG1 : f1 .GPR = G1 at *
  have hs8 : G1[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4048f5#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f1 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hs8
  have c7 : (f1 .GPR)[7]! = G0[7]! + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h71
  have c6 : (f1 .GPR)[6]! = 0x418529#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h61
  have r13 : (f1 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13
  have r3 : (f1 .GPR)[3]!.setWidth 32 = xfCj cj := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
  have r12 : (f1 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g12
  have r14 : (f1 .GPR)[14]!.setWidth 32 = qT.t1.k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h141
  have M := tok_is_x (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (src := src)
    (bs := bs) (t := t1) (p := pm) (s := [41]) hcfg hrip rfl hpm
  rw [c4, c7, c6] at M
  iapply M $$ Ht Hsrc Hrp T1 Hsp S0
  iintro %f2 %hX2 ⟨T1, Hsp⟩ S0
  subst hra1
  clear M
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 4 (by omega) hsl (a := G0[4]! - 368 - 32) (by bv_omega) $$ Hb Hsp
  have hG2 := XsG.of_ret r13 hX2
  have q3 : (f2 .GPR)[3]!.setWidth 32 = xfCj cj := by rw [hX2.2.2.2 3 (by decide)]; exact r3
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 tg := by
    rw [hX2.2.2.2 12 (by decide)]; exact r12
  have q14 : (f2 .GPR)[14]!.setWidth 32 = qT.t1.k := by rw [hX2.2.2.2 14 (by decide)]; exact r14
  clear hgpr c4 c7 c6 r13 r3 r12 r14 hs8 hG1 g4 g13 g3 g12 h71 h61 h141 hcfg hrip
  have hcfg := hX2.1
  have hrip := hX2.2.1
  generalize hG2' : f2 .GPR = G2 at *
  ihave HT := cTkX_intro $$ HLx T1 T2
  ihave Hcs := lvCs_mono (e' := e4.label) (Em.label_nc e4) (Em.label_ni e4) $$ Hcs
  ihave HS : xstSt fa G0[7]! src bs s e4.label ls L' n tb $$
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xstSt, pStX, Em.label_nl]; iframe
  xstep Hc
  have t1 := hgpr
  xstep Hc
  have kk : f2 .GPR = G2 := by rw [hgpr]
  rw [← kk] at hG2 q12 q3 q14
  split at hrip
  · iapply xfor_upd (e4 := e4.label) hx (hX.trans hLb.2.1) (by rw [Em.label_sp, hs4]) hLb.1 hJ' hL
      hcfg hrip hG2 q12 q3 q14 $$ PP HC HΦ Hsrc HF Lo S0 HOT HsT W8 [HsS] H6 Hl H56 HS
    iexists qS; iexact HsS
  · ihave ⟨⟨%q, -, HB⟩, HR⟩ := xf_st_open $$ HS
    iapply xfor_jb (e5 := e4.label) hx (hX.trans hLb.2.1) (by rw [Em.label_sp, hs4]) hLb.1 hJ' hL
      hcfg hrip hG2 q12 q3 q14 $$ HC HΦ HF Lo S0 HOT HsT W8 [HsS] H6 Hl H56 [HB] HR
    · iexists qS; iexact HsS
    · iexists q; iexact HB

end

end SafeJIT.X86.Sep
