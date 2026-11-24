/-
`function_declaration` (`0x403df0`): from `0x403e50` (after `global_index`): clear the new
`FnState` (`memset`), save the old one at its head, and allocate the `Function` (`xmalloc`).
-/
import SafeJIT.X86.Sep.CompFDE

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

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403e50` (RAX = the global's index): `memset(&fs, 0, sizeof fs)`, `fs.enclosing = c->fs`,
`fn = xmalloc(sizeof *fn)`. -/
theorem xfd_alloc (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {nm : Addr} {sn : List Byte} {ig : Nat} (hig : ig < 4096)
    (hnm : nm ≠ 0 ∧ sn.length ≤ bs.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403e50#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 ig)
    (h3 : (f .GPR)[3]! = G0[7]!) (h12 : (f .GPR)[12]! = nm) (h13 : (f .GPR)[13]! = xfdS G0)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ cstrQ nm .discard rwPerm sn -∗
      xfdF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xfdLo G0 n tb -∗
      slots (G0[4]! - 24808) 6 -∗ slots (xfdS G0) 3089 -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗
      nestAt G0[7]! n -∗ tlAt s tb -∗ lpAt s L -∗ cxX G0[7]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc #Hnm HF Lo S6 Z HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 247 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  ihave #Ht := (cCtx_rt.trans rtCtx_text) $$ HC
  ihave #HRo := (cCtx_rt.trans rtCtx_rt) $$ HC
  ihave %hpm := (cCtx_rt.trans rtCtx_pm) $$ HC
  generalize hG0 : f .GPR = Gr at *
  -- `memset(&fs, 0, 0x6088)`, the global's index into RBP
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : (f .GPR)[0]! = Gr[0]! := by xfdreg
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact h4
  have m3 : (f .GPR)[3]! = G0[7]! := by xfdreg; exact h3
  have m12 : (f .GPR)[12]! = nm := by xfdreg; exact h12
  have m13 : (f .GPR)[13]! = xfdS G0 := by xfdreg; exact h13
  have m14 : (f .GPR)[14]! = G0[14]! := by xfdreg; exact h14
  have m15 : (f .GPR)[15]! = G0[15]! := by xfdreg; exact h15
  have m7 : (f .GPR)[7]! = xfdS G0 := by xfdreg; exact h13
  have m6 : (f .GPR)[6]! = 0 := by xfdreg; rfl
  have m2 : ((f .GPR)[2]!).toNat = 24712 := by xfdreg; rfl
  have m5 : (f .GPR)[5]! = BitVec.ofNat 64 ig := by
    xfdreg
    simp only [gpr32, e0]
    rw [h0, show (BitVec.ofNat 64 ig).setWidth 32 = BitVec.ofNat 32 ig by
      apply BitVec.eq_of_toNat_eq; simp; try omega]
    exact ei_sx (by omega)
  clear hgpr h0 h3 h4 h12 h13 h14 h15
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Hb, Hz, S1⟩ := xfd_lo_open 0 (by omega) hsl
    (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * 0)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  have hs8 : G1[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [m4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403e62#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = xfdS G0 := by xfdreg; exact m7
  have c6 : (f .GPR)[6]! = 0 := by xfdreg; exact m6
  have c2 : ((f .GPR)[2]!).toNat = 24712 := by xfdreg; exact m2
  have c3 : (f .GPR)[3]! = G0[7]! := by xfdreg; exact m3
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 ig := by xfdreg; exact m5
  have c12 : (f .GPR)[12]! = nm := by xfdreg; exact m12
  have c13 : (f .GPR)[13]! = xfdS G0 := by xfdreg; exact m13
  have c14 : (f .GPR)[14]! = G0[14]! := by xfdreg; exact m14
  have c15 : (f .GPR)[15]! = G0[15]! := by xfdreg; exact m15
  ihave Z := slots_any 3089 _ $$ Z
  ihave ⟨%bz, %hbz, Z⟩ := anyBytes_open _ _ $$ Z
  have M := memset_spec (E := E) (Φ := Φ) (bs := bz) (ra := ra1) (dq' := .own 1)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip (by rw [c2, hbz]) ⟨rfl, rfl⟩ rfl
  rw [c7, c4] at M
  iapply M $$ Ht Z S0
  iintro %f2 %⟨hcfg2, hrip2, r1, r2, r7, r8, hg2⟩ Z H0
  rw [c6, hbz, show (0 : BitVec 64).extractLsb' 0 8 = 0 from rfl]
  try rw [c7]
  subst hra1
  clear M
  ihave S0 := xoe_slot $$ H0
  ihave Lo := xfd_lo_close 0 (by omega) hsl (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * 0)) rfl
    $$ Hb Hz S0
  have n4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; try rw [c4]
    bv_omega
  have n3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c3
  have n5 : (f2 .GPR)[5]! = BitVec.ofNat 64 ig := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c5
  have n12 : (f2 .GPR)[12]! = nm := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c12
  have n13 : (f2 .GPR)[13]! = xfdS G0 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c13
  have n14 : (f2 .GPR)[14]! = G0[14]! := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c14
  have n15 : (f2 .GPR)[15]! = G0[15]! := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c15
  clear hg2 hgpr c2 c3 c4 c5 c6 c7 c12 c13 c14 c15 m2 m3 m4 m5 m6 m7 m12 m13 m14 m15 hs8
    hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  -- `fs.enclosing = c->fs`
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [n3])
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  xstep Hc
  rw [show 8 * 3089 = 8 + 24704 from rfl]
  ihave ⟨HS0, Z⟩ := zcut (a := xfdS G0) (b := xfdS G0 + 8#64) 8 24704 (by bv_omega) $$ Z
  rw [ptsN_eq_bytes 8 (xfdS G0) 0]
  xstep Hc with HS0 writes (bytesOf 8 s)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [n4, show G0[4]! - (24808 : BitVec 64) + 48#64 = xfdS G0 by bv_omega])
  all_goals try mside
  ihave HS0 := ptsN_of_bytes $$ HS0
  have p4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact n4
  have p7 : (f2 .GPR)[7]! = 0x88#64 := by xfdreg; try rfl
  have p3 : (f2 .GPR)[3]! = G0[7]! := by xfdreg; exact n3
  have p5 : (f2 .GPR)[5]! = BitVec.ofNat 64 ig := by xfdreg; exact n5
  have p12 : (f2 .GPR)[12]! = nm := by xfdreg; exact n12
  have p13 : (f2 .GPR)[13]! = xfdS G0 := by xfdreg; exact n13
  have p14 : (f2 .GPR)[14]! = G0[14]! := by xfdreg; exact n14
  have p15 : (f2 .GPR)[15]! = G0[15]! := by xfdreg; exact n15
  clear hgpr n3 n4 n5 n12 n13 n14 n15
  generalize hG3 : f2 .GPR = G3 at *
  -- `fn = xmalloc(0x88)`
  ihave ⟨Hb, Hs16, S1⟩ := xfd_lo_open 16 (by omega) hsl (a := G0[4]! - 24816 - 128)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w1]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [p4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403e78#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have d4 : (f2 .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have d7 : (f2 .GPR)[7]! = 0x88#64 := by xfdreg; exact p7
  have dG : FdG G0 (f2 .GPR) ig nm := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xfdreg; exact p3
    · xfdreg; exact p5
    · xfdreg; exact p12
    · xfdreg; exact p13
    · xfdreg; exact p14
    · xfdreg; exact p15
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra2) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [d4, d7] at M
  iapply M $$ Ht HRo HΦ Hs16 Hos HSt Herr HA S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ S0
  subst hra2
  clear M
  have hG4 : FdG G0 (f3 .GPR) ig nm := dG.ret hk3
  have k4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by rw [h43]; bv_omega
  clear hk3 h43 hgpr d4 d7 dG p3 p4 p5 p7 p12 p13 p14 p15 hs8 hcfg hrip
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 16 (by omega) hsl (a := G0[4]! - 24816 - 128) (by bv_omega)
    $$ Hb Hs16 S0
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe
  rw [show xmSize 0x88#64 = 136 from rfl]
  obtain ⟨p, hp0⟩ : ∃ p, (f3 .GPR)[0]! = p := ⟨_, rfl⟩
  rw [hp0]
  unfold mblock
  icases Hm with ⟨%hmb, -, -, Hblk⟩
  iapply (xfd_init (p := p) (sn := sn) hpr' hal hsl hbs hsrc hI htb hn hig hnm
    ⟨hmb.1, hmb.2.1, hmb.2.2.1⟩ hcfg3 hrip3 k4 hG4 hp0) $$ Hc HS HC HΦ Hsrc Hnm HF Lo S6 HS0 Z
    Hblk HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX

end

end SafeJIT.X86.Sep
