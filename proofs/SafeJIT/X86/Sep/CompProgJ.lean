/-
`compile_program` (`0x404c90`): from `0x404d10`: clear the top-level `FnState` (`memset`) and
allocate its `Function` (`xmalloc`).
-/
import SafeJIT.X86.Sep.CompProgI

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
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404d10`: `memset(&fs, 0, sizeof fs)`, `fn = xmalloc(sizeof *fn)`. -/
theorem xcp_alloc (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404d10#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (h7 : (f .GPR)[7]! = xcpS G0)
    (h6 : (f .GPR)[6]! = 0) (h2 : ((f .GPR)[2]!).toNat = 24712)
    (h3 : (f .GPR)[3]! = xcpS G0) (h5 : (f .GPR)[5]! = 0) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpI E Φ ra dq' pm' fa src bs G0 -∗
      slots (xcpS G0) 3089 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc HI Z
  have hc : cpW = 2000000 := rfl
  ihave #Ht := (cCtx_rt.trans rtCtx_text) $$ HC
  ihave #HRo := (cCtx_rt.trans rtCtx_rt) $$ HC
  ihave %hpm := (cCtx_rt.trans rtCtx_pm) $$ HC
  icases HI with ⟨HB, Lo, H6, W28, W140, HX, HL, T1, T2, HN, Hcs, HW, HGl, HV⟩
  generalize hG0 : f .GPR = Gr at *
  -- `memset(&fs, 0, 0x6088)`
  ihave ⟨Hb, Hz, S1⟩ := xcp_lo_open 0 (by rw [hc]; omega) hsl
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * 0)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w0]
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 24944 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404d15#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 24944 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = xcpS G0 := by xfdreg; exact h7
  have c6 : (f .GPR)[6]! = 0 := by xfdreg; exact h6
  have c2 : ((f .GPR)[2]!).toNat = 24712 := by xfdreg; exact h2
  have c3 : (f .GPR)[3]! = xcpS G0 := by xfdreg; exact h3
  have c5 : (f .GPR)[5]! = 0 := by xfdreg; exact h5
  have cG : XcpG G0 (f .GPR) := by xcpg2 hG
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
  ihave Lo := xcp_lo_close 0 (by rw [hc]; omega) hsl
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * 0)) rfl $$ Hb Hz S0
  have n4 : (f2 .GPR)[4]! = G0[4]! - 24936 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; try rw [c4]
    bv_omega
  have n3 : (f2 .GPR)[3]! = xcpS G0 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c3
  have n5 : (f2 .GPR)[5]! = 0 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c5
  have nG : XcpG G0 (f2 .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hg2] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
    · exact cG.1
    · exact cG.2.1
    · exact cG.2.2.1
    · exact cG.2.2.2
  clear hg2 hgpr c2 c3 c4 c5 c6 c7 cG hs8 hcfg hrip h2 h3 h4 h5 h6 h7 hG
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have p4 : (f2 .GPR)[4]! = G0[4]! - 24936 := by xfdreg; exact n4
  have p7 : (f2 .GPR)[7]! = 0x88#64 := by xfdreg; try rfl
  have p3 : (f2 .GPR)[3]! = xcpS G0 := by xfdreg; exact n3
  have p5 : (f2 .GPR)[5]! = 0 := by xfdreg; exact n5
  have pG : XcpG G0 (f2 .GPR) := by xcpg2 nG
  clear hgpr n3 n4 n5 nG
  generalize hG3 : f2 .GPR = G3 at *
  -- `fn = xmalloc(0x88)`
  ihave ⟨Hb, Hs16, S1⟩ := xcp_lo_open 16 (by rw [hc]; omega) hsl (a := G0[4]! - 24944 - 128)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w1]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 24944 := by rw [p4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x404d1f#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have d4 : (f2 .GPR)[4]! = G0[4]! - 24944 := by xfdreg; exact hs8
  have d7 : (f2 .GPR)[7]! = 0x88#64 := by xfdreg; exact p7
  have d3 : (f2 .GPR)[3]! = xcpS G0 := by xfdreg; exact p3
  have d5 : (f2 .GPR)[5]! = 0 := by xfdreg; exact p5
  have dG : XcpG G0 (f2 .GPR) := by xcpg2 pG
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra2) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [d4, d7] at M
  iapply M $$ Ht HRo HΦ Hs16 Hos HSt Herr HA S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ S0
  subst hra2
  clear M
  have hG4 : XcpG G0 (f3 .GPR) := dG.ret hk3
  have k4 : (f3 .GPR)[4]! = G0[4]! - 24936 := by rw [h43]; bv_omega
  have k3 : (f3 .GPR)[3]! = xcpS G0 := by rw [hk3 3 (by decide)]; exact d3
  have k5 : (f3 .GPR)[5]! = 0 := by rw [hk3 5 (by decide)]; exact d5
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xcp_lo_close 16 (by rw [hc]; omega) hsl (a := G0[4]! - 24944 - 128) (by bv_omega)
    $$ Hb Hs16 S0
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe
  rw [show xmSize 0x88#64 = 136 from rfl]
  obtain ⟨p, hp0⟩ : ∃ p, (f3 .GPR)[0]! = p := ⟨_, rfl⟩
  rw [hp0]
  unfold mblock
  icases Hm with ⟨%hmb, -, -, Hblk⟩
  rw [show 8 * 3089 = 8 + 24704 from rfl]
  ihave ⟨HS0, Z⟩ := zcut (a := xcpS G0) (b := xcpS G0 + 8#64) 8 24704 (by bv_omega) $$ Z
  iapply (xcp_pinit (p := p) hpr' hal hsl hbs hsrc ⟨hmb.1, hmb.2.1, hmb.2.2.1⟩ hcfg3 hrip3 k4
    hp0 k3 k5 hG4) $$ Hc HS HC HΦ Hsrc [HB Lo H6 W28 W140 HX HL T1 T2 HN Hcs HW HGl HV] HS0 Z Hblk
  unfold xcpI; iframe

end

end SafeJIT.X86.Sep
