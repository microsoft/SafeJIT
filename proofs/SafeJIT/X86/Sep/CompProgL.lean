/-
`compile_program` (`0x404c90`): the main loop (`0x404e18`): `nesting++`, `statement_inner(c)`,
`nesting--`, until the end of the input.
-/
import SafeJIT.X86.Sep.CompProgT
import SafeJIT.X86.Sep.CompVarDeclC
import SafeJIT.X86.Sep.CompPPrec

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
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The main loop's head `0x404e18` (the Löb hypothesis). -/
abbrev xcpH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (G0 : Vector (BitVec 64) 16) (p : Addr) : IP :=
  iprop(∀ (f : Regs) (e' : Em) (ls' : List Loc), ⌜Cfg f ∧ f .RIP = 0x404e18#64 ∧
      (f .GPR)[4]! = G0[4]! - 24936 ∧ (f .GPR)[0]! = 0 ∧ XcpG G0 (f .GPR) ∧ e'.Inv []⌝ -∗
    xcpR E Φ ra dq' pm' fa G0 p -∗ pStX (xcpC G0) src bs (xcpS G0) e' ls' -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404e18`: the main loop. -/
theorem xcp_loop (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {p : Addr} :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpH E Φ ra dq' pm' fa src bs G0 p := by
  iintro #Hc #HS #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e' %ls' %⟨hcfg, hrip, h4, h0, hG, hI'⟩ HR HP
  unfold STIX STAt
  iunfold xcpR at HR
  icases HR with ⟨HB, Lo, H6, W28, W140, Hs0, Hp, Hfn, HTl, HLp, Hpad, HW, HGl, HV, HN, HX⟩
  have hc : cpW = 2000000 := rfl
  generalize hG0 : f .GPR = Gr at *
  unfold nestAt
  rw [ptsN_eq_bytes 4 (xcpC G0 + 136#64)]
  xstep Hc
  have s2 := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 1))
  all_goals try (rw [show Gr[4]! + 184#64 = xcpC G0 + 136#64 by rw [h4]; bv_omega])
  all_goals try pside4
  · have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (0 : BitVec 64) + 1#32))
      = BitVec.ofNat 32 1 := by decide
    simp (disch := decide) only [gpr32, s2, vector_set!_getElem!_self, hG0, h0]
    try simp only [e]
    pside4
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have k4 : (f .GPR)[4]! = G0[4]! - 24936 := by
    simp (disch := decide) only [hgpr, s5, s2, vector_set!_getElem!_ne]; exact h4
  have hG1 : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG | refine XcpG.set ?_ (by decide) _)
  clear s5
  split at hrip
  · -- "nesting too deep" (unreachable: the nesting is `1`)
    ihave HN := ptsN_of_bytes $$ HN
    iapply xcp_err hal hsl hcfg hrip k4 $$ Hc HC HΦ HV Lo HW
  have hst : stS 1 1#8 + 1 ≤ cpW - 3117 := by
    rw [hc]; unfold stS ppS; simp
  ihave ⟨Hb, Hsp, S1⟩ := xcp_lo_open (stS 1 1#8) hst hsl
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * stS 1 1#8)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w0]
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404e33#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [k4])
  all_goals try (rw [h4])
  all_goals try (rw [show G0[4]! - (24936 : BitVec 64) - (8 : Addr) = G0[4]! - (24944 : Addr) by
    bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG3 : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG1 | exact hG | refine XcpG.set ?_ (by decide) _)
  have c4 : (f .GPR)[4]! = G0[4]! - 24944 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    first | rw [k4] | rw [h4]
    bv_omega
  have c7 : (f .GPR)[7]! = xcpC G0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    first | rw [k4] | rw [h4]
    bv_omega
  ihave HN := ptsN_of_bytes $$ HN
  have hstv : stS 1 1#8 ≤ 200000 := by unfold stS ppS; simp
  have hI2 : e'.Inv ([] ++ chOpn [] e'.sp) := by simpa [chOpn] using hI'
  rw [hc] at hsl
  iapply HS $$ %E %Φ %ra1 %(DFrac.own 1) %rwPerm %f %pm %fa %fn %src %bs %(xcpS G0) %e'
    %([] : List (Nat × Nat)) %([] : List Lp) %ls' %1 %(1#8 : BitVec 8)
    %⟨hrip, rfl, hcfg, by rw [c4]; bv_omega, by rw [c4]; have := hstv; bv_omega,
      by decide, hI2, (fun _ h => nomatch h), hbs, hsrc.1, hsrc.2⟩ [HW HGl HV HP HN HTl HLp HX]
      [Hsp] [S0]
  · rw [c7]
    unfold stPre
    iframe
    isplitl []; · iexact HC
    isplitl []; · iexact HΦ
    iexact Hsrc
  · rw [c4]; iexact Hsp
  · rw [c4]; iexact S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HQ⟩ S0
  subst hra1
  rw [c4, c7]
  unfold stPost
  icases HQ with ⟨%e2, %ls2, %L2, %hok2, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  have hL2 : L2 = [] := List.map_eq_nil_iff.1 hok2.2.2.2
  subst hL2
  have hI3 : e2.Inv [] := by simpa [chOpn] using hok2.2.2.1
  have hG4 : XcpG G0 (f2 .GPR) := hG3.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24936 := by rw [h42, c4]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG3 hG1 s6 k4
  generalize hG5 : f2 .GPR = G5 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xcp_lo_close (stS 1 1#8) hst (by rw [hc]; omega)
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * stS 1 1#8)) rfl $$ Hb Hsp S0
  -- `nesting--`, and the next token
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb, K1, X1, N1, T1⟩ := xvd_tk $$ T1
  unfold nestAt
  rw [ptsN_eq_bytes 4 (xcpC G0 + 136#64), ptsN_eq_bytes 4 (xcpC G0 + 32#64)]
  xstep Hc with HN (v := BitVec.ofNat 32 1)
  all_goals try (rw [show G5[4]! + 184#64 = xcpC G0 + 136#64 by rw [g4]; bv_omega])
  all_goals try pside4
  have t2' := hgpr
  xstep Hc with K1 (v := t1.kind)
  all_goals try (rw [show G5[4]! + 80#64 = xcpC G0 + 32#64 by rw [g4]; bv_omega])
  all_goals try pside4
  have t3' := hgpr
  xstep Hc
  have t4' := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 0))
  all_goals try (rw [show G5[4]! + 184#64 = xcpC G0 + 136#64 by rw [g4]; bv_omega])
  all_goals try pside4
  · have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (1#64) - 1#32))
      = BitVec.ofNat 32 0 := by decide
    simp (disch := decide) only [gpr32, t4', t3', t2', vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    try simp only [e]
    pside4
  ihave HN := ptsN_of_bytes $$ HN
  ihave T1 := T1 $$ K1 X1 N1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HP : pStX (xcpC G0) src bs (xcpS G0) e2 ls2 $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave HR : xcpR E Φ ra dq' pm' fa G0 p $$ [HB Lo H6 W28 W140 Hs0 Hp Hfn HTl HLp Hpad HW HGl HV
    HN HX]
  · unfold xcpR nestAt; iframe
  xstep Hc
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 24936 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  have mG : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG4 | refine XcpG.set ?_ (by decide) _)
  have m0 : (f .GPR)[0]! = 0 := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, t4']
    unfold gpr32
    simp (disch := decide) only [t3', t2', vector_set!_getElem!_ne, vector_set!_getElem!_self]
    decide
  split at hrip
  · iapply IH $$ %f %e2 %ls2 %⟨hcfg, hrip, m4, m0, mG, hI3⟩ HR HP
  · iapply xcp_tail hpr' hal (by rw [hc]; omega) hI3 hcfg hrip m4 mG $$ Hc HC HΦ HR HP

end

end SafeJIT.X86.Sep
