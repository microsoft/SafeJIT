/-
`function_declaration` (`0x403df0`): from `0x403e38` (past the checks): `name = expect_ident(c)`,
`idx = global_index(name)`, and on to the new `FnState` and `Function`.
-/
import SafeJIT.X86.Sep.CompFDF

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

theorem xfd_gname {p : Addr} {nm : List Byte} : cstrQ p .discard rwPerm nm ⊢ gName p := by
  iintro H
  unfold gName; iexists rwPerm, nm; isplitr
  · ipureintro; rfl
  iexact H

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403e38`: `name = expect_ident(c)`, `idx = global_index(name)`. -/
theorem xfd_setup (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403e38#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (h7 : (f .GPR)[7]! = G0[7]!)
    (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗
      xfdF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xfdLo G0 n tb -∗
      slots (G0[4]! - 24808) 6 -∗ slots (xfdS G0) 3089 -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗
      nestAt G0[7]! n -∗ tlAt s tb -∗ lpAt s L -∗ cxX G0[7]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc HF Lo S6 Z HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 247 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  generalize hG0 : f .GPR = Gr at *
  -- `rbx = c`, `r13 = &fs`
  xstep Hc
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact h4
  have m3 : (f .GPR)[3]! = G0[7]! := by xfdreg; exact h7
  have m7 : (f .GPR)[7]! = G0[7]! := by xfdreg; exact h7
  have m13 : (f .GPR)[13]! = xfdS G0 := by xfdreg; rw [h4]; bv_omega
  have m14 : (f .GPR)[14]! = G0[14]! := by xfdreg; exact h14
  have m15 : (f .GPR)[15]! = G0[15]! := by xfdreg; exact h15
  clear hgpr h4 h7 h14 h15
  generalize hG1 : f .GPR = G1 at *
  -- `name = expect_ident(c)`
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 248 (by omega) hsl (a := G0[4]! - 24816 - 1984)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  have hs8 : G1[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [m4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403e45#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by xfdreg; exact m7
  have c3 : (f .GPR)[3]! = G0[7]! := by xfdreg; exact m3
  have c13 : (f .GPR)[13]! = xfdS G0 := by xfdreg; exact m13
  have c14 : (f .GPR)[14]! = G0[14]! := by xfdreg; exact m14
  have c15 : (f .GPR)[15]! = G0[15]! := by xfdreg; exact m15
  have M := expect_ident_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs hsrc
  rw [c4, c7] at M
  iapply M $$ HC HΦ Hsrc Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HQ S0
  subst hra1
  clear M
  have k4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  have k3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk2 3 (by decide)]; exact c3
  have k13 : (f2 .GPR)[13]! = xfdS G0 := by rw [hk2 13 (by decide)]; exact c13
  have k14 : (f2 .GPR)[14]! = G0[14]! := by rw [hk2 14 (by decide)]; exact c14
  have k15 : (f2 .GPR)[15]! = G0[15]! := by rw [hk2 15 (by decide)]; exact c15
  clear hk2 hgpr h42 c3 c4 c7 c13 c14 c15 m3 m4 m7 m13 m14 m15 hs8 hcfg hrip
  icases HQ with ⟨%sn, %⟨hsn, hq0⟩, #Hnm, Hsp, HW, HV, HT⟩
  obtain ⟨nm, hq⟩ : ∃ q, (f2 .GPR)[0]! = q := ⟨_, rfl⟩
  rw [hq] at hq0
  rw [hq]
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 248 (by omega) hsl (a := G0[4]! - 24816 - 1984) (by bv_omega)
    $$ Hb Hsp S0
  generalize hG2 : f2 .GPR = G2 at *
  -- `idx = global_index(name)`
  xstep Hc
  xstep Hc
  have e4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact k4
  have e7 : (f2 .GPR)[7]! = nm := by xfdreg; exact hq
  have e3 : (f2 .GPR)[3]! = G0[7]! := by xfdreg; exact k3
  have e12 : (f2 .GPR)[12]! = nm := by xfdreg; exact hq
  have e13 : (f2 .GPR)[13]! = xfdS G0 := by xfdreg; exact k13
  have e14 : (f2 .GPR)[14]! = G0[14]! := by xfdreg; exact k14
  have e15 : (f2 .GPR)[15]! = G0[15]! := by xfdreg; exact k15
  clear hgpr k3 k4 k13 k14 k15 hq
  generalize hG3 : f2 .GPR = G3 at *
  ihave #HR := cCtx_rt $$ HC
  ihave #Hgn := xfd_gname $$ Hnm
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 202 (by omega) hsl (a := G0[4]! - 24816 - 1616)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w1]
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [e4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403e50#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have d4 : (f2 .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have d7 : (f2 .GPR)[7]! = nm := by xfdreg; exact e7
  have d3 : (f2 .GPR)[3]! = G0[7]! := by xfdreg; exact e3
  have d12 : (f2 .GPR)[12]! = nm := by xfdreg; exact e12
  have d13 : (f2 .GPR)[13]! = xfdS G0 := by xfdreg; exact e13
  have d14 : (f2 .GPR)[14]! = G0[14]! := by xfdreg; exact e14
  have d15 : (f2 .GPR)[15]! = G0[15]! := by xfdreg; exact e15
  have M := global_index_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg hrip rfl (by rw [d4]; bv_omega) (by rw [d4]; bv_omega)
  rw [d4, d7] at M
  iapply M $$ HR HΦ Hgn Hsp HGl HW S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%i, %⟨r0, hi⟩, Hsp, HGl, HW⟩ S0
  subst hra2
  clear M
  have g4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by rw [h43]; bv_omega
  have g3 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide)]; exact d3
  have g12 : (f3 .GPR)[12]! = nm := by rw [hk3 12 (by decide)]; exact d12
  have g13 : (f3 .GPR)[13]! = xfdS G0 := by rw [hk3 13 (by decide)]; exact d13
  have g14 : (f3 .GPR)[14]! = G0[14]! := by rw [hk3 14 (by decide)]; exact d14
  have g15 : (f3 .GPR)[15]! = G0[15]! := by rw [hk3 15 (by decide)]; exact d15
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 202 (by omega) hsl (a := G0[4]! - 24816 - 1616) (by bv_omega)
    $$ Hb Hsp S0
  iapply (xfd_alloc (nm := nm) (sn := sn) hpr' hal hsl hbs hsrc hI htb hn hi ⟨hq0, hsn⟩
    hcfg3 hrip3 g4 r0 g3 g12 g13 g14 g15) $$ Hc HS HC HΦ Hsrc Hnm HF Lo S6 Z HW HGl HV HT Hfs
    HE Hcs Hlc HN HTl HLp HX

end

end SafeJIT.X86.Sep
