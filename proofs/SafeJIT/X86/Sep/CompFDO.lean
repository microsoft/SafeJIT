/-
`function_declaration` (`0x403df0`): after the parameters (`0x403f16`): `expect(c, ")")`,
`expect(c, "{")`, a new scope, and the body.
-/
import SafeJIT.X86.Sep.CompFDL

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

/-- `scope_depth` can take any value. -/
theorem xfd_lc_sd {s : Addr} {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊢
    ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd ∗
      (∀ sd' : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd' -∗ lcAt s ls nl) := by
  iintro H
  unfold lcAt
  icases H with ⟨%h, A, B, C, D, ⟨%sd, Hd⟩, #F⟩
  iexists sd
  isplitl [Hd]
  · iexact Hd
  iintro %sd' Hd
  isplitr
  · ipureintro; exact h
  iframe A B C D
  isplitl [Hd]
  · iexists sd'; iexact Hd
  iexact F

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403f16`: `expect(c, ")")`, `expect(c, "{")`, `fs->scope_depth++`, and the body. -/
theorem xfd_open (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc}
    (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals)
    (hig : ig < 4096) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403f16#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm np -∗
      pStX G0[7]! src bs (xfdS G0) e' ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc ⟨HB, Lo, H6, Hp, Hfn, HTl', HLp', Hpad, HW, HGl, HV, HN, HX⟩ HP
  ihave #IH := xfd_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (s := s) (ls := ls) (p := p)
    (nm := nm) (np := np) hpr' hal hsl hbs hsrc hI htb hn hig $$ Hc HS HC HΦ Hsrc
  ihave %hpm := lx_pm' $$ HC
  ihave #Hrp := ol_lit xfd_rpar_ro (by decide) $$ HC
  ihave #Hlb := ol_lit xfd_lbr_ro (by decide) $$ HC
  have := stS_ge n tb
  have := stS_le n tb
  unfold pStX
  icases HP with ⟨HT, Hfs, HE', Hcs', Hlc'⟩
  generalize hG0 : f .GPR = Gr at *
  -- `expect(c, ")")`
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 246 (by omega) hsl (a := G0[4]! - 24816 - 1968)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403f23#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : FdG G0 (f .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG | refine FdG.set ?_ (by decide) _)
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hG.1
  have c6 : (f .GPR)[6]! = 0x418529#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    try rfl
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [41]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs (by rw [c6]; decide) (by decide) hsrc
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hrp Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra1
  clear M
  have hG2 : FdG G0 (f2 .GPR) ig nm := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c6 c7 hG1 hG hcfg hrip h4 s6
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 246 (by omega) hsl (a := G0[4]! - 24816 - 1968) (by bv_omega)
    $$ Hb Hsp S0
  -- `expect(c, "{")`
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 246 (by omega) hsl (a := G0[4]! - 24816 - 1968)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403f30#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [g4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG1 : FdG G0 (f2 .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG2 | refine FdG.set ?_ (by decide) _)
  have c4 : (f2 .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [g4]; bv_omega
  have c7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hG2.1
  have c6 : (f2 .GPR)[6]! = 0x41811b#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    try rfl
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [123]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs (by rw [c6]; decide) (by decide) hsrc
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hlb Hsp HW HV HT S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra2
  clear M
  have hG3 : FdG G0 (f3 .GPR) ig nm := hG1.ret hk3
  have g4' : (f3 .GPR)[4]! = G0[4]! - 24808 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c6 c7 hG1 hG2 hcfg hrip g4 s6
  generalize hG3' : f3 .GPR = G3 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 246 (by omega) hsl (a := G0[4]! - 24816 - 1968) (by bv_omega)
    $$ Hb Hsp S0
  -- `c->fs->scope_depth++`
  have hS : xfdS G0 = G0[4]! - 24760 := rfl
  ihave ⟨%sd, Hsd, Hlk⟩ := xfd_lc_sd $$ Hlc'
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) (xfdS G0)]
  xstep Hc with Hfs (v := xfdS G0)
  all_goals try (rw [hG3.1])
  all_goals try mside
  have d0 : (f3 .GPR)[0]! = xfdS G0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (xfdS G0 + 24664#64)]
  xstep Hc with Hsd writes (bytesOf 4 (sd + 1#32)) (v := sd)
  all_goals try (rw [d0])
  all_goals try pside4
  xstep Hc
  ihave Hsd := ptsN_of_bytes $$ Hsd
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hlc' := Hlk $$ %(sd + 1#32) Hsd
  iapply IH $$ %f3 %e' %ls' %⟨hcfg, hrip, ?_, ?_, hI', hnp⟩
    [HB Lo H6 Hp Hfn HTl' HLp' Hpad HW HGl HV HN HX] [HT Hfs HE' Hcs' Hlc']
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4'
  · rw [hgpr]; repeat (first | exact hG3 | refine FdG.set ?_ (by decide) _)
  · unfold xfdR; iframe
  · unfold pStX; iframe

end

end SafeJIT.X86.Sep
