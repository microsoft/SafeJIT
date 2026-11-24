/-
`function_declaration` (`0x403df0`): a parameter (`0x403ee7`): `expect_ident`, `declare_local`,
and `fn->nparams++`.
-/
import SafeJIT.X86.Sep.CompFDN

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403ee7`: a parameter: `name = expect_ident(c)`, `declare_local(c->fs, name)`,
`fn->nparams++`. -/
theorem xfd_param (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {ig k : Nat} {ls' : List Loc}
    (hig : ig < 4096) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403ee7#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ xfdPH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm ig -∗
      xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm k -∗
      pStX G0[7]! src bs (xfdS G0) (e0 k) ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc #IH ⟨HB, Lo, H6, Hp, Hfn, HTl', HLp', Hpad, HW, HGl, HV, HN, HX⟩ HP
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 247 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `name = expect_ident(c)`
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 248 (by omega) hsl (a := G0[4]! - 24816 - 1984)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403eef#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by xfdreg; exact h3
  have M := expect_ident_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs hsrc
  rw [c4, c7] at M
  iapply M $$ HC HΦ Hsrc Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HQ S0
  subst hra1
  clear M
  have hG2 : FdG G0 (f2 .GPR) ig nm := hG1.ret hk2
  have k4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG1 hs8 hcfg hrip h4 hG
  icases HQ with ⟨%name, %⟨hnm, -⟩, #Hnm, Hsp, HW, HV, HT⟩
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 248 (by omega) hsl (a := G0[4]! - 24816 - 1984) (by bv_omega)
    $$ Hb Hsp S0
  obtain ⟨q, hq⟩ : ∃ q, (f2 .GPR)[0]! = q := ⟨_, rfl⟩
  rw [hq]
  generalize hG2' : f2 .GPR = G2 at *
  -- `declare_local(c->fs, name)`
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) (xfdS G0)]
  xstep Hc with Hfs (v := xfdS G0)
  all_goals try (rw [hG2.1])
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  xstep Hc
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 230 (by omega) hsl (a := G0[4]! - 24816 - 1840)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  have s6 := hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403efe#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [k4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG3 : FdG G0 (f2 .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG2 | refine FdG.set ?_ (by decide) _)
  have c4 : (f2 .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [k4]; bv_omega
  have c7 : (f2 .GPR)[7]! = xfdS G0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have c6 : (f2 .GPR)[6]! = q := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hq
  have M := declare_local_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (ls := ls') (nl := (e0 k).nlocals) (name := name)
    hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by omega)
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hnm HV Hsp HW Hlc S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%d, %-, Hsp, HW, HV, Hlc⟩ S0
  subst hra2
  clear M
  have hG4 : FdG G0 (f3 .GPR) ig nm := hG3.ret hk3
  have g4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c7 c6 hG2 hG3 hcfg hrip s6 k4
  generalize hG3' : f3 .GPR = G3 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 230 (by omega) hsl (a := G0[4]! - 24816 - 1840) (by bv_omega)
    $$ Hb Hsp S0
  -- `fn->nparams++`
  have hS8 : G3[4]! + 56#64 = xfdS G0 + 8#64 := by rw [g4]; bv_omega
  rw [ptsN_eq_bytes 8 (xfdS G0 + 8#64) p]
  xstep Hc with Hp (v := p)
  all_goals try (rw [hS8])
  all_goals try mside
  have d0 : (f3 .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave ⟨%hpa, Hk, Hfw⟩ := xfd_fnFresh_np p nm k $$ Hfn
  rw [ptsN_eq_bytes 4 (p + 16#64)]
  xstep Hc with Hk writes (bytesOf 4 (BitVec.ofNat 32 k + 1#32)) (v := BitVec.ofNat 32 k)
  all_goals try (rw [d0])
  all_goals try pside4
  ihave Hk := ptsN_of_bytes $$ Hk
  rw [show BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) by
    apply BitVec.eq_of_toNat_eq; simp]
  ihave Hfn := Hfw $$ Hk
  ihave Hp := ptsN_of_bytes $$ Hp
  have hG5 : FdG G0 (f3 .GPR) ig nm := by xfdg
  have e4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact g4
  ihave HP : pStX G0[7]! src bs (xfdS G0) (e0 (k + 1)) (ls' ++ [⟨q, name, (e0 k).nlocals, d⟩])
    $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX
    rw [show emAt (xfdS G0) (e0 (k + 1)) = emAt (xfdS G0) (e0 k) from rfl,
      show lvCs (xfdS G0) (e0 (k + 1)) = lvCs (xfdS G0) (e0 k) from rfl,
      show (e0 (k + 1)).nlocals = (e0 k).nlocals + 1 from rfl]
    iframe
  iapply xfd_next hpr' hal hsl hbs hsrc hI htb hn hig hcfg hrip e4 hG5
    $$ Hc HS HC HΦ Hsrc IH [HB Lo H6 Hp Hfn HTl' HLp' Hpad HW HGl HV HN HX] HP
  unfold xfdR; iframe

end

end SafeJIT.X86.Sep
