/-
`var_declaration` (`0x4038d0`): no initializer, at top level (`0x403ad0`): a block-scoped
variable is a local; otherwise `global_index(name)`, and `undefined` is stored unless `is_var`.
-/
import SafeJIT.X86.Sep.CompVarDeclG
import SafeJIT.X86.Sep.Intf.Globals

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
  {opn : List (Nat × Nat)} {ls0 : List Loc} {n : Nat} {tb : BitVec 8} {G0 : Vector (BitVec 64) 16}
  {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]

theorem xvd_gname {p : Addr} {nm : List Byte} : cstrQ p .discard rwPerm nm ⊢ gName p := by
  iintro H
  unfold gName; iexists rwPerm, nm; isplitr
  · ipureintro; rfl
  iexact H

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403ad0` (RAX = `fs`): `fs->scope_depth` decides between a local and a global. -/
theorem xvd_glob (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {ls : List Loc}
    {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403ad0#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h5 : (f .GPR)[5]! = p)
    (h0 : (f .GPR)[0]! = s) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH #Hnm HF Lo HW HGl HV HP HN HTl
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG0 : f .GPR = Gr at *
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%sd, Hsd, Hlk⟩ := xvd_lc_sd $$ Hlc
  rw [ptsN_eq_bytes 4 (s + 24664#64)]
  xstep Hc with Hsd (v := sd)
  all_goals try rw [h0]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  rw [← ptsN_eq_bytes]
  ihave Hlc := Hlk $$ Hsd
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  xstep Hc
  have hG1 : VdG G0 (f .GPR) := by first | (rw [hgpr]; exact hG) | exact hG | xvdg
  have g4 : (f .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact h4) | exact h4 | (xvdreg; exact h4)
  have g5 : (f .GPR)[5]! = p := by
    first | (rw [hgpr]; exact h5) | exact h5 | (xvdreg; exact h5)
  split at hrip
  · iapply xvd_ec hpr' hal hsl hbs hnm hok hls hcfg hrip g4 hG1 g5
      $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl
  clear hgpr
  generalize hG1' : f .GPR = G1 at *
  ihave #HR := cCtx_rt $$ HC
  ihave #Hgn := xvd_gname $$ Hnm
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  have hs96 : G1[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403ae6#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG2 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = p := by xvdreg; exact g5
  have M := global_index_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7] at M
  iapply M $$ HR HΦ Hgn Hsp HGl HW S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%i, %⟨r0, hi⟩, Hsp, HGl, HW⟩ S0
  subst hra1
  clear M
  have hG3 : VdG G0 (f2 .GPR) := hG2.ret hk2
  have k4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG2 hcfg hrip hs96
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Hb Hsp S0
  xstep Hc
  have r5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [gpr32]; rw [r0]
    apply BitVec.eq_of_toNat_eq; simp
  have hG4 : VdG G0 (f2 .GPR) := by xvdg
  have k4' : (f2 .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact k4
  clear hgpr
  generalize hG3' : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have hG5 : VdG G0 (f2 .GPR) := by first | (rw [hgpr]; exact hG4) | exact hG4 | xvdg
  have k4'' : (f2 .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact k4') | exact k4' | (xvdreg; exact k4')
  have r5' : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    first | (rw [hgpr]; exact r5) | exact r5 | (xvdreg; exact r5)
  split at hrip
  · iapply xvd_more hpr' hal hsl hbs hok hls hcfg hrip k4'' hG5
      $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl
  · iapply xvd_gec hpr' hal hsl hbs hi hok hls hcfg hrip k4'' hG5 r5'
      $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
