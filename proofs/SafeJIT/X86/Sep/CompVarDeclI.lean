/-
`var_declaration` (`0x4038d0`): after the initializer (`0x403a1a`): `nesting--`, then the value is
stored into a local (in a function or a block) or a global.
-/
import SafeJIT.X86.Sep.CompVarDeclH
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403a1a`: back from `parse_prec_inner`: `nesting--`, then a local or a global. -/
theorem xvd_after (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hn : n ≤ 1000)
    {e e1 : Em} {ls : List Loc} {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hx : e.Ext e1) (hI : e1.Inv opn) (hsp : e1.sp = e.sp + 1)
    (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403a1a#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h5 : (f .GPR)[5]! = p) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e1 ls -∗ nestAt G0[7]! (n + 1) -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH #Hnm HF Lo HW HGl HV HP HN HTl
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h3])
  all_goals try mside
  have c7 : (f .GPR)[7]! = s := by xvdreg
  have c3 : (f .GPR)[3]! = G0[7]! := by xvdreg; exact h3
  unfold nestAt
  ihave HN := ppr_bytes $$ HN
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
  all_goals try (rw [h3])
  all_goals try (rw [c3])
  all_goals try pside4
  all_goals try (rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
      apply BitVec.eq_of_toNat_eq; simp; omega]; pside4)
  ihave HN := ptsN_of_bytes $$ HN
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have g4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact h4
  have g5 : (f .GPR)[5]! = p := by xvdreg; exact h5
  have g7 : (f .GPR)[7]! = s := by xvdreg; try exact c7
  clear hgpr c7 c3
  generalize hG1' : f .GPR = G1 at *
  unfold tlAt
  rw [ptsN_eq_bytes 1 (s + 24668#64)]
  xstep Hc with HTl (v := tb)
  all_goals try rw [g7]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa [bytesOf] using (hdat.load1 (i := 0) (by simp [bytesOf])))
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes]
  xstep Hc
  have hG2 : VdG G0 (f .GPR) := by first | (rw [hgpr]; exact hG1) | exact hG1 | xvdg
  have k4 : (f .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact g4) | exact g4 | (xvdreg; exact g4)
  have k5 : (f .GPR)[5]! = p := by
    first | (rw [hgpr]; exact g5) | exact g5 | (xvdreg; exact g5)
  have k7 : (f .GPR)[7]! = s := by
    first | (rw [hgpr]; exact g7) | exact g7 | (xvdreg; exact g7)
  rw [← ptsN_eq_bytes]
  ihave HP : pStX G0[7]! src bs s e1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  split at hrip
  · iapply xvd_dl hpr' hal hsl hbs hnm hok hx hI hsp hls hcfg hrip k4 hG2 k7 k5
      $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl
  clear hgpr
  generalize hG2' : f .GPR = G2 at *
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%sd, Hsd, Hlk⟩ := xvd_lc_sd $$ Hlc
  rw [ptsN_eq_bytes 4 (s + 24664#64)]
  xstep Hc with Hsd (v := sd)
  all_goals try rw [k7]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  rw [← ptsN_eq_bytes]
  ihave Hlc := Hlk $$ Hsd
  ihave HP : pStX G0[7]! src bs s e1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have hG3 : VdG G0 (f .GPR) := by xvdg
  have m4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact k4
  have m5 : (f .GPR)[5]! = p := by xvdreg; exact k5
  have m7 : (f .GPR)[7]! = s := by xvdreg; exact k7
  clear hgpr
  generalize hG3' : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  have hG4 : VdG G0 (f .GPR) := by first | (rw [hgpr]; exact hG3) | exact hG3 | xvdg
  have n4 : (f .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact m4) | exact m4 | (xvdreg; exact m4)
  have n5 : (f .GPR)[5]! = p := by
    first | (rw [hgpr]; exact m5) | exact m5 | (xvdreg; exact m5)
  have n7 : (f .GPR)[7]! = s := by
    first | (rw [hgpr]; exact m7) | exact m7 | (xvdreg; exact m7)
  split at hrip
  · iapply xvd_dl hpr' hal hsl hbs hnm hok hx hI hsp hls hcfg hrip n4 hG4 n7 n5
      $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl
  clear hgpr
  generalize hG4' : f .GPR = G4 at *
  ihave #HR := cCtx_rt $$ HC
  ihave #Hgn := xvd_gname $$ Hnm
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  have hs96 : G4[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [n4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403a4b#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG5 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = p := by xvdreg; exact n5
  have M := global_index_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7] at M
  iapply M $$ HR HΦ Hgn Hsp HGl HW S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%i, %⟨r0, hi⟩, Hsp, HGl, HW⟩ S0
  subst hra1
  clear M
  have hG6 : VdG G0 (f2 .GPR) := hG5.ret hk2
  have q4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG5 hcfg hrip hs96
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Hb Hsp S0
  xstep Hc
  have r5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [gpr32]; rw [r0]
    apply BitVec.eq_of_toNat_eq; simp
  have hG7 : VdG G0 (f2 .GPR) := by xvdg
  have q4' : (f2 .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact q4
  iapply xvd_gset hpr' hal hsl hbs hok hx hI hsp hi hls hcfg hrip q4' hG7 r5
    $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
