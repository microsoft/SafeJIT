/-
`var_declaration` (`0x4038d0`): a local without initializer (`0x40391e`):
`emit_const(c, undefined)`, then `declare_local`.
-/
import SafeJIT.X86.Sep.CompVarDeclE
import SafeJIT.X86.Sep.CompFinLemmas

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40391e`: `emit_const(c, undefined)`, then `declare_local(fs, name)` (the name in RBP). -/
theorem xvd_ec (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {ls : List Loc}
    {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40391e#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h5 : (f .GPR)[5]! = p) :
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
  unfold pStX lvCs
  icases HP with ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 238 (by omega) hsl (a := G0[4]! - 96 - 1904) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403929#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! := by xvdreg; exact hG.1
  have c6 : (f .GPR)[6]! = 0xfffa000000000003#64 := by xvdreg; exact hG.2.2.1
  have c5 : (f .GPR)[5]! = p := by xvdreg; exact h5
  ihave #Hu : valOk (f .GPR)[6]! $$ []
  · rw [c6]; unfold valOk; iright; ileft; ipureintro; exact xff_undef
  have M := emit_const_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (cs := cs) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ Hu Hcs HV Hsp HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hsp1, Hsp, HW, HV, Hfs, Hcs, HE⟩ S0
  rw [c6]
  subst hra1
  clear M
  have hG2 : VdG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = p := by rw [hk2 5 (by decide), c5]
  clear hk2 hgpr h42 c4 c7 c6 c5 hG1 hcfg hrip hs96
  generalize hG2' : f2 .GPR = G2 at *
  have g3 : G2[3]! = G0[7]! := hG2.1
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 238 (by omega) hsl (a := G0[4]! - 96 - 1904) (by bv_omega) $$ Hb Hsp S0
  obtain ⟨e1, he1⟩ : ∃ e1 : Em, e1 = ({ e with nconsts := (addC cs 0xfffa000000000003#64).length } : Em).emitIns
      Op.CONST 0 1 (Em.u16b (cs.idxOf 0xfffa000000000003#64)) := ⟨_, rfl⟩
  rw [← he1]
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := xff_const_ok (e0 := e) (e := e) (val := 0xfffa000000000003#64)
    ⟨Em.Ext.refl _, hok.2.1, by simp, rfl, Em.PS.refl _⟩ hcs hcl (he1 ▸ hb1.2) (he1 ▸ hb1.1)
  rw [← he1] at ok1
  have hnc : e1.nconsts = (addC cs 0xfffa000000000003#64).length := by rw [he1, emitIns_nc]
  have hni : e1.nics = e.nics := by rw [he1, emitIns_ni]
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g3])
  all_goals try mside
  have hG3 : VdG G0 (f2 .GPR) := by xvdg
  have k4 : (f2 .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact g4
  have k7 : (f2 .GPR)[7]! = s := by xvdreg
  have k5 : (f2 .GPR)[5]! = p := by xvdreg; exact g5
  rw [← ptsN_eq_bytes]
  ihave HP : pStX G0[7]! src bs s e1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX lvCs
    rw [ok1.2.2.2.1, ← hni]
    iframe
    ipureintro; exact hnc
  iapply xvd_dl hpr' hal hsl hbs hnm hok ok1.1 ok1.2.1 ok1.2.2.1 hls hcfg hrip k4 hG3 k7 k5
    $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
