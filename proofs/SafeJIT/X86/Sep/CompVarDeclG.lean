/-
`var_declaration` (`0x4038d0`): storing into a global (`0x403a4d`), and a global without
initializer (`0x403af1`: `emit_const(c, undefined)` first).
-/
import SafeJIT.X86.Sep.CompVarDeclF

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403a4d`: `SET_GLOBAL` with the index in EBP. -/
theorem xvd_gset (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e e1 : Em} {ls : List Loc}
    {i : Nat} (hok : StOk e0 e opn) (hx : e.Ext e1) (hI : e1.Inv opn) (hsp : e1.sp = e.sp + 1)
    (hi : i < 4096) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403a4d#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR))
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e1 ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH HF Lo HW HGl HV HP HN HTl
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hG3 : VdG G0 (f .GPR) := by xvdg
  have k4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact h4
  have k6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Op.SET_GLOBAL := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have k2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have k1 : (f .GPR)[1]!.setWidth 32 = 0#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have k5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by xvdreg; exact h5
  iapply xvd_set (op := Op.SET_GLOBAL) hpr' hal hsl hbs hok hx hI hsp (Or.inr rfl)
    (fun h => absurd h (by decide)) (fun _ => hi) (by omega) hls hcfg hrip k4 hG3 k6 k2 k1 k5
    $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403af1`: a global without initializer: `emit_const(c, undefined)`, then `SET_GLOBAL`. -/
theorem xvd_gec (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {ls : List Loc}
    {i : Nat} (hi : i < 4096)
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403af1#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR))
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH HF Lo HW HGl HV HP HN HTl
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403b03#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! := by xvdreg; exact hG.1
  have c6 : (f .GPR)[6]! = 0xfffa000000000003#64 := by xvdreg
  have c5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by xvdreg; exact h5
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
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by rw [hk2 5 (by decide), c5]
  clear hk2 hgpr h42 c4 c7 c6 c5 hG1 hcfg hrip hs96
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
  generalize hG2' : f2 .GPR = G2 at *
  xstep Hc
  have hG3 : VdG G0 (f2 .GPR) := by xvdg
  have k4 : (f2 .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact g4) | exact g4 | (xvdreg; exact g4)
  have k5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    first | (rw [hgpr]; exact g5) | exact g5 | (xvdreg; exact g5)
  ihave HP : pStX G0[7]! src bs s e1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX lvCs
    rw [ok1.2.2.2.1, ← hni]
    iframe
    ipureintro; exact hnc
  iapply xvd_gset hpr' hal hsl hbs hok ok1.1 ok1.2.1 ok1.2.2.1 hi hls hcfg hrip k4 hG3 k5
    $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
