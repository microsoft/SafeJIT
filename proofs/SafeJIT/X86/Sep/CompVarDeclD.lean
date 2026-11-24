/-
`var_declaration` (`0x4038d0`): the store into the variable (`0x403946`):
`emit_op_effect(c, op, 1, 0)` and the 16-bit slot, then the `,` check.
-/
import SafeJIT.X86.Sep.CompVarDeclC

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403946`: `SET_LOCAL`/`SET_GLOBAL` with the slot in EBP, then the `,` check. -/
theorem xvd_set (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e e1 : Em} {ls : List Loc}
    {op i : Nat} (hok : StOk e0 e opn) (hx : e.Ext e1) (hI : e1.Inv opn) (hsp : e1.sp = e.sp + 1)
    (hop : op = Op.SET_LOCAL ∨ op = Op.SET_GLOBAL)
    (hl : op = Op.SET_LOCAL → i < e1.nlocals) (hg : op = Op.SET_GLOBAL → i < 4096) (hi : i < 65536)
    (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403946#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = 1#32)
    (h1 : (f .GPR)[1]!.setWidth 32 = 0#32) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e1 ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH HF Lo HW HGl HV HP HN HTl
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  have hop8 : op < 256 := by rcases hop with rfl | rfl <;> decide
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `emit_op_effect(c, op, 1, 0)`
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 232 (by omega) hsl (a := G0[4]! - 96 - 1856) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40394e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! := by xvdreg; exact h3
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by xvdreg; exact h6
  have c2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by xvdreg; exact h2
  have c1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by xvdreg; exact h1
  have c5 : (f .GPR)[5]! = Gr[5]! := by xvdreg
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e1) (op := op) (pops := 1) (pushes := 0)
    hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 c2 c1 hop8 (by omega) (by omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hsp, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG2 : VdG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = Gr[5]! := by rw [hk2 5 (by decide), c5]
  clear hk2 hgpr h42 c4 c7 c6 c2 c1 c5 hG1 hcfg hrip hs96
  generalize hG2' : f2 .GPR = G2 at *
  have g3 : G2[3]! = G0[7]! := hG2.1
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 232 (by omega) hsl (a := G0[4]! - 96 - 1856) (by bv_omega) $$ Hb Hsp S0
  -- `emit_byte(fs, slot)`
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 228 (by omega) hsl (a := G0[4]! - 96 - 1824) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0, ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g3])
  all_goals try mside
  xstep Hc
  have hs96 : G2[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40395e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f2 .GPR) := by xvdg
  have c4 : (f2 .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f2 .GPR)[7]! = s := by xvdreg
  have c6 : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g5]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  have c5 : (f2 .GPR)[5]! = Gr[5]! := by xvdreg; exact g5
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e1.emitOpEffect op 1 0) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ HV Hsp HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hsp, HW, HV, HE⟩ S0
  subst hra1
  clear M
  have hG3 : VdG G0 (f3 .GPR) := hG1.ret hk3
  have g4' : (f3 .GPR)[4]! = G0[4]! - 88 := by rw [h43]; bv_omega
  have g5' : (f3 .GPR)[5]! = Gr[5]! := by rw [hk3 5 (by decide), c5]
  clear hk3 hgpr h43 c4 c7 c6 c5 hG1 hcfg2 hrip2 hs96 hG2 g4 g5
  generalize hG3' : f3 .GPR = G3 at *
  have g3' : G3[3]! = G0[7]! := hG3.1
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 228 (by omega) hsl (a := G0[4]! - 96 - 1824) (by bv_omega) $$ Hb Hsp S0
  -- `emit_byte(fs, slot >> 8)`
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 228 (by omega) hsl (a := G0[4]! - 96 - 1824) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g3'])
  all_goals try mside
  xstep Hc
  have hs96 : G3[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40396f#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f3 .GPR) := by xvdg
  have c4 : (f3 .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f3 .GPR)[7]! = s := by xvdreg
  have c6 : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (i / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hG3', g5']
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := (e1.emitOpEffect op 1 0).emitByte (BitVec.ofNat 8 i)) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ HV Hsp HW HE S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hsp, HW, HV, HE⟩ S0
  subst hra1
  clear M
  have hG4 : VdG G0 (f4 .GPR) := hG1.ret hk4
  have k4 : (f4 .GPR)[4]! = G0[4]! - 88 := by rw [h44]; bv_omega
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 228 (by omega) hsl (a := G0[4]! - 96 - 1824) (by bv_omega) $$ Hb Hsp S0
  rw [show ((e1.emitOpEffect op 1 0).emitByte (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) =
    e1.emitIns op 1 0 (Em.u16b i) from rfl]
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := xvd_set_ok hx hI hsp hop hl hg hi hbd.2 hbd.1
  rw [← ptsN_eq_bytes]
  ihave Hcs := lvCs_mono (e' := e1.emitIns op 1 0 (Em.u16b i)) (emitIns_nc _ _ _ _ _)
    (emitIns_ni _ _ _ _ _) $$ Hcs
  rw [← emitIns_nl e1 op 1 0 (Em.u16b i)] at *
  ihave HP : pStX G0[7]! src bs s (e1.emitIns op 1 0 (Em.u16b i)) ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  iapply xvd_more hpr' hal hsl hbs (xvd_st_trans hok ok) hls hcfg4 hrip4 k4 hG4 $$ Hc HC HΦ Hsrc IH
    HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
