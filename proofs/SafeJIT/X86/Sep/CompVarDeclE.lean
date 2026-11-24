/-
`var_declaration` (`0x4038d0`): a local (`0x403930`): `slot = declare_local(fs, name)`, then
`SET_LOCAL slot`.
-/
import SafeJIT.X86.Sep.CompVarDeclD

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

theorem xvd_lcAt_ok {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊢ ⌜LocOk ls nl⌝ ∗ lcAt s ls nl := by
  iintro H
  unfold lcAt
  icases H with ⟨%h, H⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · ipureintro; exact h
  iexact H

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403930`: `declare_local(fs, name)` (`fs` in RDI, the name in RBP), then `SET_LOCAL`. -/
theorem xvd_dl (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e e1 : Em} {ls : List Loc}
    {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hx : e.Ext e1) (hI : e1.Inv opn) (hsp : e1.sp = e.sp + 1)
    (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403930#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h7 : (f .GPR)[7]! = s)
    (h5 : (f .GPR)[5]! = p) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e1 ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH #Hnm HF Lo HW HGl HV HP HN HTl
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG0 : f .GPR = Gr at *
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%hlo, Hlc⟩ := xvd_lcAt_ok $$ Hlc
  have hnl : e1.nlocals < 65536 := by have := hlo.2.1; omega
  ihave ⟨Hb, Hsp, S1⟩ := xvd_lo_open 230 (by omega) hsl (a := G0[4]! - 96 - 1840) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403938#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by xvdreg; exact hs96
  have c7 : (f .GPR)[7]! = s := by xvdreg; exact h7
  have c6 : (f .GPR)[6]! = p := by xvdreg; exact h5
  have M := declare_local_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (ls := ls) (nl := e1.nlocals) (name := nm)
    hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hnm
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hnm HV Hsp HW Hlc S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%d, %r0, Hsp, HW, HV, Hlc⟩ S0
  subst hra1
  clear M
  have hG2 : VdG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 c6 hG1 hcfg hrip hs96
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xvd_lo_close 230 (by omega) hsl (a := G0[4]! - 96 - 1840) (by bv_omega) $$ Hb Hsp S0
  xstep Hc
  xstep Hc
  xstep Hc
  have r0' : (f2 .GPR)[0]! = BitVec.ofNat 64 e1.nlocals := by xvdreg; exact r0
  clear r0
  xstep Hc
  have hG3 : VdG G0 (f2 .GPR) := by xvdg
  have k4 : (f2 .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact g4
  have k6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 Op.SET_LOCAL := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have k2 : (f2 .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have k1 : (f2 .GPR)[1]!.setWidth 32 = 0#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have k5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 e1.nlocals := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hG2']
    rw [r0']
    apply BitVec.eq_of_toNat_eq; simp
  let e2 : Em := { e1 with nlocals := e1.nlocals + 1 }
  ihave HP : pStX G0[7]! src bs s e2 (ls ++ [⟨p, nm, e1.nlocals, d⟩]) $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX
    rw [show emAt s e2 = emAt s e1 from rfl, show lvCs s e2 = lvCs s e1 from rfl]; iframe
  iapply xvd_set (e1 := e2) (op := Op.SET_LOCAL) (i := e1.nlocals) hpr' hal hsl hbs hok
    (hx.trans (xvd_ext_nl (Nat.le_succ _))) (xvd_inv_nl hI (Nat.le_succ _)) hsp (Or.inl rfl)
    (fun _ => Nat.lt_succ_self _) (fun h => absurd h (by decide)) hnl
    (hls.trans (List.prefix_append _ _)) hcfg hrip k4 hG3 k6 k2 k1 k5
    $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
