/-
`statement_inner` (`0x404080`): `if (cond) then [else else']` (`0x4042ac`): the condition and
its `JMP_IF_FALSE`.
-/
import SafeJIT.X86.Sep.CompStiM
import SafeJIT.X86.Sep.CompEmitByte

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

omit G in
private theorem xst_jif_eq (e : Em) : ((e.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8 =
    e.emitIns 34 1 0 (u16b 65535) := rfl

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_byte(fs, b)` on the whole emitter state. -/
theorem xsc_ebe (hx : XsE pm' G0 src bs n tb) {f : Regs} {ra1 : Addr} (hcfg : Cfg f)
    (hrip : f .RIP = &emit_byte#64) (h4 : (f .GPR)[4]! = G0[4]! - 368) {e1 : Em}
    (h7 : (f .GPR)[7]! = s) {b : BitVec 8} (h6 : (f .GPR)[6]!.setWidth 8 = b) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ cpVarsF fa -∗ emAt s e1 -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(rtWorld ∗ cpVarsF fa ∗ emAt s (e1.emitByte b)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HV HE K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 228 (by omega) hsl (a := G0[4]! - 368 - 1824) (by bv_omega) $$ Lo
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (e := e1) hcfg hrip rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
  rw [h4, h7, h6] at M
  iapply M $$ HC HΦ HV Hsp HW HE S0
  iintro %f2 %hX ⟨Hsp, HW, HV, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 228 (by omega) hsl (a := G0[4]! - 368 - 1824) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HV HE]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4042ea`: after the condition: `expect(")")` and `JMP_IF_FALSE` with a placeholder. -/
theorem xst_if_cond (hx : XsE pm' G0 src bs n tb) {e1 : Em}
    (hok : ExprOk e e1 (B ++ chOpn L e.sp) 1) (hC : ChCt e L) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4042ea#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e1 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨X1, I1, hs1, -, -⟩ := hok
  iintro #HS #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `expect(c, ")")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4042f7#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f .GPR)[6]! = 0x418529#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip c4 c7 xfd_rpar_ro (by decide) c6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  clear hgpr s6 c4 c7 c6 r13
  -- `emit_op_effect(c, OP_JUMP_IF_FALSE, 1, 0)`
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40430b#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact g13
  have d6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 34 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have d2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have d1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have d13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact g13
  rw [bytesOf_qword ra1]
  iapply xsc_eoe hx hcfg hrip d4 d7 d6 d2 d1 (by decide) (by rw [hs1]; omega) (by decide)
    $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG4 := XsG.of_ret d13 hX3
  clear hgpr s6 d4 d7 d6 d2 d1 d13
  -- `emit_byte(c->fs, 0xff)` twice
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  have k4 := hG4.1
  have k13 := hG4.2
  generalize hG5 : f3 .GPR = G5 at *
  have hs8'' : G5[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [k4]; bv_omega
  ihave Hfs : bytesAt (G0[7]! + 128#64) rwPerm (bytesOf 8 s) $$ [Hfs]
  · rw [ptsN_eq_bytes]; iexact Hfs
  xstep Hc with Hfs (v := s)
  all_goals try (rw [k13]; first | pside | mside)
  have t1 := hgpr
  xstep Hc
  have t2 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40431c#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [t2]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [t1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8''])
  all_goals try (subst hra1; mside)
  ihave Hfs := ptsN_of_bytes $$ Hfs
  have e4 : (f3 .GPR)[4]! = G0[4]! - 368 := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    exact hs8''
  have e7 : (f3 .GPR)[7]! = s := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
  have e6 : (f3 .GPR)[6]!.setWidth 8 = 255#8 := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    rfl
  have e13 : (f3 .GPR)[13]! = G0[7]! := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_ne]; exact k13
  rw [bytesOf_qword ra1]
  iapply xsc_ebe hx hcfg hrip e4 e7 e6 $$ HC HΦ Lo S0 HW HV HE
  iintro %f4 %⟨hX4, -⟩ Lo H1 ⟨HW, HV, HE⟩
  subst hra1
  have hG6 := XsG.of_ret e13 hX4
  clear hgpr t1 t2 e4 e7 e6 e13
  ihave ⟨%w3, S0⟩ := xst_slot _ $$ H1
  have hcfg4 := hX4.1
  have hrip4 := hX4.2.1
  have m4 := hG6.1
  have m13 := hG6.2
  generalize hG7 : f4 .GPR = G7 at *
  have hs8''' : G7[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [m4]; bv_omega
  ihave Hfs : bytesAt (G0[7]! + 128#64) rwPerm (bytesOf 8 s) $$ [Hfs]
  · rw [ptsN_eq_bytes]; iexact Hfs
  xstep Hc with Hfs (v := s)
  all_goals try (rw [m13]; first | pside | mside)
  have t1 := hgpr
  xstep Hc
  have t2 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40432d#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [t2]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [t1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'''])
  all_goals try (subst hra1; mside)
  ihave Hfs := ptsN_of_bytes $$ Hfs
  have e4 : (f4 .GPR)[4]! = G0[4]! - 368 := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    exact hs8'''
  have e7 : (f4 .GPR)[7]! = s := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
  have e6 : (f4 .GPR)[6]!.setWidth 8 = 255#8 := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    rfl
  have e13 : (f4 .GPR)[13]! = G0[7]! := by
    simp (disch := decide) only [hgpr, t2, t1, vector_set!_getElem!_ne]; exact m13
  rw [bytesOf_qword ra1]
  iapply xsc_ebe hx hcfg hrip e4 e7 e6 $$ HC HΦ Lo S0 HW HV HE
  iintro %f5 %⟨hX5, -⟩ Lo H1 ⟨HW, HV, HE⟩
  subst hra1
  have hG8 := XsG.of_ret e13 hX5
  rw [xst_jif_eq]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e1.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I3, X3⟩ := e1.emitJump_inv I1 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  rw [show e1.sp - 1 = e.sp by omega] at I3
  have hs3 : (e1.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  have hl3 : (e1.emitIns 34 1 0 (u16b 65535)).len = e1.len + 1 + 2 := by
    rw [eI_len]; simp [Em.u16b]
  ihave Hcs := lvCs_mono (e' := e1.emitIns 34 1 0 (u16b 65535)) (emitIns_nc _ _ _ _ _)
    (emitIns_ni _ _ _ _ _) $$ Hcs
  iapply xst_if_body (e2 := e1.emitIns 34 1 0 (u16b 65535)) (p := e1.len + 1) (ls := ls) hx
    (X1.trans X3) hs3 I3 hl3 hC hX5.1 hX5.2.1 hG8
    $$ HS HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt, pStX, emitIns_nl]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4042ac`: `if (cond) then [else else']` after the keyword. -/
theorem xst_if (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4042ac#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `expect(c, "(")`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4042b9#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f .GPR)[6]! = 0x418104#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip c4 c7 xfd_lpar_ro (by decide) c6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  clear hgpr s6 c4 c7 c6 r13 hG' hcfg hrip hG h4 h13 hX2
  -- `++c->nest`, the condition, `c->nest--`
  iapply xst_ninc hx hcfg2 (Or.inr (Or.inr (Or.inl ⟨hrip2, rfl⟩))) hG2 $$ HC HΦ HV Lo H1 HW HN
  iintro %f1 %⟨hcfg1, hrip1, hn1, kk⟩ HV Lo H1 HW HN
  have hG1 : XsG G0 (f1 .GPR) :=
    ⟨(kk 4 (by decide)).trans hG2.1, (kk 13 (by decide)).trans hG2.2⟩
  clear kk hG2 hcfg2 hrip2
  obtain ⟨f, rfl⟩ : ∃ f', f' = f1 := ⟨_, rfl⟩
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have h4 := hG1.1
  have h13 := hG1.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4042e2#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact h13
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_ppi hx hcfg hrip c4 c7 c6 (by decide) hI hn1 $$ PP HC HΦ Hsrc Lo S0 HW HGl HV
    [HT Hfs HE Hcs Hlc] HN
  · unfold pStX; iframe
  iintro %f2 %⟨hX, -⟩ Lo H1 HQ
  unfold ppiPost
  icases HQ with ⟨%e1, %hok, HW, HGl, HV, HP, HN⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX
  have := hx.2.2.2.1
  iapply xst_ndec hX.1 (n := n) (by omega) (Or.inr (Or.inr (Or.inl ⟨hX.2.1, rfl⟩))) hG2.2 $$ HC HN
  iintro %f3 %⟨hcfg3, hrip3, hg3⟩ HN
  iapply xst_if_cond (ls := ls) hx hok hC hcfg3 hrip3 (by rw [hg3]; exact hG2) $$ HS HC HΦ Hsrc
    [HF Lo H1 H39] [HW HGl HV HP HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt]
  iframe

end

end SafeJIT.X86.Sep
