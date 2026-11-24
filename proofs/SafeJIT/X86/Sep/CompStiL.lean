/-
`statement_inner` (`0x404080`): `if (cond) then [else else']` after the `then` branch
(`0x40435a`): the optional `else` and the final patch.
-/
import SafeJIT.X86.Sep.CompStiK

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

/-- Patching the newest open jump `a` closes a statement. -/
theorem xst_if_fin {e e' : Em} {B : List (Nat × Nat)} {L L' : List Lp} {a : Nat}
    (hX : e.Ext e') (hs : e'.sp = e.sp) (hI : e'.Inv ((a, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) : StE e (e'.patch a) B L L' ∧ a + 1 < e'.len := by
  obtain ⟨I', X'⟩ := Em.patch_inv' hI hs.symm
  exact ⟨⟨hX.trans X', hs, I', hL⟩, hI.key_lt (List.mem_cons_self ..)⟩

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

set_option maxRecDepth 200000 in
/-- `patch_jump(c, a)` from the body, keeping RDI. -/
theorem xsc_pj7 {f : Regs} {ra1 : Addr} (hcfg : Cfg f) (hrip : f .RIP = &patch_jump#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368)
    (h7 : (f .GPR)[7]! = G0[7]!) {a : Nat} (h6 : (f .GPR)[6]! = BitVec.ofNat 64 a) (ha : a + 1 < e.len) :
    ⊢ □ cCtx pm fa fn -∗ bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ f2, ⌜XRet (f .GPR) (G0[4]! - 368) ra1 f2 ∧ (f2 .GPR)[7]! = G0[7]!⌝ -∗
        slots (G0[4]! - 368) 1 -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e.patch a) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC S0 Hfs HE K
  ihave #Ht := lx_text' $$ HC
  have M := patch_jump_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (s := s) (e := e) hcfg hrip rfl h6 ha
  rw [h4, h7] at M
  iapply M $$ Ht Hfs HE S0
  iintro %f2 %hX ⟨%h7', Hfs, HE⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  iapply K $$ %f2 %⟨hX, h7'⟩ S0 Hfs HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404377`: `else`: jump over the `else` branch, patch the condition's jump at `p`, and
compile the `else` branch. -/
theorem xst_if_else (hx : XsE pm' G0 src bs n tb) {e3 : Em} {L' : List Lp} {p : Nat}
    (hX : e.Ext e3) (hs : e3.sp = e.sp) (hI : e3.Inv ((p, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404377#64) (hG : XsG G0 (f .GPR))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 p) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e3 ls L' n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `emit_jump(c, OP_JUMP)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404384#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 33 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rfl
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h3
  rw [bytesOf_qword ra1]
  iapply xsc_ej (e := e3) (op := 33) hx hcfg hrip c4 c7 c6 (by decide)
    (by rw [show cPops 33 = 0 by decide]; omega) $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f2 %⟨hX2, h20, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  have q3 : (f2 .GPR)[3]! = BitVec.ofNat 64 p := (hX2.2.2.2 3 (by decide)).trans r3
  have hcp : cPops 33 = 0 ∧ cPushes 33 = 0 := by decide
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e3.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I4, X4⟩ := e3.emitJump_inv hI (op := 33) (pops := 0) (by decide) (effOf_jmp _)
    (Nat.zero_le _) hlen
  have I4' : (e3.emitIns 33 0 0 (u16b 65535)).Inv
      ((p, e.sp) :: (e3.len + 1, e.sp) :: (B ++ chOpn L' e.sp)) := by
    apply I4.perm; rw [hs, Nat.sub_zero]; exact List.Perm.swap _ _ _
  have ha := I4'.key_lt (List.mem_cons_self ..)
  have hs4 : (e3.emitIns 33 0 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  have hl4 : (e3.emitIns 33 0 0 (u16b 65535)).len = e3.len + 3 := by rw [eI_len]; simp [u16b]
  obtain ⟨I5, X5⟩ := Em.patch_inv' I4' hs4.symm
  clear hgpr s6 c4 c7 c6 r13 r3
  -- `patch_jump(c, p)`
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX2.1
  have hrip2 := hX2.2.1
  have g4 := hG2.1
  have g13 := hG2.2
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  have t1 := hgpr
  xstep Hc
  have t2 := hgpr
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404390#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne, t2, t1])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6,
      t2, t1]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6,
      t2, t1]
    exact g13
  have d6 : (f2 .GPR)[6]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6,
      t2, t1]
    simp only [gpr32, hG3]; rw [q3]; apply BitVec.eq_of_toNat_eq; simp; omega
  have d13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6, t2, t1]; exact g13
  have d5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (e3.len + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6,
      t2, t1]
    simp (disch := decide) only [gpr32, t2, t1, hG3, vector_set!_getElem!_ne]
    rw [h20]; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [bytesOf_qword ra1]
  iapply xsc_pj7 (e := e3.emitIns 33 0 0 (u16b 65535)) hcfg hrip d4 d7 d6 ha $$ HC S0 Hfs HE
  iintro %f3 %⟨hX3, h37⟩ H1 Hfs HE
  subst hra1
  have hG4 := XsG.of_ret d13 hX3
  have q5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (e3.len + 1) := (hX3.2.2.2 5 (by decide)).trans d5
  clear hgpr s6 t1 t2 d4 d7 d6 d13 d5
  -- `++c->nest`
  iapply xst_ninc hx hX3.1 (Or.inr (Or.inr (Or.inr ⟨hX3.2.1, rfl⟩))) hG4 $$ HC HΦ HV Lo H1 HW HN
  iintro %f4 %⟨hcfg4, hrip4, hn1, kk⟩ HV Lo H1 HW HN
  have hG5 : XsG G0 (f4 .GPR) := ⟨(kk 4 (by decide)).trans hG4.1, (kk 13 (by decide)).trans hG4.2⟩
  have u7 : (f4 .GPR)[7]! = G0[7]! := (kk 7 (by decide)).trans h37
  have u5 : (f4 .GPR)[5]! = BitVec.ofNat 64 (e3.len + 1) := (kk 5 (by decide)).trans q5
  -- `statement_inner(c)`
  ihave ⟨%w2, S0⟩ := xst_slot _ $$ H1
  have g4' := hG5.1
  have g13' := hG5.2
  clear hG3
  generalize hG6 : f4 .GPR = G6 at *
  have hs8'' : G6[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4043ad#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8''])
  all_goals try (subst hra1; mside)
  have k4 : (f4 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hs8''
  have k7 : (f4 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u7
  have k13 : (f4 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13'
  have k5 : (f4 .GPR)[5]! = BitVec.ofNat 64 (e3.len + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u5
  have hs5 : ((e3.emitIns 33 0 0 (u16b 65535)).patch p).sp = e.sp := by rw [Em.patch_sp, hs4]
  have hC5 : ChCt ((e3.emitIns 33 0 0 (u16b 65535)).patch p) L' :=
    hC.ext (hX.trans (X4.trans X5)) hs5 hL
  ihave Hcs := lvCs_mono (e' := (e3.emitIns 33 0 0 (u16b 65535)).patch p) (emitIns_nc _ _ _ _ _)
    (emitIns_ni _ _ _ _ _) $$ Hcs
  rw [bytesOf_qword ra1]
  iapply xsc_sti (e := (e3.emitIns 33 0 0 (u16b 65535)).patch p) (B := (e3.len + 1, e.sp) :: B)
    (L := L') (ls := ls) hx hcfg hrip k4 k7 hn1 (by rw [hs5]; exact I5) hC5
    $$ HS HC HΦ Hsrc Lo S0 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xstSt, pStX, Em.patch_nl, emitIns_nl]
    iframe
  iintro %f5 %⟨hX5, -⟩ Lo H1 HQ
  subst hra1
  unfold stPost
  icases HQ with ⟨%e6, %ls6, %L2, %hE6, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  have hG7 := XsG.of_ret k13 hX5
  have q5' : (f5 .GPR)[5]! = BitVec.ofNat 64 (e3.len + 1) := (hX5.2.2.2 5 (by decide)).trans k5
  obtain ⟨X6, hs6, I6, hL6⟩ := hE6
  rw [hs5] at I6
  obtain ⟨hE, ha6⟩ := xst_if_fin (hX.trans (X4.trans (X5.trans X6))) (by rw [hs6, hs5]) I6
    (hL6.trans hL)
  -- `c->nest--`
  have := hx.2.2.2.1
  iapply xst_ndec hX5.1 (n := n) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨hX5.2.1, rfl⟩))))
    hG7.2 $$ HC HN
  iintro %f6 %⟨hcfg6, hrip6, hg6⟩ HN
  clear hgpr hG6 k4 k7 k13 k5
  generalize hG8 : f6 .GPR = G8 at *
  xstep Hc
  have hG9 : XsG G0 (f6 .GPR) := by xsg; rw [hg6]; exact hG7
  have v6 : (f6 .GPR)[6]! = BitVec.ofNat 64 (e3.len + 1) := by
    xsreg; simp only [gpr32, hG8, hg6, q5']; apply BitVec.eq_of_toNat_eq; simp; omega
  iapply xst_tpj (ls1 := ls6) hx hE ha6 hcfg hrip hG9 v6 $$ HC [HF Lo H1 H39]
    [HW HGl HV HP HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40435a`: after the `then` branch: `c->nest--` and an optional `else`. -/
theorem xst_if_then (hx : XsE pm' G0 src bs n tb) {e3 : Em} {L' : List Lp} {p : Nat}
    (hXe : e.Ext e3) (hs : e3.sp = e.sp) (hI : e3.Inv ((p, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40435a#64) (hG : XsG G0 (f .GPR))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 p) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e3 ls L' (n + 1) tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  have := hx.2.2.2.1
  iapply xst_ndec hcfg (n := n) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrip, rfl⟩))))
    hG.2 $$ HC HN
  iintro %f1 %⟨hcfg1, hrip1, hg1⟩ HN
  have hG1 : XsG G0 (f1 .GPR) := by rw [hg1]; exact hG
  have h31 : (f1 .GPR)[3]! = BitVec.ofNat 64 p := by rw [hg1]; exact h3
  clear hcfg hrip hG h3 hg1
  clear f
  obtain ⟨f, rfl⟩ : ∃ f', f' = f1 := ⟨_, rfl⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG1.1
  have h13 := hG1.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40436f#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x418192#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h31
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_else_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX
  have q3 : (f2 .GPR)[3]! = BitVec.ofNat 64 p := (hX.2.2.2 3 (by decide)).trans r3
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  clear hgpr s6 c4 c7 c6 r13 r3 hG'
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hz
  · ihave #Hc6 := xst_c6 $$ HC
    have hG4 : XsG G0 (f2 .GPR) := by xsg
    have t3 : (f2 .GPR)[3]! = BitVec.ofNat 64 p := by rw [hgpr]; exact q3
    clear hgpr
    generalize hG5 : f2 .GPR = G5 at *
    xstep Hc6
    have t6 : (f2 .GPR)[6]! = BitVec.ofNat 64 p := by
      xsreg; simp only [gpr32, hG5]; rw [t3]; apply BitVec.eq_of_toNat_eq; simp
      have := hI.key_lt (List.mem_cons_self ..); have := hI.2.2.1; omega
    have hG6 : XsG G0 (f2 .GPR) := by xsg
    clear hgpr
    generalize hG7 : f2 .GPR = G7 at *
    xstep Hc6
    obtain ⟨hE, ha⟩ := xst_if_fin hXe hs hI hL
    iapply xst_tpj (ls1 := ls) hx hE ha hcfg hrip (by rw [hgpr]; exact hG6)
      (by rw [hgpr]; exact t6) $$ HC [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe
  · iapply xst_if_else (ls := ls) hx hXe hs hI hL hC hcfg hrip (by xsg) (by rw [hgpr]; exact q3)
      $$ HS HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe

end

end SafeJIT.X86.Sep
