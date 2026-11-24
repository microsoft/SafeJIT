/-
`statement_inner` (`0x404080`): `continue;` (`0x404b2e`).
-/
import SafeJIT.X86.Sep.CompStiF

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
  {G0 : Vector (BitVec 64) 16} {f : Regs} {ra1 : Addr}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.add_patch_spec.Stmt]


set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404b79`: `continue;` in a loop `l` without a known head: `emit_jump(c, OP_JMP)`, then
`add_patch(&l->conts, ...)`. -/
theorem xst_cont4 (hx : XsE pm' G0 src bs n tb) {l : Lp} {L0 : List Lp}
    (hI : e.Inv (B ++ chOpn (l :: L0) e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x404b79#64) (hG : XsG G0 (f .GPR)) (h3 : (f .GPR)[3]! = l.a) (hct : l.ct = none) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B (l :: L0) n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls (l :: L0) n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
  ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h l L0).1 $$ HCh
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b86#64 := ⟨_, rfl⟩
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
  have r3 : (f .GPR)[3]! = l.a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h3
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_ej (op := 33) hx hcfg hrip c4 c7 c6 (by decide)
    (by rw [show cPops 33 = 0 by decide]; exact Nat.zero_le _) $$ HC HΦ Lo S0 HW HV Hfs HE
  iintro %f2 %⟨hX, hl0, hsp⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
  subst hra1
  have q3 : (f2 .GPR)[3]! = l.a := (hX.2.2.2 3 (by decide)).trans r3
  have hG2 := XsG.of_ret r13 hX
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have hlen : e.len + 3 ≤ 65535 := by rw [eI_len] at hbd; simp [Em.u16b] at hbd; omega
  have hps : (pl32 l.co).length < 2 ^ 28 := by
    have := hI.opn_len; have := chOpn_len_co (l := l) (L := L0) (d := e.sp)
    simp only [pl32, List.length_map, List.length_append] at *; omega
  clear hgpr s6 hG' c4 c7 c6 r3 r13
  ihave ⟨%w1, S0⟩ := xst_slot _ $$ H1
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  have g4 := hG2.1
  generalize hG3 : f2 .GPR = G3 at *
  have hs8' : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [g4]; bv_omega
  xstep Hc
  xstep Hc
  have t2 := hgpr
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b99#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = l.a + 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [q3]
  have d6 : (f2 .GPR)[6]! = l.a + 32#64 + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [q3]; bv_omega
  have d2 : (f2 .GPR)[2]! = l.a + 32#64 + 12#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [q3]; bv_omega
  have d1 : (f2 .GPR)[1]!.setWidth 32 = (BitVec.ofNat 64 (e.len + 1)).setWidth 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6,
      gpr32, t2]
    rw [hl0]; apply BitVec.eq_of_toNat_eq; simp
  have e13 : (f2 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact hG2.2
  subst ha
  rw [bytesOf_qword ra1]
  iapply xsc_ap hx hcfg hrip d4 d7 d6 d2 hps $$ HC HΦ Lo S0 HW PC
  rw [d1, xst_pl32_snoc _ _ (by omega)]
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, PC⟩
  subst hra1
  have hG4 := XsG.of_ret e13 hX3
  clear hgpr s6 t2 hG3 d4 d7 d6 d2 d1 e13
  generalize hG5 : f3 .GPR = G5 at *
  have hcfg3 := hX3.1
  have hrip3 := hX3.2.1
  xstep Hc
  have hcp : cPops 33 = 0 ∧ cPushes 33 = 0 := by decide
  obtain ⟨I', X'⟩ := e.emitJump_inv hI (op := 33) (pops := 0) (by decide) (effOf_jmp _)
    (Nat.zero_le _) hlen
  have hok : StE e (e.emitIns 33 (cPops 33) (cPushes 33) (Em.u16b 65535)) B (l :: L0)
      ({ l with co := l.co ++ [e.len + 1] } :: L0) := by
    rw [hcp.1, hcp.2]
    refine ⟨X', by rw [emitIns_sp]; rfl, ?_, rfl⟩
    exact I'.perm (chOpn_co_perm B l L0 e.sp (e.len + 1))
  iapply xst_tacc (ra := ra) (dq' := dq') (s := s) (ls1 := ls) hx hok hcfg hrip
    (by rw [hgpr]; exact hG4) $$ HC HΦ Hsrc [HF Lo H1 H39]
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HH P0 P8 P12 PB PC Hr HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  ihave Hcs := lvCs_mono (emitIns_nc _ _ _ _ _) (emitIns_ni _ _ _ _ _) $$ Hcs
  simp only [xstSt, pStX, emitIns_nc, emitIns_nl, emitIns_ni]
  iframe
  iapply (lpAt_eq _ _).2; iexists l.a; iframe HH
  iapply (lpChain_cons _ _ _).2; isplitr
  · ipureintro; exact ⟨rfl, hne, hal8, fun h => by rw [hct] at h; cases h⟩
  iexists nx; iframe


private theorem xsc_nslt {t : Nat} (h : t < 2 ^ 31) :
    ¬ (BitVec.ofNat 64 t).slt 0#64 = true := by
  rw [BitVec.slt_eq_decide]; simp only [decide_eq_true_eq, BitVec.toInt_zero]
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404b52`: `continue;` in the loop `l`: jump back to its head if known. -/
theorem xst_cont3 (hx : XsE pm' G0 src bs n tb) {l : Lp} {L0 : List Lp}
    (hI : e.Inv (B ++ chOpn (l :: L0) e.sp)) (hC : ChCt e (l :: L0)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x404b52#64) (hG : XsG G0 (f .GPR)) (h3 : (f .GPR)[3]! = l.a) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B (l :: L0) n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls (l :: L0) n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
  ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h l L0).1 $$ HCh
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  rw [ptsN_eq_bytes 4 (h + 8#64)]
  xstep Hc with P8 (v := ctBv l.ct)
  all_goals try (rw [h3, ← ha])
  all_goals try pside4
  have s1 := hgpr
  have g6 : (Gr.set! 6 (BitVec.setWidth 64 (ctBv l.ct)))[6]!.setWidth 32 = ctBv l.ct := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  simp only [gpr32, s1, g6] at hrip
  ihave P8 := ptsN_of_bytes $$ P8
  rcases hct : l.ct with _ | t
  · simp only [hct, ctBv] at hrip
    rw [if_pos (by decide)] at hrip
    have hG2 : XsG G0 (f .GPR) := by xsg
    have h3' : (f .GPR)[3]! = l.a := by xsreg; exact h3
    iapply xst_cont4 hx hI hcfg hrip hG2 h3' hct $$ HC HΦ Hsrc [HF Lo H1 H39]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe
    iapply (lpAt_eq _ _).2; iexists h; iframe HH
    iapply (lpChain_cons _ _ _).2; isplitr
    · ipureintro; exact ⟨ha, hne, hal8, hco⟩
    iexists nx; iframe; simp only [hct, ctBv]; iframe
  · have hJ := hC l (List.mem_cons_self ..) t hct
    have htb : t ≤ e.len := le_trans hJ.2 hI.2.2.2.2.2.2.1
    have ht : t ≤ 65535 := le_trans htb hI.2.2.1
    have hm : (BitVec.ofNat 32 t).msb = false := by
      rw [BitVec.msb_eq_toNat]; simp; omega
    simp only [hct, ctBv, hm] at hrip
    rw [if_neg (by decide)] at hrip
    ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
    have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
    xstep Hc
    have s6 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b61#64 := ⟨_, rfl⟩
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
      try (rw [s1]; simp (disch := decide) only [vector_set!_getElem!_ne])
      exact h13
    have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 t := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
      try (rw [s1]; simp (disch := decide) only [vector_set!_getElem!_self])
      simp only [hct, ctBv]
      apply BitVec.eq_of_toNat_eq; simp
    have r13 : (f .GPR)[13]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]
      try (rw [s1]; simp (disch := decide) only [vector_set!_getElem!_ne])
      exact h13
    rw [bytesOf_qword ra1]
    iapply xsc_ejb hx hcfg hrip c4 c7 c6 (by omega) $$ HC HΦ Lo S0 HW HV Hfs HE
    iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, Hfs, HE⟩
    subst hra1
    have hG3 := XsG.of_ret r13 hX
    ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
    have hj := jb_eq e t
    have hlen : e.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
    obtain ⟨I', X'⟩ := e.jumpBack_inv hI hJ hlen
    have hok : StE e (e.jumpBack t) B (l :: L0) (l :: L0) := ⟨X', hj.2.1, I', rfl⟩
    have hcfg2 := hX.1
    have hrip2 := hX.2.1
    clear hgpr s6 c4 c7 c6 r13
    generalize hG5 : f2 .GPR = G5 at *
    xstep Hc
    ihave Hcs := lvCs_mono (e' := e.jumpBack t) hj.2.2.1 (jb_ni e t) $$ Hcs
    iapply xst_tacc (ra := ra) (dq' := dq') (s := s) (ls1 := ls) hx hok hcfg hrip
      (by rw [hgpr]; exact hG3) $$ HC HΦ Hsrc [HF Lo H1 H39]
      [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HH P0 P8 P12 PB PC Hr HX]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX, hj.2.2.2]
    iframe
    iapply (lpAt_eq _ _).2; iexists h; iframe HH
    iapply (lpChain_cons _ _ _).2; isplitr
    · ipureintro; exact ⟨ha, hne, hal8, hco⟩
    iexists nx; iframe; simp only [hct]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404b3f`: `continue;` after the keyword. -/
theorem xst_cont2 (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x404b3f#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L).1 $$ HLp
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64), ptsN_eq_bytes 8 (s + 24672#64)]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13])
  all_goals try mside
  have c0 : (f .GPR)[0]! = s := by xsreg
  have s1 := hgpr
  xstep Hc with HH (v := h)
  all_goals try (rw [c0])
  all_goals try mside
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  cases L with
  | nil =>
    ihave %hh := (show lpChain h [] ⊢ ⌜h = 0⌝ from .rfl) $$ HCh
    subst hh
    split at hrip <;> rename_i hz
    · have hG2 : XsG G0 (f .GPR) := by xsg
      iapply xst_err hx hcfg (Or.inr (Or.inr (Or.inl hrip))) hG2 $$ HC HΦ HV Lo H1 HW
    · exact absurd rfl hz
  | cons l L0 =>
    ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h l L0).1 $$ HCh
    split at hrip <;> rename_i hz
    · exfalso; apply hne
      revert hz; cases h0 : h == 0#64 <;> simp_all
    · have hG2 : XsG G0 (f .GPR) := by xsg
      have h3 : (f .GPR)[3]! = l.a := by xsreg; exact ha
      ihave Hfs := ptsN_of_bytes $$ Hfs
      ihave HH := ptsN_of_bytes $$ HH
      iapply xst_cont3 hx hI hC hcfg hrip hG2 h3 $$ HC HΦ Hsrc [HF Lo H1 H39]
      · isplitl [HF]; · iexact HF
        isplitl [Lo]; · iexact Lo
        isplitl [H1]; · iexact H1
        iexact H39
      simp only [xstSt, pStX]
      iframe
      iapply (lpAt_eq _ _).2; iexists h; iframe HH
      iapply (lpChain_cons _ _ _).2; isplitr
      · ipureintro; exact ⟨ha, hne, hal8, hco⟩
      iexists nx; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404b2e`: `accept(c, "continue")`. -/
theorem xst_cont (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404b2e#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404b3b#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x4181c7#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_continue_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  clear hgpr s6 c4 c7 c6 r13 hG'
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hz
  · iapply xst_dflt hx hI hcfg hrip (by xsg) $$ PP  HC HΦ Hsrc [HF Lo H1 H39]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe
  · iapply xst_cont2 hx hI hC hcfg hrip (by xsg) $$ HC HΦ Hsrc [HF Lo H1 H39]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404a7c`: `accept(c, "break")`. -/
theorem xst_brk (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404a7c#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #PP #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c7 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404a89#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x4181ae#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_acc hx hcfg hrip c4 c7 xst_break_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX
  have hcfg2 := hX.1
  have hrip2 := hX.2.1
  clear hgpr s6 c4 c7 c6 r13 hG'
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hz
  · iapply xst_cont hx hI hC hcfg hrip (by xsg) $$ PP  HC HΦ Hsrc [HF Lo H1 H39]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe
  · iapply xst_brk2 hx hI hcfg hrip (by xsg) $$ HC HΦ Hsrc [HF Lo H1 H39]
    · isplitl [HF]; · iexact HF
      isplitl [Lo]; · iexact Lo
      isplitl [H1]; · iexact H1
      iexact H39
    simp only [xstSt, pStX]
    iframe

end

end SafeJIT.X86.Sep
