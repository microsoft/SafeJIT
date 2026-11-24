/-
`statement_inner` (`0x404080`): `break;` (`0x404a91`).
-/
import SafeJIT.X86.Sep.CompStiE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem xst_pl32_snoc (l : List Nat) (k : Nat) (hk : k < 2 ^ 32) :
    pl32 l ++ [(BitVec.ofNat 64 k).setWidth 32] = pl32 (l ++ [k]) := by
  simp only [pl32, List.map_append, List.map_cons, List.map_nil]
  congr 2; apply BitVec.eq_of_toNat_eq; simp; try omega

theorem xst_ecx {k : Nat} (hk : k < 2 ^ 32) :
    ((BitVec.ofNat 64 k).setWidth 32).setWidth 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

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
set_option maxHeartbeats 16000000 in
/-- `add_patch(&l->x, &l->n, &l->cap, at)`. -/
theorem xsc_ap (hx : XsE pm' G0 src bs n tb) (hcfg : Cfg f) (hrip : f .RIP = &add_patch#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 368) {a : Addr} {ps : List (BitVec 32)} (h7 : (f .GPR)[7]! = a)
    (h6 : (f .GPR)[6]! = a + 8#64) (h2 : (f .GPR)[2]! = a + 12#64) (hps : ps.length < 2 ^ 28) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ xstLo G0 n tb -∗
      bytesAt (G0[4]! - 368) rwPerm (qword ra1) -∗ rtWorld -∗ plAt a ps -∗
      xscK E Φ G0 n tb (f .GPR) ra1 (fun _ => True)
        iprop(rtWorld ∗ plAt a (ps ++ [(f .GPR)[1]!.setWidth 32])) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Lo S0 HW HP K
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave #HR := cCtx_rt $$ HC
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 22 (by omega) hsl (a := G0[4]! - 368 - 176) (by bv_omega) $$ Lo
  have M := add_patch_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (ps := ps) hcfg hrip rfl (by rw [h6, h7]) (by rw [h2, h7]) hps
  rw [h4, h7] at M
  iapply M $$ HR HΦ Hsp HW HP S0
  iintro %f2 %hX ⟨Hsp, HW, HP⟩ S0
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 22 (by omega) hsl (a := G0[4]! - 368 - 176) (by bv_omega) $$ Hb Hsp
  iapply K $$ %f2 %⟨hX, trivial⟩ Lo S0 [HW HP]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404aa4`: `break;` inside the loop `l`: `emit_jump(c, OP_JMP)`, then
`add_patch(&l->breaks, ...)`. -/
theorem xst_brk3 (hx : XsE pm' G0 src bs n tb) {l : Lp} {L0 : List Lp}
    (hI : e.Inv (B ++ chOpn (l :: L0) e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x404aa4#64) (hG : XsG G0 (f .GPR)) (h3 : (f .GPR)[3]! = l.a) :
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404ab1#64 := ⟨_, rfl⟩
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
  have hps : (pl32 l.br).length < 2 ^ 28 := by
    have := hI.opn_len; have := chOpn_len_br (l := l) (L := L0) (d := e.sp)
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404ac4#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8'])
  all_goals try (subst hra1; mside)
  have d4 : (f2 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    exact hs8'
  have d7 : (f2 .GPR)[7]! = l.a + 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [q3]
  have d6 : (f2 .GPR)[6]! = l.a + 16#64 + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [q3]; bv_omega
  have d2 : (f2 .GPR)[2]! = l.a + 16#64 + 12#64 := by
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
  iapply xsc_ap hx hcfg hrip d4 d7 d6 d2 hps $$ HC HΦ Lo S0 HW PB
  rw [d1, xst_pl32_snoc _ _ (by omega)]
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, PB⟩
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
      ({ l with br := l.br ++ [e.len + 1] } :: L0) := by
    rw [hcp.1, hcp.2]
    refine ⟨X', by rw [emitIns_sp]; rfl, ?_, rfl⟩
    exact I'.perm (chOpn_br_perm B l L0 e.sp (e.len + 1))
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
  · ipureintro; exact ⟨rfl, hne, hal8, hco⟩
  iexists nx; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404a91`: `break;` after the keyword. -/
theorem xst_brk2 (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x404a91#64) (hG : XsG G0 (f .GPR)) :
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
      iapply xst_err hx hcfg (Or.inr (Or.inl hrip)) hG2 $$ HC HΦ HV Lo H1 HW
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
      iapply xst_brk3 hx hI hcfg hrip hG2 h3 $$ HC HΦ Hsrc [HF Lo H1 H39]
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

end

end SafeJIT.X86.Sep
