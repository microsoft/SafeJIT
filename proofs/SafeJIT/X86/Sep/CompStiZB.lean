/-
`statement_inner` (`0x404080`): the block: `end_scope` (`0x404119`), the closing brace and the
token tests.
-/
import SafeJIT.X86.Sep.CompStiZA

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
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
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
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

theorem xblk_rb_ro : RoHas 0x418449#64 ([125] ++ [0]) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40415e`: `end_scope`'s loop in a block: drop trailing locals deeper than the scope. -/
theorem xblk_es_loop {nl : Nat} :
    ∀ (k : Nat) (ls : List Loc) (f : Regs), ls.length = k + 1 → Cfg f → f .RIP = 0x40415e#64 →
    XsG G0 (f .GPR) → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) → (f .GPR)[2]! = lcE s k + 16#64 →
    (f .GPR)[1]! = s →
    ⊢ □ cCtx pm fa fn -∗ lcAt s ls nl -∗
      (∀ f' ls', ⌜Cfg f' ∧ f' .RIP = 0x404165#64 ∧ XsG G0 (f' .GPR)⌝ -∗ lcAt s ls' nl -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | k, ls, f, hl, hcfg, hrip, hG, h0, h6, h2 => by
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      have h : ls ≠ [] := by rintro rfl; simp at hl
      exact ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hl0 : ls0.length = k := by omega
    iintro #HC Hl K
    ihave #Hc := xst_c1 $$ HC
    ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
    obtain ⟨hlen, hnl, hls⟩ := hok
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    ihave ⟨HA, HE⟩ := (locArr_snoc s l ls0 0).1 $$ HA
    rw [Nat.zero_add, hl0]
    unfold entAt
    ihave ⟨E0, E1, E2, E3, E4⟩ := HE
    have g0 : gpr32 f 0 - 1#32 = BitVec.ofNat 32 k := by
      simp only [gpr32, h0]; apply BitVec.eq_of_toNat_eq; simp; omega
    have h4 := hG.1
    have h13 := hG.2
    generalize hG' : f .GPR = Gr at *
    xstep Hc
    rw [g0] at hgpr
    have s1 := hgpr
    simp only [ptsN_eq_bytes]
    xstep Hc with E3 (v := l.dep)
    all_goals try (rw [h6]; pside)
    xstep Hc
    split at hrip
    · have q0 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc with Hnn writes (bytesOf 4 (BitVec.ofNat 32 k))
      all_goals try (rw [q0])
      all_goals try (rw [h2]; pside)
      have s2 := hgpr
      xstep Hc
      have s3 := hgpr
      have q1 : gpr32 f 0 = BitVec.ofNat 32 k := by
        simp only [gpr32, hgpr]
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      have s4 := hgpr
      have hz0 := hzf
      xstep Hc
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      have hLo : LocOk ls0 nl := ⟨by omega, hnl, fun l' hl' => hls l' (by simp [hl'])⟩
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      ihave HS := entAt_slots _ l $$ [E0 E1 E2 E3 E4]
      · unfold entAt; iframe
      ihave HF := (slots_split (a := lcE s k) (b := lcE s (k + 1)) 3 (3 * (1024 - (k + 1)))
        (lcE_succ s _ (by omega))).2 $$ [HS HF]
      · iframe HS
        rw [List.length_append, List.length_singleton, hl0]; iexact HF
      ihave #Hnm' : [∗list] l' ∈ ls0, cstrQ l'.p .discard rwPerm l'.name $$ [Hnm]
      · ihave ⟨H, -⟩ := BigSepL.bigSepL_snoc.1 $$ Hnm; iexact H
      ihave Hsd : ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd $$ [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      ihave Hl : lcAt s ls0 nl $$ [HA HF Hnn Hns Hsd]
      · iapply lcAt_eq.2
        isplitr; · ipureintro; exact hLo
        iframe HA
        rw [hl0]
        isplitl [HF]
        · iapply slots_mvk rfl (by omega) $$ HF
        iframe
        imodintro; iexact Hnm'
      have hG2 : XsG G0 (f .GPR) := by xsg
      split at hrip <;> rename_i hz
      · iapply K $$ %f %ls0 %⟨hcfg, hrip, hG2⟩ Hl
      · rcases k with _ | k
        · simp [q1] at hz
        iapply xblk_es_loop k ls0 f hl0 hcfg hrip hG2 ?_ ?_ ?_ $$ HC Hl K
        · xsreg; apply BitVec.eq_of_toNat_eq; simp; omega
        · xsreg; rw [h6, lcE_succ s _ (by omega)]; bv_omega
        · xsreg; exact h2
    · have hG2 : XsG G0 (f .GPR) := by xsg
      iapply K $$ %f %(ls0 ++ [l]) %⟨hcfg, hrip, hG2⟩
      iapply lcAt_eq.2
      isplitr; · ipureintro; exact ⟨by simp; omega, hnl, hls⟩
      ihave Hnn := ptsN_of_bytes $$ Hnn
      ihave E0 := ptsN_of_bytes $$ E0
      ihave E1 := ptsN_of_bytes $$ E1
      ihave E2 := ptsN_of_bytes $$ E2
      ihave E3 := ptsN_of_bytes $$ E3
      ihave Hns := ptsN_of_bytes $$ Hns
      icases E4 with ⟨%w4, E4⟩
      ihave E4 := ptsN_of_bytes $$ E4
      isplitl [HA E0 E1 E2 E3 E4]
      · iapply (locArr_snoc s l ls0 0).2; iframe HA; rw [Nat.zero_add, hl0]; unfold entAt; iframe
      simp only [List.length_append, List.length_cons, List.length_nil]
      iframe
      isplitl [Hsd]
      · icases Hsd with ⟨%sd, Hsd⟩; iexists sd; rw [ptsN_eq_bytes]; iexact Hsd
      imodintro; iexact Hnm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404119`: the block's `end_scope`. -/
theorem xblk_es {nl : Nat} (ls : List Loc) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404119#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ lcAt s ls nl -∗
      (∀ f' ls', ⌜Cfg f' ∧ f' .RIP = 0x404165#64 ∧ XsG G0 (f' .GPR)⌝ -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ lcAt s ls' nl -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC Hfs Hl K
  ihave #Hc := xst_c1 $$ HC
  ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
  icases Hsd with ⟨%sd, Hsd⟩
  obtain ⟨hlen, hnl, hls⟩ := hok
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  simp only [ptsN_eq_bytes]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  have s1 := hgpr
  have r2 : (f .GPR)[1]! = s := by xsreg
  xstep Hc with Hsd (v := sd)
  all_goals try (first | pside | (rw [r2]; pside))
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with Hnn (v := BitVec.ofNat 32 ls.length)
  all_goals try (first | pside | (rw [r2]; pside))
  have s4 := hgpr
  have q1 : gpr32 f 6 = sd - 1#32 := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have q0 : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have r2' : (f .GPR)[1]! = s := by xsreg
  xstep Hc with Hsd writes (bytesOf 4 (sd - 1#32))
  all_goals try (first | pside | (rw [r2']; pside) | (rw [q1]; pside) | (rw [r2', q1]; pside))
  have s5 := hgpr
  have q0' : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hl : lcAt s ls nl $$ [HA HF Hnn Hns Hsd]
  · iapply lcAt_eq.2
    isplitr; · ipureintro; exact ⟨hlen, hnl, hls⟩
    iframe HA HF
    ihave Hnn := ptsN_of_bytes $$ Hnn
    ihave Hns := ptsN_of_bytes $$ Hns
    ihave Hsd := ptsN_of_bytes $$ Hsd
    iframe
    imodintro; iexact Hnm
  xstep Hc
  xstep Hc
  rw [q0'] at hrip
  have hG2 : XsG G0 (f .GPR) := by xsg
  split at hrip <;> rename_i hz
  · iapply K $$ %f %ls %⟨hcfg, hrip, hG2⟩ Hfs Hl
  · have hl1 : ls.length ≠ 0 := by rintro h; simp [h] at hz
    obtain ⟨k, hk⟩ : ∃ k, ls.length = k + 1 := ⟨ls.length - 1, by omega⟩
    have q0'' : gpr32 f 0 = BitVec.ofNat 32 ls.length := by
      simp only [gpr32, hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    clear hG2
    xstep Hc
    rw [q0''] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    have hG2 : XsG G0 (f .GPR) := by xsg
    iapply xblk_es_loop k ls f hk hcfg hrip hG2 ?_ ?_ ?_ $$ HC Hl
    · xsreg; apply BitVec.eq_of_toNat_eq; simp; omega
    · xsreg; rw [hk, cs_sext_ofNat (by omega)]; simp only [lcE]
      rw [show ∀ x : BitVec 64, (x + x <<< 1#2) <<< 3#2 = x * 24#64 by intro x; bv_decide]
      bv_omega
    · xsreg
    · iintro %f' %ls' %h Hl
      iapply K $$ %f' %ls' %h Hfs Hl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40410c`: the block's `expect(c, "}")` and `end_scope`. -/
theorem xblk_close (hx : XsE pm' G0 src bs n tb) {e1 : Em} {ls1 : List Loc} {L1 : List Lp}
    (hE : StE e e1 B L L1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40410c#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e1 ls1 L1 n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c1 $$ HC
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404119#64 := ⟨_, rfl⟩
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
  have c6 : (f .GPR)[6]! = 0x418449#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have r13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]; exact h13
  rw [bytesOf_qword ra1]
  iapply xsc_exp hx hcfg hrip c4 c7 xblk_rb_ro (by decide) c6 (by decide) (by decide)
    $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f2 %⟨hX2, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG2 := XsG.of_ret r13 hX2
  iapply xblk_es ls1 hX2.1 hX2.2.1 hG2 $$ HC Hfs Hlc
  iintro %f3 %ls3 %⟨hc3, hr3, hg3⟩ Hfs Hlc
  iapply xst_done (ls1 := ls3) hx hE hc3 hr3 hg3 $$ HC [HF Lo H1 H39]
    [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  · simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4040c0` (end of input?) and `0x4040fc` (is `cur` a `}`?): close the block (`0x40410c`)
or compile another statement (`0x4040c4`). -/
theorem xblk_br {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4040c0#64 ∨ f .RIP = 0x4040fc#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ cTkX G0[7]! src bs -∗
      (∀ f', ⌜Cfg f' ∧ (f' .RIP = 0x4040c4#64 ∨ f' .RIP = 0x40410c#64) ∧ XsG G0 (f' .GPR)⌝ -∗
        cTkX G0[7]! src bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hsrc HT K
  ihave #Hc := xst_c1 $$ HC
  have h13 := hG.2
  have h4 := hG.1
  rcases hrip with hrip | hrip
  · generalize hG' : f .GPR = Gr at *
    xstep Hc
    xstep Hc
    have kk : f .GPR = Gr := by rw [hgpr]
    rw [← kk] at hG
    split at hrip
    · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG⟩ HT
    · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG⟩ HT
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  ihave K : ∀ f', ⌜Cfg f' ∧ (f' .RIP = 0x4040c4#64 ∨ f' .RIP = 0x40410c#64) ∧ XsG G0 (f' .GPR)⌝ -∗
      ptsN (G0[7]! + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
      ptsN (G0[7]! + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [K HL H2t K0 P1 K4 K5 K6 K7 P2 KD]
  · iintro %f' %hf' K2 K3
    ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
    ihave HT := cTkX_intro $$ HL H1t H2t
    iapply K $$ %f' %hf' HT
  generalize hG' : f .GPR = Gr at *
  rw [show G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 by bv_omega,
    show G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (G0[7]! + 48#64), ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with K3 (v := BitVec.ofNat 32 t1.len)
  all_goals try (rw [h13])
  all_goals try pside4
  have u1 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, u1, vector_set!_getElem!_ne]
  have hG3 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans h4, (kk 13 (by decide)).trans h13⟩
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG3⟩ K2 K3
  clear kk u1 hgpr
  have m13 := hG3.2
  have m4 := hG3.1
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with K2 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try (rw [m13])
  all_goals try mside
  have v1 := hgpr
  have h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try rw [h0]
  · exact (huser t1.off (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  have w1 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → (f .GPR)[i]! = G4[i]! := by
    intro i hi; simp (disch := omega) only [hgpr, w1, v1, vector_set!_getElem!_ne]
  have hG5 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide)).trans m4, (kk 13 (by decide)).trans m13⟩
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inl hrip, hG5⟩ K2 K3
  · iapply K $$ %f %⟨hcfg, Or.inr hrip, hG5⟩ K2 K3

end

end SafeJIT.X86.Sep
