/-
`statement_inner` (`0x404080`): the block: its loop (`0x4040c4`) and entry (`0x4040a6`).
-/
import SafeJIT.X86.Sep.CompStiZB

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


/-- The block's loop at `0x4040c4` (one more statement), after the statements so far took `e` to
`e'`. -/
abbrev xblkH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat)
    (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(∀ (f : Regs) (e' : Em) (ls' : List Loc) (L' : List Lp),
    ⌜Cfg f ∧ f .RIP = 0x4040c4#64 ∧ XsG G0 (f .GPR) ∧ StE e e' B L L'⌝ -∗
    xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xstSt fa G0[7]! src bs s e' ls' L' n tb -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4040c4`: the block's loop: `++c->nest`, `statement_inner(c)`, `c->nest--`, and the token
tests. -/
theorem xblk_loop (hx : XsE pm' G0 src bs n tb) (hC : ChCt e L) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xblkH E Φ ra dq' pm' fa src bs s e B L n tb G0 := by
  have hx' := hx
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx'
  iintro #HS #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e' %ls' %L' %⟨hcfg, hrip, hG, hok⟩ ⟨HF, Lo, H1, H39⟩
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c1 $$ HC
  iapply xst_ninc hx hcfg (Or.inl ⟨hrip, rfl⟩) hG $$ HC HΦ HV Lo H1 HW HN
  iintro %f1 %⟨hc1, hr1, hn1, kk⟩ HV Lo H1 HW HN
  have hG1 : XsG G0 (f1 .GPR) := ⟨(kk 4 (by decide)).trans hG.1, (kk 13 (by decide)).trans hG.2⟩
  clear kk hcfg hrip hG
  have hcfg := hc1
  have hrip := hr1
  clear hc1 hr1
  -- `statement_inner(c)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have h4 := hG1.1
  have h13 := hG1.2
  generalize hG3 : f1 .GPR = G3 at *
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  xstep Hc
  have u1 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4040e8#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [u1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f1 .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, u1]
    exact hs8
  have c7 : (f1 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, u1]
    exact h13
  have c13 : (f1 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u1]; exact h13
  have hI' : e'.Inv (B ++ chOpn L' e'.sp) := by rw [hok.2.1]; exact hok.2.2.1
  have hC' : ChCt e' L' := hC.ext hok.1 hok.2.1 hok.2.2.2
  rw [bytesOf_qword ra1]
  iapply xsc_sti (e := e') (B := B) (L := L') (ls := ls') hx hcfg hrip c4 c7 hn1 hI' hC'
    $$ HS HC HΦ Hsrc Lo S0 [HW HGl HV HP HN HTl HLp HX]
  · simp only [xstSt, nestAt]
    iframe
  iintro %f5 %⟨hX5, -⟩ Lo H1 HQ
  subst hra1
  unfold stPost
  icases HQ with ⟨%e3, %ls3, %L3, %hok3, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  have hok' := hok.trans hok3
  have hG5 := XsG.of_ret c13 hX5
  clear hgpr u1 c4 c7 c13 hs8 hcfg hrip hG3 h4 h13 hG1
  have hcfg := hX5.1
  have hrip := hX5.2.1
  -- `c->cur.kind`, `c->nest--`
  unfold pStX
  icases HP with ⟨HT, HPr⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  have m4 := hG5.1
  have m13 := hG5.2
  generalize hG6 : f5 .GPR = G6 at *
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (rw [m13])
  all_goals try pside4
  have s1 := hgpr
  ihave K0 := ptsN_of_bytes $$ K0
  ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
  ihave HT := cTkX_intro $$ HL H1t H2t
  have n13 : (f5 .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m13
  iapply xst_ndec (n := n) hcfg (by omega) (Or.inl ⟨hrip, rfl⟩) n13 $$ HC HN
  iintro %f6 %⟨hc6, hr6, hg6⟩ HN
  clear hcfg hrip
  have hcfg := hc6
  have hrip := hr6
  clear hc6 hr6
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → i ≠ 2 → (f6 .GPR)[i]! = G6[i]! := by
    intro i hi hi2
    simp (disch := omega) only [hgpr, s3, s2, hg6, s1, vector_set!_getElem!_ne]
  have hG7 : XsG G0 (f6 .GPR) := ⟨(kk 4 (by decide) (by decide)).trans m4,
    (kk 13 (by decide) (by decide)).trans m13⟩
  ihave K : ∀ f', ⌜Cfg f' ∧ (f' .RIP = 0x4040c4#64 ∨ f' .RIP = 0x40410c#64) ∧
      XsG G0 (f' .GPR)⌝ -∗ cTkX G0[7]! src bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [HF Lo H1 H39 HW HGl HV HPr HN HTl HLp HX]
  · iintro %f' %⟨hc', hr', hg'⟩ HT
    rcases hr' with hr' | hr'
    · iapply IH $$ %f' %e3 %ls3 %L3 %⟨hc', hr', hg', hok'⟩ [HF Lo H1 H39]
        [HW HGl HV HT HPr HN HTl HLp HX]
      · isplitl [HF]; · iexact HF
        isplitl [Lo]; · iexact Lo
        isplitl [H1]; · iexact H1
        iexact H39
      · simp only [xstSt, pStX]; iframe
    · iapply xblk_close (ls1 := ls3) hx hok' hc' hr' hg' $$ HC HΦ Hsrc [HF Lo H1 H39]
        [HW HGl HV HT HPr HN HTl HLp HX]
      · isplitl [HF]; · iexact HF
        isplitl [Lo]; · iexact Lo
        isplitl [H1]; · iexact H1
        iexact H39
      · simp only [xstSt, pStX]; iframe
  split at hrip
  · iapply xblk_br hcfg (Or.inl hrip) hG7 $$ HC Hsrc HT K
  · iapply xblk_br hcfg (Or.inr hrip) hG7 $$ HC Hsrc HT K

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4040a6`: a block: `c->fs->scope_depth++`, then its statements up to the `}`. -/
theorem xst_blk (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4040a6#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #HC #HΦ #Hsrc HFr ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c1 $$ HC
  ihave #IH := xblk_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (s := s) (B := B) hx hC $$ HS HC HΦ Hsrc
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `c->fs->scope_depth++`
  ihave ⟨%sd, Hsd, Hlk⟩ := xfd_lc_sd $$ Hlc
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  have s1 := hgpr
  have d0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (s + 24664#64)]
  xstep Hc with Hsd writes (bytesOf 4 (sd + 1#32)) (v := sd)
  all_goals try (rw [d0])
  all_goals try pside4
  have s2 := hgpr
  ihave Hsd := ptsN_of_bytes $$ Hsd
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hlc := Hlk $$ %(sd + 1#32) Hsd
  -- `c->cur.kind`
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  have k13 : (f .GPR)[13]! = G0[7]! := by
    simp (disch := decide) only [s2, s1, vector_set!_getElem!_ne]; exact h13
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (first | rw [k13] | rw [h13])
  all_goals try pside4
  have s3 := hgpr
  ihave K0 := ptsN_of_bytes $$ K0
  ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
  ihave HT := cTkX_intro $$ HL H1t H2t
  xstep Hc
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi hi2
    simp (disch := omega) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne]
  have hG7 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide) (by decide)).trans h4,
    (kk 13 (by decide) (by decide)).trans h13⟩
  ihave K : ∀ f', ⌜Cfg f' ∧ (f' .RIP = 0x4040c4#64 ∨ f' .RIP = 0x40410c#64) ∧
      XsG G0 (f' .GPR)⌝ -∗ cTkX G0[7]! src bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [HFr HW HGl HV Hfs HE Hcs Hlc HN HTl HLp HX]
  · iintro %f' %⟨hc', hr', hg'⟩ HT
    rcases hr' with hr' | hr'
    · iapply IH $$ %f' %e %ls %L %⟨hc', hr', hg', StE.refl hI⟩ HFr
        [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
      simp only [xstSt, pStX]; iframe
    · iapply xblk_close (ls1 := ls) hx (StE.refl hI) hc' hr' hg' $$ HC HΦ Hsrc HFr
        [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
      simp only [xstSt, pStX]; iframe
  split at hrip
  · iapply xblk_br hcfg (Or.inr hrip) hG7 $$ HC Hsrc HT K
  · iapply xblk_br hcfg (Or.inl hrip) hG7 $$ HC Hsrc HT K

end

end SafeJIT.X86.Sep
