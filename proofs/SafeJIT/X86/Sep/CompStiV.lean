/-
`statement_inner` (`0x404080`): `for`: the skip loop over the increment's tokens
(`0x4046bd`, depth in `r14d`, advancing at `0x404658`), up to the matching `)`; then `0x404719`.
-/
import SafeJIT.X86.Sep.CompStiU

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

/-- The registers the skip loop keeps. -/
def XfRg (G0 : Vector (BitVec 64) 16) (qS : XLs) (tg : Nat) (cj : Option Nat)
    (Gr : Vector (BitVec 64) 16) : Prop :=
  XsG G0 Gr ∧ Gr[5]! = G0[7]! + 32#64 ∧ Gr[15]! = qS.t1.ll ∧
    Gr[12]!.setWidth 32 = BitVec.ofNat 32 tg ∧ Gr[3]!.setWidth 32 = xfCj cj

theorem XfRg.set {G0 Gr : Vector (BitVec 64) 16} {qS : XLs} {tg : Nat} {cj : Option Nat}
    (h : XfRg G0 qS tg cj Gr) {j : Nat}
    (hj : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 15) (v : BitVec 64) :
    XfRg G0 qS tg cj (Gr.set! j v) := by
  obtain ⟨a3, a4, a5, a12, a13, a15⟩ := hj
  obtain ⟨⟨h4, h13⟩, h5, h15, h12, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a3, vector_set!_getElem!_ne _ _ _ _ a4,
      vector_set!_getElem!_ne _ _ _ _ a5, vector_set!_getElem!_ne _ _ _ _ a12,
      vector_set!_getElem!_ne _ _ _ _ a13, vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem XfRg.ret {G0 Gr G' : Vector (BitVec 64) 16} {qS : XLs} {tg : Nat} {cj : Option Nat}
    (h : XfRg G0 qS tg cj Gr) (h4 : G'[4]! = Gr[4]!) (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) :
    XfRg G0 qS tg cj G' := by
  obtain ⟨⟨a4, a13⟩, a5, a15, a12, a3⟩ := h
  refine ⟨⟨h4.trans a4, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `XfRg` after steps writing only scratch registers. -/
macro "xfrg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption |
  refine XfRg.set ?_ (by decide) _)))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The frame the skip loop keeps. -/
abbrev xforR (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) (qS : XLs) : IP :=
  iprop(xstF E Φ ra dq' pm' fa src bs s e B L n tb G0 ∗ xstLo G0 n tb ∗
    slots (G0[4]! - 368) 1 ∗ snS (G0[4]! - 360) qS ∗ (∃ q, snT (G0[4]! - 360) q) ∗
    word4 (G0[4]! - 360 + 8#64) ∗ slots (G0[4]! - 104) 6 ∗ slots (G0[4]! - 56) 1)

/-- The skip loop's head `0x4046bd` (the Löb hypothesis), at depth `d`. -/
abbrev xforSkH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) (e3 : Em) (cj : Option Nat) (tg : Nat)
    (qS : XLs) : IP :=
  iprop(∀ (f : Regs) (d : BitVec 32), ⌜Cfg f ∧ f .RIP = 0x4046bd#64 ∧ XfRg G0 qS tg cj (f .GPR) ∧
      (f .GPR)[14]!.setWidth 32 = d⌝ -∗
    xforR E Φ ra dq' pm' fa src bs s e B L n tb G0 qS -∗ slots (G0[4]! - 360 + 208#64) 6 -∗
    xstSt fa G0[7]! src bs s e3 ls L n tb -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404658`: advance (`cur = next; next = lex(c)`) and go back to the skip loop's head. -/
theorem xfor_adv (hx : XsE pm' G0 src bs n tb) {e3 : Em} {cj : Option Nat} {tg : Nat} {qS : XLs}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404658#64) (hR : XfRg G0 qS tg cj (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xforSkH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 e3 cj tg qS -∗
      xforR E Φ ra dq' pm' fa src bs s e B L n tb G0 qS -∗ slots (G0[4]! - 360 + 208#64) 6 -∗
      xstSt fa G0[7]! src bs s e3 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc #IH ⟨HF, Lo, H1, HsS, HsT, W8, H56, H561⟩ H6
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c4 $$ HC
  obtain ⟨hpr', hal, hsl, -, hbs, -⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[13]! = G0[7]! := hR.1.2
  have h4 : Gr[4]! = G0[4]! - 360 := hR.1.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv0, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  xstep Hc
  xstep Hc
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  have hz0 : (f .ZMM)[0]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  have hz1 : (f .ZMM)[1]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  have hz2 : (f .ZMM)[2]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  clear hzmm
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [hz0])
  all_goals try qside h3
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try qside h3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [hz2])
  all_goals try qside h3
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  rw [← hv0]
  ispecialize W2 $$ %(G0[7]! + 32#64) B
  -- `next = lex(c)` (into the scratch token at `rsp + 0xd0`)
  ihave ⟨Hb, Hsp⟩ := xst_lo_open 236 (by omega) hsl (a := G0[4]! - 368 - 1888) (by bv_omega)
    $$ Lo
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404689#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.not_mem_nil] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | h <;>
      first | (simp (disch := decide) only [vector_set!_getElem!_ne]) | exact h.elim
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by xsreg; exact hs8
  have c7 : (f .GPR)[7]! = G0[4]! - 360 + 208#64 := by xsreg; rw [h4]
  have c6' : (f .GPR)[6]! = G0[7]! := by xsreg; exact h3
  ihave H6 := (slots_tokW _).1 $$ H6
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6'] at M
  iapply M $$ HC HΦ Hsrc Hsp H6 HV HW HL S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%-, Hsp, HV, HW, %o', %ln', %tk, HL, HT⟩ S0
  subst hra1
  clear M
  have hR3 : XfRg G0 qS tg cj (f2 .GPR) :=
    hR.ret (by rw [h42, h4]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
  have g14 : (f2 .GPR)[14]! = Gr[14]! := (hk2 14 (by decide)).trans (hk1 14 (by decide))
  have g4 : (f2 .GPR)[4]! = G0[4]! - 360 := hR3.1.1
  clear hk1 hk2 hgpr h42 c4 c7 c6' hcfg hrip h4 hs8 hR
  generalize hG2' : f2 .GPR = G2 at *
  have g3 : G2[13]! = G0[7]! := hR3.1.2
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xst_lo_close 236 (by omega) hsl (a := G0[4]! - 368 - 1888) (by bv_omega)
    $$ Hb Hsp
  -- `next = tmp; cur_line = cur.line`
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL3 $$ B3
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have el0 : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with E0 (v := u0)
  all_goals try qside g4
  have hz3 : (f2 .ZMM)[3]!.extractLsb' 0 128 = u0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 u0)
  all_goals try (erw [hz3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := u1)
  all_goals try qside g4
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn', ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0' : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [el0'])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn' Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn' HJ0; iexists _; iexact Hcl
  have hz4 : (f2 .ZMM)[4]!.extractLsb' 0 128 = u1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 u1)
  all_goals try (erw [hz4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E2 (v := u2)
  all_goals try qside g4
  xstep Hc with C2 writes (bytesOf 16 u2)
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  ihave B := blk_close $$ [C0 C1 C2]
  · isplitl [C0]; iexact C0; isplitl [C1]; iexact C1; iexact C2
  rw [← hu]
  ispecialize W3 $$ %(G0[7]! + 80#64) B
  ihave B := blk_close $$ [E0 E1 E2]
  · isplitl [E0]; iexact E0; isplitl [E1]; iexact E1; iexact E2
  rw [← hu]
  ihave H6 := tokW_close hL3 $$ B
  ihave H6 := (slots_tokW _).2 $$ H6
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave HT := cTkX_intro $$ HL T1 W3
  have hR4 : XfRg G0 qS tg cj (f2 .GPR) := by xfrg
  iapply IH $$ %f2 %((f2 .GPR)[14]!.setWidth 32) %⟨hcfg, hrip, hR4, rfl⟩
    [HF Lo S0 HsS HsT W8 H56 H561] H6 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xforR]; iframe
  · simp only [xstSt, pStX]; iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4046ce`: not the closing `)`: the end of the source (an error), or adjust the depth by
the `(` or `)` and advance. -/
theorem xfor_ce (hx : XsE pm' G0 src bs n tb) {e3 : Em} {cj : Option Nat} {tg : Nat} {qS : XLs}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4046ce#64) (hR : XfRg G0 qS tg cj (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xforSkH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 e3 cj tg qS -∗
      xforR E Φ ra dq' pm' fa src bs s e B L n tb G0 qS -∗ slots (G0[4]! - 360 + 208#64) 6 -∗
      xstSt fa G0[7]! src bs s e3 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc #IH HR H6 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c4 $$ HC
  ihave #Hc6 := xst_c6 $$ HC
  unfold pStX
  icases HP with ⟨HT, HPr⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  ihave K : ∀ f', ⌜Cfg f' ∧ XfRg G0 qS tg cj (f' .GPR) ∧
        (f' .RIP = 0x404658#64 ∨ f' .RIP = 0x404bea#64)⌝ -∗
      ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
      ptsN (G0[7]! + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
      ptsN (G0[7]! + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [HR H6 HW HGl HV HN HTl HLp HX HL H2t HPr P1 K4 K5 K6 K7 P2 KD]
  · iintro %f' %⟨hc', hg', hr'⟩ K0 K2 K3
    ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
    ihave HT := cTkX_intro $$ HL H1t H2t
    rcases hr' with hr' | hr'
    · iapply xfor_adv hx hc' hr' hg' $$ HC HΦ Hsrc IH HR H6 [HW HGl HV HT HPr HN HTl HLp HX]
      simp only [xstSt, pStX]; iframe
    · icases HR with ⟨-, Lo, H1, -⟩
      iapply xst_err hx hc' (Or.inr (Or.inr (Or.inr hr'))) hg'.1 $$ HC HΦ HV Lo H1 HW
  have h13 := hR.1.2
  generalize hG' : f .GPR = Gr at *
  rw [show G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 by bv_omega,
    show G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64), ptsN_eq_bytes 4 (G0[7]! + 48#64),
    ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (rw [h13])
  all_goals try pside4
  xstep Hc
  xstep Hc
  have hR1 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR1, Or.inr hrip⟩ K0 K2 K3
  xstep Hc
  xstep Hc
  xstep Hc
  have hR2 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR2, Or.inl hrip⟩ K0 K2 K3
  clear hR1 hgpr
  have m13 := hR2.1.2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with K3 (v := BitVec.ofNat 32 t1.len)
  all_goals try (rw [m13])
  all_goals try pside4
  xstep Hc
  have hR3 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR3, Or.inl hrip⟩ K0 K2 K3
  clear hR2 hgpr
  have n13 := hR3.1.2
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with K2 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try (rw [n13])
  all_goals try mside
  have h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try rw [h0]
  · exact (huser t1.off (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  have hR4 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  split at hrip
  · clear hR3 hgpr
    generalize hG4 : f .GPR = G4 at *
    xstep Hc6
    xstep Hc6
    xstep Hc6
    xstep Hc6
    xstep Hc6
    have hR5 : XfRg G0 qS tg cj (f .GPR) := by xfrg
    iapply K $$ %f %⟨hcfg, hR5, Or.inl hrip⟩ K0 K2 K3
  · clear hR3 hgpr
    generalize hG4 : f .GPR = G4 at *
    xstep Hc
    xstep Hc
    have hR5 : XfRg G0 qS tg cj (f .GPR) := by xfrg
    iapply K $$ %f %⟨hcfg, hR5, Or.inl hrip⟩ K0 K2 K3

end

end SafeJIT.X86.Sep
