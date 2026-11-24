/-
`expect` (`0x402330`): `cur` must be `s`, else `syntax_error`; then advance (inlined, as in
`accept`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompTok

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `va_list` view of `expect`'s three arguments (RSI, RDX, RCX). -/
theorem ex_vaF {R : List (BitVec 64)} {a n b : BitVec 64} (h1 : R.getD 1 0 = a)
    (h2 : R.getD 2 0 = n) (h3 : R.getD 3 0 = b) : VaF R [] exF ⟨8, 48, 0⟩ [a, n, b] := by
  have hp : parseDir (115 :: exB ++ [37, 46, 42, 115, 39]) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115,
        rest := exB ++ [37, 46, 42, 115, 39] } := by rfl
  rw [show exF = exA ++ 37 :: (115 :: exB ++ [37, 46, 42, 115, 39]) by simp [exF]]
  refine lx_vaF_lits _ (by decide) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · rw [hp]
    simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h1
  · rw [hp]; simp [Dir.nargs, Dir.hasArg]
  rw [hp]
  refine lx_vaF_lits _ (by decide) (VaF.dir _ _ ⟨32, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt,
      Dir.nargs]
    exact ⟨by simpa using h2, by simpa using h3⟩
  · simp [parseDir, pw, pflags, pnum, pprec, plen, Dir.hasArg, Dir.isInt, Dir.nargs]
  · exact VaF.lit _ _ _ _ (by decide) (VaF.nil _ _)

variable [G : EngineGS]

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x402347`: `expect`'s error exit, `syntax_error(exF, s, cur.len, cur.start)`. -/
theorem exp_err {E : CoPset} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
    {bs : List Byte} {p : Perm} {s : List Byte} {G0 : Vector (BitVec 64) 16} {t : Tok}
    (hp : p.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1976 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hs0 : G0[6]! ≠ 0) (hsl32 : s.length < 2 ^ 32) (h0s : 0 ∉ s)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x402347#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h3 : (f .GPR)[3]! = G0[7]!)
    (h5 : (f .GPR)[5]! = G0[6]!) :
    ⊢ codeAt 0x402330#64 expectCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ bytesQ G0[6]! .discard p (s ++ [0]) -∗
      slots (G0[4]! - 1968) 237 -∗ rtWorld -∗ cpVarsF fa -∗ tokAtX (G0[7]! + 32#64) src bs t -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #Hs0 Hs HW HV T
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hfm := lx_ro exF_ro $$ HC
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, -, -, X1, N1, -, -, -, -, -, -⟩ := tokAtX_eq.1 $$ T
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64), q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try rw [h3]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [h3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 80) 236 1 (by bv_omega)).1 $$ Hs
  ihave ⟨-, Hs⟩ := (slots_split (b := G0[4]! - 1872) 12 224 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40235d#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = 0x4180b3#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have c1 : (f .GPR)[1]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0d, #Hd⟩
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := exF) (args := [(f .GPR)[6]!, (f .GPR)[2]!, (f .GPR)[1]!])
    (ss := [StrR.mk (f .GPR)[6]! .discard p s, StrR.mk (f .GPR)[1]! .discard rwPerm (bs.drop t.off)])
    (fa := fa) (fn := fn) hcfg hrip (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (fun R hR => ex_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide))
      (hR.2.1 3 (by decide) (by decide)))
    (exF_fmt _ _ _ [] p hp s _ (by rw [c6]; exact hs0) (by rw [c1]; exact src_off_ne hsrc (by omega))
      h0s h0d hsl32 (by simp; omega))
  rw [c4, c7, c6, c1] at M
  ihave Hs := slots_mv (b := G0[4]! - 80 - 1792) (by bv_omega) $$ Hs
  iapply M $$ HC HV Hs HW Hfm [] HΦ
  simp only [strsAt]
  isplitl []; · iexact Hs0
  isplitl []; · iexact Hd
  iempintro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
/-- `0x402380`: `expect`'s advance (`cur = next; next = lex(c)`) and return. -/
theorem exp_adv {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
    {G0 : Vector (BitVec 64) 16} (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 1976 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x402380#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h3 : (f .GPR)[3]! = G0[7]!)
    (h12 : (f .GPR)[12]! = G0[12]!) (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!)
    (h15 : (f .GPR)[15]! = G0[15]!) {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} :
    ⊢ codeAt 0x402330#64 expectCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ slots (G0[4]! - 1968) 244 -∗
      bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[3]!) -∗
      bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[5]!) -∗ bytesQ G0[4]! dq' pm' (qword ra) -∗
      retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 1968) 246 ∗
        rtWorld ∗ cpVarsF fa ∗ cTkX G0[7]! src bs)) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 32#64) src bs t1 -∗
      tokAtX (G0[7]! + 80#64) src bs t2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Hs H1 H2 Hra K HW HV HL T1 T2
  generalize hG : f .GPR = Gr at *
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL2 $$ B2
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  have z0 := hzmm
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  xstep Hc
  xstep Hc
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  have hz : ∀ i, i < 3 → (f .ZMM)[i]!.extractLsb' 0 128 = [v0, v1, v2][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm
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
  rw [← hv]
  ispecialize W2 $$ %(G0[7]! + 32#64) B
  ihave ⟨Hs, Hs8⟩ := (slots_split (b := G0[4]! - 80) 236 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, Hs7⟩ := slots_succ.1 $$ Hs8
  ihave Hs7 := slots_mv (b := G0[4]! - 72) (by bv_omega) $$ Hs7
  ihave ⟨Hs6, Hpad⟩ := (slots_split (b := G0[4]! - 24) 6 1 (by bv_omega)).1 $$ Hs7
  ihave Htw := (slots_tokW _).1 $$ Hs6
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x4023a6#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (subst hra3; pside hs)
  rw [bytesOf_qword ra3]
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have c6 : (f .GPR)[6]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  ihave Hs := slots_mv (b := G0[4]! - 80 - 1888) (by bv_omega) $$ Hs
  iapply M $$ HC HΦ Hsrc Hs Htw HV HW HL Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%h0, Hs, HV, HW, %o', %ln', %tk, HL, HT⟩ Hr
  rw [hra3] at hrip2
  clear M hra3
  have g3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hcs2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by rw [hsp2]; bv_omega
  have gk : (f2 .GPR)[12]! = G0[12]! ∧ (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧
      (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hcs2 _ (by decide), hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, h13, h14, h15]
  clear hcs2 hgpr hsp2
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  ihave ⟨%u0, %u1, %u2, %hu, E0, E1, E2⟩ := blk_open hL3 $$ B3
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with E0 (v := u0)
  all_goals try qside g4
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have hz3 : (f2 .ZMM)[3]!.extractLsb' 0 128 = u0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 u0)
  all_goals try (erw [hz3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := u1)
  all_goals try qside g4
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have e0 : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [e0])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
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
  ihave Htw := tokW_close hL3 $$ B
  ihave Hs6 := (slots_tokW _).2 $$ Htw
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave HT := cTkX_intro $$ HL T1 W3
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_mv (b := G0[4]! - 1968) (by bv_omega) $$ Hs
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 6 (by bv_omega) $$ Hs Hs6
  simp only [bytesOf_qword]
  have g4' : G2[4]! = G0[4]! - 72 := g4
  xstep Hc
  xstep Hc with H1 (v := G0[3]!)
  all_goals try sload g4'
  xstep Hc with H2 (v := G0[5]!)
  all_goals try sload g4'
  xstep Hc with Hra (v := ra)
  all_goals try sload g4'
  ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs Hpad
  ihave H1 := p_slot_of_qword $$ H1
  ihave H2 := p_slot_of_qword $$ H2
  ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs H2
  iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HV HT] Hra
  · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4']; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gk.1, gk.2.1,
        gk.2.2.1, gk.2.2.2]
  · isplitl [Hs]
    · iexact Hs
    · iframe HW HV; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
spec_holds expect_spec := by
  replace hrip : f .RIP = 0x402330#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hsrc #Hstr Hs HW HV HT Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := expect_code $$ Ht
  iunfold cstrQ at Hstr
  icases Hstr with ⟨%h0s, #Hs0⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := G0[4]! - 1968) (b := G0[4]! - 16) 244 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w2, H2⟩, -⟩ := slots_succ.1 $$ Hs2
  have a8 : G0[4]! - (16 : Addr) + (8 : Addr) = G0[4]! - (8 : Addr) := by bv_omega
  rw [a8]
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w2]
  xstep Hc with H2 writes (bytesOf 8 G0[5]!)
  all_goals try mside
  have b16 : G0[4]! - (8 : Addr) - (8 : Addr) = G0[4]! - (16 : Addr) := by bv_omega
  xstep Hc
  rw [ptsN_eq_bytes 8 (G0[4]! - 16) w1]
  xstep Hc with H1 writes (bytesOf 8 G0[3]!)
  all_goals try (rw [b16])
  all_goals try mside
  xstep Hc
  xstep Hc
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb1, K0, P1, X1, N1, L1, M1, S1, B1, P2, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K0 (v := t1.kind)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  rotate_left
  · ihave K0 := ptsN_of_bytes $$ K0
    ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
    have q : (f .GPR)[4]! = G0[4]! - 72 ∧ (f .GPR)[3]! = G0[7]! ∧ (f .GPR)[5]! = G0[6]! := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self] <;> bv_omega
    ihave ⟨Hs, -⟩ := (slots_split (b := G0[4]! - 72) 237 7 (by bv_omega)).1 $$ Hs
    iapply (exp_err hp hal hsl hbs hs0 hsl32 h0s hsrc hcfg hrip q.1 q.2.1 q.2.2)
      $$ Hc HC HΦ Hsrc Hs0 Hs HW HV T1
  xstep Hc
  ihave ⟨Hs, Hs8⟩ := (slots_split (b := G0[4]! - 80) 236 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, Hs7⟩ := slots_succ.1 $$ Hs8
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402368#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have c7 : (f .GPR)[7]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := strlen_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := p) (s := s) hcfg hrip h0s hp rfl
  rw [c4, c7] at M
  iapply M $$ Ht Hs0 Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  rw [hra1] at hrip2
  clear M hra1
  have g3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hg2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g5 : (f2 .GPR)[5]! = G0[6]! := by
    rw [hg2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g0 : (f2 .GPR)[0]! = BitVec.ofNat 64 s.length := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have gk : (f2 .GPR)[12]! = G0[12]! ∧ (f2 .GPR)[13]! = G0[13]! ∧ (f2 .GPR)[14]! = G0[14]! ∧
      (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hg2, hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hg2 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · ihave K0 := ptsN_of_bytes $$ K0
    ihave N1 := ptsN_of_bytes $$ N1
    rw [← q48]
    ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
    have q : (f2 .GPR)[4]! = G0[4]! - 72 ∧ (f2 .GPR)[3]! = G0[7]! ∧ (f2 .GPR)[5]! = G0[6]! := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self, g3, g4, g5]
    ihave Hr := p_slot_of_qword $$ Hr
    ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
    iapply (exp_err hp hal hsl hbs hs0 hsl32 h0s hsrc hcfg hrip q.1 q.2.1 q.2.2)
      $$ Hc HC HΦ Hsrc Hs0 Hs HW HV T1
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [g3]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  ihave K0 := ptsN_of_bytes $$ K0
  ihave N1 := ptsN_of_bytes $$ N1
  ihave X1 := ptsN_of_bytes $$ X1
  rw [← q48, ← q40]
  ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40237c#64 := ⟨_, rfl⟩
  rw [← bytesOf_qword ra1]
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (subst hra2; pside g4)
  rw [bytesOf_qword ra2]
  have c4 : (f2 .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; bv_omega
  have c7 : (f2 .GPR)[7]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f2 .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  have c2 : (f2 .GPR)[2]!.toNat = t1.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · simp; omega
    · rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  ihave #Hd := cstr_dropQ t1.off (by omega) $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := p) (sa := bs.drop t1.off) (sb := s)
    (n := t1.len) hcfg hrip h0a h0s c2 rfl hp rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht Hd Hs0 Hr
  iintro %f3 %⟨hcfg3, hrip3, r0, r1, r8, hg3, -⟩ - - Hr
  rw [hra2] at hrip3
  clear M hra2
  have k : (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[5]! = G0[6]! ∧
      (f3 .GPR)[12]! = G0[12]! ∧ (f3 .GPR)[13]! = G0[13]! ∧
      (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg3, hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g3, g4, g5,
        gk.1, gk.2.1, gk.2.2.1, gk.2.2.2] <;> bv_omega
  clear hg3 hgpr
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip
  · have q : (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[5]! = G0[6]! := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
        vector_set!_getElem!_self, k.1, k.2.1, k.2.2.1]
    ihave Hr := p_slot_of_qword $$ Hr
    ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
    iapply (exp_err hp hal hsl hbs hs0 hsl32 h0s hsrc hcfg hrip q.1 q.2.1 q.2.2)
      $$ Hc HC HΦ Hsrc Hs0 Hs HW HV T1
  have q : (f3 .GPR)[4]! = G0[4]! - 72 ∧ (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[12]! = G0[12]! ∧
      (f3 .GPR)[13]! = G0[13]! ∧ (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, k.1, k.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2]
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 237 7 (by bv_omega) $$ Hs Hs7
  iapply (exp_adv hpr' hal hsl hbs hcfg hrip q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    $$ Hc HC HΦ Hsrc Hs H1 H2 Hra K HW HV HL T1 T2

end
