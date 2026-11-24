/-
`function_declaration` (`0x403df0`): the parameter loop's head (the Löb hypothesis) and the
comma path's advance (`0x404017`, `cur = next; next = lex(c)`, back to the loop head).
-/
import SafeJIT.X86.Sep.CompFDO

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

/-- The parameter loop's head `0x403ed8` (the Löb hypothesis), with `k` parameters so far. -/
abbrev xfdPH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) (p nm : Addr) (ig : Nat) : IP :=
  iprop(∀ (f : Regs) (k : Nat) (ls' : List Loc), ⌜Cfg f ∧ f .RIP = 0x403ed8#64 ∧
      (f .GPR)[4]! = G0[4]! - 24808 ∧ FdG G0 (f .GPR) ig nm⌝ -∗
    xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm k -∗
    pStX G0[7]! src bs (xfdS G0) (e0 k) ls' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x404017`: advance past the `,` and go back to the parameter loop's head. -/
theorem xfd_comma (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {ig k : Nat}
    {ls' : List Loc} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404017#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xfdPH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm ig -∗
      xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm k -∗
      pStX G0[7]! src bs (xfdS G0) (e0 k) ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH ⟨HB, Lo, H6, Hp, Hfn, HTl', HLp', Hpad, HW, HGl, HV, HN, HX⟩ HP
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 235 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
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
  -- `next = lex(c)` (into the scratch token at `rsp`)
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 236 (by omega) hsl (a := G0[4]! - 24816 - 1888)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40403d#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG2 : FdG G0 (f .GPR) ig nm := by xfdg
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = G0[4]! - 24808 := by xfdreg; exact h4
  have c6' : (f .GPR)[6]! = G0[7]! := by xfdreg; exact h3
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6'] at M
  iapply M $$ HC HΦ Hsrc Hsp H6 HV HW HL S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%-, Hsp, HV, HW, %o', %ln', %tk, HL, HT⟩ S0
  subst hra1
  clear M
  have hG3 : FdG G0 (f2 .GPR) ig nm := hG2.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 c6' hG2 hcfg hrip h4 hs8 hG
  generalize hG2' : f2 .GPR = G2 at *
  have g3 : G2[3]! = G0[7]! := hG3.1
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 236 (by omega) hsl (a := G0[4]! - 24816 - 1888) (by bv_omega)
    $$ Hb Hsp S0
  -- `next = tmp; cur_line = cur.line`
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
  icases HV with ⟨Hfn', ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f2 0 = t2.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [el0])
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
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave HT := cTkX_intro $$ HL T1 W3
  xstep Hc
  have hG4 : FdG G0 (f2 .GPR) ig nm := by xfdg
  have d4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact g4
  iapply IH $$ %f2 %k %ls' %⟨hcfg, hrip, d4, hG4⟩
    [HB Lo H6 Hp Hfn HTl' HLp' Hpad HW HGl HV HN HX] [HT Hfs HE Hcs Hlc]
  · unfold xfdR; iframe
  · unfold pStX; iframe

end

end SafeJIT.X86.Sep
