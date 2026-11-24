/-
`object_literal` (`0x403794`): a string key's interning (`0x403815`): `k = prop_index(name)`,
advance (`cur = next; next = lex(c)`, through the scratch token), then the value.
-/
import SafeJIT.X86.Sep.CompObjLitV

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
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_prop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_index_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403815`: intern the copied key at RBP, advance, then the value. -/
theorem ol_name (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat) (hn : n ≤ 1000) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {buf : Addr} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403815#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : OlG G0 (f .GPR)) (h5 : (f .GPR)[5]! = buf) :
    ⊢ codeAt 0x403794#64 olCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ gName buf -∗
      □ olH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
      olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ olLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #Hgn #IH HF Lo HW HGl HV HP HN
  ihave %hpm := lx_pm' $$ HC
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  generalize hG0 : f .GPR = Gr at *
  -- `k = prop_index(name)`
  ihave ⟨HPr, KGl⟩ := ol_props $$ HGl
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403820#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f .GPR) := by olg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f .GPR)[7]! = buf := by oreg; exact h5
  have c13 : (f .GPR)[13]! = G0[4]! - 88 := by oreg; exact h4
  ihave #HRc := cCtx_rt $$ HC
  have M := prop_index_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7] at M
  iapply M $$ HRc HΦ Hgn Hsp HPr HW S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%i, %hi0, #Hpn, Hsp, HPr, HW⟩ S0
  subst hra1
  clear M
  ihave %hi := (show propName i ⊢ ⌜i < 4096⌝ by
    unfold propName; iintro ⟨%a, %h, -⟩; ipureintro; exact h) $$ Hpn
  have hG2 : OlG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have g13 : (f2 .GPR)[13]! = G0[4]! - 88 := by rw [hk2 13 (by decide), c13]
  clear hk2 hgpr h42 c4 c7 c13 hG1 hG hcfg hrip h4 hs96 h5
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 202 (by omega) hsl (a := G0[4]! - 96 - 1616) (by bv_omega) $$ Hb Hsp S0
  ihave HGl := KGl $$ HPr
  -- `cur = next`
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  xstep Hc
  xstep Hc
  xstep Hc
  have m6 : (f2 .GPR)[Functions.RSI]! = G0[7]! + 80#64 := by
    simp only [Functions.RSI]; oreg; rw [hG2.1]; try bv_omega
  have m7 : (f2 .GPR)[Functions.RDI]! = G0[7]! + 32#64 := by
    simp only [Functions.RDI]; oreg; exact hG2.2.1
  have m2 : ((f2 .GPR)[Functions.RCX]!).toNat = 12 := by
    simp only [Functions.RCX]; oreg; try rfl
  iapply (wp_movsl (a := 0x403794#64) (bs := olCode) (N := 12) (dq := .own 1) (ps := rwPerm)
    (pd := rwPerm) (src := L2) (dst := L1) hcfg hrip (by decide) m6 m7 m2 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by omega) (by omega) rfl rfl rfl) $$ Hc B2 B1
  inext
  iintro B2 B1 %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  simp only [vectorUpdate, Functions.RSI, Functions.RDI, Functions.RCX] at hg3
  have hG3 : OlG G0 (f3 .GPR) := by
    rw [hg3, hgpr]; repeat (first | assumption | refine OlG.set ?_ (by decide) _)
  have a4 : (f3 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  have a13 : (f3 .GPR)[13]! = G0[4]! - 88 := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13
  have a0 : (f3 .GPR)[0]! = BitVec.ofNat 64 i := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hi0
  replace hrip3 : f3 .RIP = 0x40382e#64 := by rw [hrip3]; rfl
  clear hg3 hgpr hrip hcfg hG2 g4 g13 hi0
  generalize hG3' : f3 .GPR = G3 at *
  ispecialize W2 $$ %(G0[7]! + 32#64) B1
  -- `next = lex(c)` (into the scratch token)
  icases HF with ⟨H13, H12, H5, H3, Ht, Hra, K⟩
  ihave ⟨Htmp, Hpad⟩ := (slots_split (b := G0[4]! - 40) 6 1 (by bv_omega)).1 $$ Ht
  ihave Htw := (slots_tokW _).1 $$ Htmp
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 236 (by omega) hsl (a := G0[4]! - 96 - 1888) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have hs96 : G3[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [a4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40383b#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f3 .GPR) := by olg
  have c4 : (f3 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f3 .GPR)[7]! = G0[4]! - 88 := by oreg; exact a13
  have c6 : (f3 .GPR)[6]! = G0[7]! := by oreg; exact hG3.1
  have c5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    oreg; simp only [gpr32]; rw [e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
    bv_omega
  have M := lex_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hsp Htw HV HW HL S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨%-, Hsp, HV, HW, %o', %ln', %tk, HL, HT⟩ S0
  subst hra1
  clear M
  have hG4 : OlG G0 (f4 .GPR) := hG1.ret hk4
  have g4 : (f4 .GPR)[4]! = G0[4]! - 88 := by rw [h44]; bv_omega
  have g13 : (f4 .GPR)[13]! = G0[4]! - 88 := by
    rw [hk4 13 (by decide)]; oreg; exact a13
  have g5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by rw [hk4 5 (by decide), c5]
  clear hk4 hgpr h44 c4 c5 c6 c7 hG1 hG3 hcfg hrip a4 a13 a0 hs96 hG3' e5
  generalize hG4' : f4 .GPR = G4 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 236 (by omega) hsl (a := G0[4]! - 96 - 1888) (by bv_omega) $$ Hb Hsp S0
  -- `line = cur.line; next = tmp`
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2, Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  have g3 : G4[3]! = G0[7]! := hG4.1
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2 Q2 P22 D2
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  xstep Hc
  xstep Hc
  xstep Hc
  have m6 : (f4 .GPR)[Functions.RSI]! = G0[4]! - 88 := by
    simp only [Functions.RSI]; oreg; exact g13
  have m7 : (f4 .GPR)[Functions.RDI]! = G0[7]! + 80#64 := by
    simp only [Functions.RDI]; oreg; rw [g3]; try bv_omega
  have m2 : ((f4 .GPR)[Functions.RCX]!).toNat = 12 := by
    simp only [Functions.RCX]; oreg; try rfl
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have hG5 : OlG G0 (f4 .GPR) := by olg
  have k4 : (f4 .GPR)[4]! = G0[4]! - 88 := by oreg; exact g4
  have k5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by oreg; exact g5
  iapply (wp_movsl (a := 0x403794#64) (bs := olCode) (N := 12) (dq := .own 1) (ps := rwPerm)
    (pd := rwPerm) (src := L3) (dst := L2) hcfg hrip (by decide) m6 m7 m2 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by omega) (by omega) rfl rfl rfl) $$ Hc B3 B2
  inext
  iintro B3 B2 %f5 %hm5
  obtain ⟨hcfg5, hrip5, hg5, -⟩ := hm5
  simp only [vectorUpdate, Functions.RSI, Functions.RDI, Functions.RCX] at hg5
  have hG6 : OlG G0 (f5 .GPR) := by
    rw [hg5]; repeat (first | assumption | refine OlG.set ?_ (by decide) _)
  have b4 : (f5 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k4
  have b5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k5
  have b0 : (f5 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k0
  replace hrip5 : f5 .RIP = 0x40384c#64 := by rw [hrip5]; rfl
  clear hg5 hgpr hrip hcfg hG4 hG5 g4 g13 g5 k0 k4 k5 m6 m7 m2 g3
  generalize hG5' : f5 .GPR = G5 at *
  ispecialize W3 $$ %(G0[7]! + 80#64) B2
  ihave Htw := tokW_close hL3 $$ B3
  ihave Hs6 := (slots_tokW _).2 $$ Htw
  ihave Ht := slots_cat 6 1 (by bv_omega) $$ Hs6 Hpad
  -- `cur_line = line`
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f5 0 = t2.line := by simp only [gpr32]; rw [hG5']; exact b0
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
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  xstep Hc
  have hG7 : OlG G0 (f5 .GPR) := by first | exact hG6 | olg
  have d4 : (f5 .GPR)[4]! = G0[4]! - 88 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact b4
  have d5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact b5
  ihave HT := cTkX_intro $$ HL T1 W3
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  rw [show (6 + 1 : Nat) = 7 from rfl]
  ihave HF : olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [H13 H12 H5 H3 Ht Hra K]
  · unfold olFr; iframe
  iapply ol_val hpr' hal hsl hn hbs hsrc hok hcfg hrip d4 hG7 d5 $$ Hc HPI HC HΦ Hsrc Hpn IH HF Lo
    HW HGl HV HP HN

end

end SafeJIT.X86.Sep
