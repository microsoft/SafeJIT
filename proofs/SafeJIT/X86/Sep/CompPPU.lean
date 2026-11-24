/-
`primary_postfix` (`0x402620`): the call's end (`0x402876`): advance over `)`, at most 255
arguments, emit `CALL m` and back to the loop head with a value (`kd = 0`).
-/
import SafeJIT.X86.Sep.CompPPT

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

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402876`: `)`: advance, `CALL m`, and the loop head with the result value. -/
theorem ppu_close (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {i m : Nat}
    (hok : ExprOk e0 e opn (1 + m)) (hi : i < 2 ^ 16)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402876#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  have ⟨hm3, hme⟩ := ppf_m_le hok
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  all_goals try qside c3
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by ppm_z z5
  have z6 : (f .ZMM)[6]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by ppm_z z5
  have z6 : (f .ZMM)[6]!.extractLsb' 0 128 = v1 := by ppm_z z6
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z6 : (f .ZMM)[6]!.extractLsb' 0 128 = v1 := by ppm_z z6
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  all_goals try qside c3
  have z6 : (f .ZMM)[6]!.extractLsb' 0 128 = v1 := by ppm_z z6
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by pprr h4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by pprr h4
  have m6 : (f .GPR)[6]! = G0[7]! := by pprr h3
  have m3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have m5 : (f .GPR)[5]! = Gr[5]! := by pprr rfl
  have m12 : (f .GPR)[12]! = Gr[12]! := by pprr rfl
  iapply (pp_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g3 : (f4 .GPR)[3]! = G0[7]! := by rw [hk4 3 (by decide), m3]
  have g5 : (f4 .GPR)[5]! = Gr[5]! := by rw [hk4 5 (by decide), m5]
  have g12 : (f4 .GPR)[12]! = Gr[12]! := by rw [hk4 12 (by decide), m12]
  replace hrip4 : f4 .RIP = 0x40289e#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m5 m12 c3 z5 z6 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have z6 : (f4 .ZMM)[6]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2', Q2, P22, #D2⟩ := tokAtX_eq.1 $$ T1
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2' Q2 P22 D2
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have z6 : (f4 .ZMM)[6]!.extractLsb' 0 128 = x0 := by ppm_z z6
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%wl, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f4 0 = t2.line := by simp only [gpr32]; pprr k0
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
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x1 := by ppm_z z7
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  -- at most 255 arguments
  have b12 : G4[12]!.setWidth 32 = BitVec.ofNat 32 m := by rw [g12]; exact h12
  have b5 : G4[5]!.setWidth 32 = BitVec.ofNat 32 i := by rw [g5]; exact h5
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pprr h44
  have c12 : (f4 .GPR)[12]! = G4[12]! := by pprr rfl
  have c5 : (f4 .GPR)[5]! = G4[5]! := by pprr rfl
  clear hgpr hzmm z0 z6 z7 k0 el0
  generalize hG5 : f4 .GPR = G5 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s1, c12, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, Functions.RAX] at hz
  · -- "too many arguments"
    xstep Hc
    xstep Hc
    iapply (pp_err_lit (w := cMsg "too many arguments") hn hal hsl (a := 0x402d02#64)
      (by decide) hcfg hrip (by pprr c4) (by oreg; exact pp_many) (by decide) (by decide))
      $$ Hc HC HΦ Lo HV HW
  have hm255 : m ≤ 255 := by
    simp (disch := decide) only [hG5, c12, b12] at hz
    exact ppt_le (by omega) hz
  have d3 : (f4 .GPR)[3]! = G0[7]! := by pprr c3
  have d4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pprr c4
  have d12 : (f4 .GPR)[12]! = G4[12]! := by pprr c12
  have d5 : (f4 .GPR)[5]! = G4[5]! := by pprr c5
  clear hgpr s1 hz
  generalize hG6 : f4 .GPR = G6 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have e2 : (f4 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (m + 1) := by
    simp (disch := decide) only [hgpr, s3, s2, s1, gpr32, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, d12]
    rw [← ppt_inc b12]; bv_decide
  have e1 : (f4 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 1 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl
  have e6 : (f4 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 36 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rfl
  have e7 : (f4 .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; exact d3
  have e4 : (f4 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact d4
  iapply (pp_eoe (s := s) (e := e) (op := 36) (pops := m + 1) (pushes := 1) hal hn hsl
    (a := 0x4028e4#64) (by decide) hcfg hrip e4 e7 e6 e2 e1 (by decide) (by omega) (by decide))
    $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ Lo HV HW Hfs HE
  have k3 : ∀ j ∈ calleeSaved, (f3 .GPR)[j]! = G6[j]! := by
    intro j hj; rw [hk3 j hj]; simp only [hgpr, s3, s2, s1]; repeat rw [ppcs_set hj (by decide)]
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [k3 3 (by decide), d3]
  have g312 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by
    rw [k3 12 (by decide), d12]; exact b12
  have g35 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [k3 5 (by decide), d5]; exact b5
  clear hk3 e1 e2 e4 e6 e7 s1 s2 s3 hrip hcfg k3
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g33])
  all_goals try mside
  have s1 := hgpr
  have pu12 : gpr32 f3 12 = BitVec.ofNat 32 m := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact g312
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have b0 : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 m := by
    simp (disch := decide) only [hgpr, s2, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    rw [pu12]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]
  have c7 : (f3 .GPR)[7]! = s := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := pp_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := e.emitOpEffect 36 (m + 1) 1) hal hn hsl (a := 0x4028f6#64) (by decide) hcfg hrip
    (by simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h43)
  rw [c7, b0] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Lo HV HW HE
  have g53 : (f5 .GPR)[3]! = G0[7]! := by
    rw [hk5 3 (by decide)]; simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    exact g33
  have g55 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hk5 5 (by decide)]; simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    exact g35
  have g512 : (f5 .GPR)[12]!.setWidth 32 = 0#32 := by
    rw [hk5 12 (by decide)]
    simp (disch := decide) only [hgpr, s2, s1, gpr32, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  rw [show ((e.emitOpEffect 36 (m + 1) 1).emitByte (BitVec.ofNat 8 m)) =
    e.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m] from rfl]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok2 := oins_ok (op := 36) (po := m + 1) (pu := 1) (args := [BitVec.ofNat 8 m]) hok
    (by decide) (by decide) rfl (ppp_eff_call ⟨m, by omega⟩) (by omega) hb2.2 hb2.1 (by onop)
    (by onop) (by onop)
  have ok3 : ExprOk e0 (e.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) opn (lvW 0#32) := by
    rw [show lvW 0#32 = 1 + m - (m + 1) + 1 by simp [lvW]; try omega]; exact ok2
  clear hrip hcfg
  have hcfg := hcfg5
  have hrip := hrip5
  simp only [BitVec.reduceAdd] at hrip
  clear hrip5 hcfg5
  xstep Hc
  ihave #Hq : □ lvPN 0#32 i $$ []
  · imodintro; iapply ppp_lvPN_ne (by decide)
  unfold lvCs
  icases Hcs with ⟨%cs, %hcs, Hcs⟩
  ihave HPs : pStX G0[7]! src bs s (e.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) ls $$
    [HT Hfs HE Hcs Hlc]
  · unfold pStX lvCs
    rw [emitIns_nc, emitIns_ni, emitIns_nl]
    iframe HT Hfs HE Hlc
    iexists _
    iframe Hcs
    ipureintro; exact hcs
  iapply IH $$ %f5 %(e.emitIns 36 (m + 1) 1 [BitVec.ofNat 8 m]) %0#32 %i %⟨hcfg, hrip, ?_, ?_, ?_, ?_, ok3, ?_⟩ Hq HF Lo HW HGl HV HPs HN
  · ppk g53
  · ppk h45
  · ppk g55
  · ppk g512
  · exact ⟨hi, Or.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end

end SafeJIT.X86.Sep
