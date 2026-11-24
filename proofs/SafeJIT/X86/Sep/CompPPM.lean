/-
`primary_postfix` (`0x402620`): a number literal (`0x402b03`): advance (the `double` saved at
`RSP + 8` across `lex`), `mk_number`, `emit_const`, then the join point `0x40267b`.
-/
import SafeJIT.X86.Sep.CompPPL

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

set_option hygiene false in
/-- A register from the generalized base `Gr`. -/
macro "ppm_r" h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]
     try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
     first | exact $h | bv_decide | (rw [$h:term]; bv_omega)))

set_option hygiene false in
/-- An XMM register's low 128 bits kept or just loaded. -/
macro "ppm_z" h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]; try exact $h)
  | (rw [hzmm]; exact $h))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `mk_number(d)` from the body. -/
theorem ppm_mk (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4061e0#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ ppLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ IsNum (f2 .GPR)[0]!⌝ -∗ ppLo G0 n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC Lo K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HM := rtCtx_mk $$ HR
  ihave #Ht := lx_text' $$ HC
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := mk_number_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) hcfg' hrip' rfl hpm
  rw [h4'] at M
  iapply M $$ Ht HM Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ %hv Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hv⟩ Lo
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402b03`: a number: advance, `emit_const(c, mk_number(d))`, then the join point. -/
theorem ppm_num (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402b03#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  ihave ⟨Sa, Sb⟩ := (slots_split (b := G0[4]! - 112) 1 1 (by bv_omega)).1 $$ S2
  ihave ⟨⟨%w, Sb⟩, -⟩ := slots_succ.1 $$ Sb
  rw [ptsN_eq_bytes 8 (G0[4]! - 112) w]
  -- `cur = next`, the `double` to `RSP + 8`
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc with C2 (v := v2)
  all_goals try qside h7
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  xstep Hc with C0 (v := v0)
  all_goals try qside c7
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by ppm_z z3
  xstep Hc
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by ppm_z z3
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by ppm_z z5
  xstep Hc with Sb writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals try pside c4
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  xstep Hc with C1 (v := v1)
  all_goals try qside h7
  all_goals try qside c7
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by ppm_z z3
  have z5 : (f .ZMM)[5]!.extractLsb' 0 128 = v0 := by ppm_z z5
  have z6 : (f .ZMM)[6]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by ppm_r h4
  have m6 : (f .GPR)[6]! = G0[7]! := by ppm_r h7
  have m3 : (f .GPR)[3]! = G0[7]! := by ppm_r h3
  iapply (pp_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g3 : (f4 .GPR)[3]! = G0[7]! := by rw [hk4 3 (by decide), m3]
  replace hrip4 : f4 .RIP = 0x402b31#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 c4 c7 z3 z5 z6 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  -- `next = tmp`, `cur_line = cur.line`, the `double` back
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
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
  xstep Hc with Sb (v := V)
  all_goals try (rw [bytesOf_qword] at hdat hfit)
  all_goals try sload h44
  all_goals try pside h44
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  -- `cur_line = line`
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%wl, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f4 0 = t2.line := by simp only [gpr32]; exact k0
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
  have z5 : (f4 .ZMM)[5]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z6 : (f4 .ZMM)[6]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Sb := ptsN_of_bytes $$ Sb
  ihave Sb := slots_of_ptsN $$ Sb
  ihave S2 := slots_cat (b := G0[4]! - 112) 1 1 (by bv_omega) $$ Sa Sb
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  -- `emit_const(c, mk_number(d))`
  have m4 : (f4 .GPR)[4]! = G0[4]! - 120 := by ppm_r h44
  have m3 : (f4 .GPR)[3]! = G0[7]! := by ppm_r g3
  iapply (ppm_mk (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hn hsl (by decide) hcfg hrip m4)
    $$ Hc HC Lo
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hnum⟩ Lo
  have g23 : (f2 .GPR)[3]! = G0[7]! := by rw [hk2 3 (by decide), m3]
  replace hrip2 : f2 .RIP = 0x402b63#64 := by rw [hrip2]; rfl
  clear hk2 hgpr hzmm hcfg hrip m4 m3 hG4 h44 g3
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have r4 : (f2 .GPR)[4]! = G0[4]! - 120 := by ppm_r h42
  have r7 : (f2 .GPR)[7]! = G0[7]! := by ppm_r g23
  have r3 : (f2 .GPR)[3]! = G0[7]! := by ppm_r g23
  have r6 : IsNum (f2 .GPR)[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hnum
  ihave #Hv : □ valOk (f2 .GPR)[6]! $$ []
  · imodintro; iapply num_valOk r6
  iapply (pp_ec hal hn hsl (by decide) hcfg hrip r4 r7 (e := e0)
    ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩) $$ Hc HC HΦ Hv Lo HV HW HPs
  iintro %f3 %e' %⟨⟨hcfg3, hrip3, h43, hk3⟩, hok⟩ Lo HV HW HPs
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide), r3]
  replace hrip3 : f3 .RIP = 0x402b6e#64 := by rw [hrip3]; rfl
  clear hk3 hgpr hcfg hrip r4 r7 r3 r6 hG2
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  iapply (pp_k0 hok hcfg hrip (by ppm_r g33) (by ppm_r h43)) $$ Hc IH HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
