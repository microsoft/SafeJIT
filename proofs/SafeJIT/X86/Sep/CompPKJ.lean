/-
`parse_prec_inner` (`0x402e50`): after `accept("-")` (`0x403114`): a number token is a negative
literal (`0x403601`: advance, `emit_const(c, mk_number(-d))`), otherwise unary minus.
-/
import SafeJIT.X86.Sep.CompPKI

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

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt]

theorem pkj_lo64 (z : BitVec 512) (v : BitVec 64) :
    (setXmm z (v.setWidth 128)).extractLsb' 0 64 = v := by
  unfold setXmm; bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403601`: `-` before a number: advance, `emit_const(c, mk_number(-d))`, then the loop. -/
theorem pkj_neg (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403601#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #Hm := pk_sign $$ HR
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  -- `xmm0 = cur.num`
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have q56 : G0[7]! + 32#64 + 24#64 = G0[7]! + 56#64 := by bv_omega
  rw [q56, ptsN_eq_bytes 8 (G0[7]! + 56#64)]
  xstep Hc with M1 (v := t1.num)
  all_goals try rw [h5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (rw [bytesOf_qword] at hdat hfit)
  all_goals try (exact hdat.load8 hfit)
  all_goals try (exact hdat.readable8 hfit rfl)
  ihave M1 := ptsN_of_bytes $$ M1
  rw [← q56]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  ihave ⟨Sa, Sb⟩ := (slots_split (b := G0[4]! - 112) 1 1 (by bv_omega)).1 $$ S2
  ihave ⟨⟨%w, Sa⟩, -⟩ := slots_succ.1 $$ Sa
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with C1 (v := v1)
  all_goals try qside c5
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr c5
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v1 := by ppm_z z7
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = t1.num := ⟨_, rfl⟩
  xstep Hc with Sa writes (bytesOf 8 V)
  all_goals try (rw [pkj_lo64, ← hV])
  all_goals try pside d4
  all_goals try (pside)
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v1 := by ppm_z z7
  xstep Hc with C0 (v := v0)
  all_goals try qside d5
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v1 := by ppm_z z7
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside d5
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside d5
  xstep Hc with C2 (v := v2)
  all_goals try qside d5
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside d5
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by pkgr c4
  have m6 : (f .GPR)[6]! = G0[7]! := by pkgr c5
  have m5 : (f .GPR)[5]! = G0[7]! := by pkgr c5
  iapply (pk_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide), m5]
  replace hrip4 : f4 .RIP = 0x403633#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m5 c4 c5 d4 d5 z0 z7 hG1
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2', Q2, P22, #D2⟩ := tokAtX_eq.1 $$ T1
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2' Q2 P22 D2
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x0 := by ppm_z z7
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pkgr k0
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
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x1 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr h44
  xstep Hc with Sa (v := V)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [c4] <;> bv_omega))
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [h44] <;> bv_omega))
  all_goals try (rw [bytesOf_qword] at hdat hfit)
  all_goals try sload c4
  all_goals try sload h44
  all_goals try pside c4
  xstep Hc with Hm (v := 0x8000000000000000#128)
  all_goals try (simpa using hdat.readable hfit hpm (n := 16) (off := 0) (by simp))
  all_goals try (exact hdat.loadW hfit)
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x2 := by ppm_z z7
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Sa := ptsN_of_bytes $$ Sa
  ihave Sa := slots_of_ptsN $$ Sa
  ihave S2 := slots_cat (b := G0[4]! - 112) 1 1 (by bv_omega) $$ Sa Sb
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold pkFr; iframe
  have m4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr h44
  have m5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  iapply (pk_mk (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hn hsl (by decide) hcfg hrip m4)
    $$ Hc HC Lo
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hnum⟩ Lo
  have g25 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), m5]
  replace hrip2 : f2 .RIP = 0x40366c#64 := by rw [hrip2]; rfl
  clear hk2 hgpr hzmm hcfg hrip m4 m5 hG4 h44 g5 c4 c5
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have r4 : (f2 .GPR)[4]! = G0[4]! - 120 := by ppm_r h42
  have r7 : (f2 .GPR)[7]! = G0[7]! := by ppm_r g25
  have r5 : (f2 .GPR)[5]! = G0[7]! := by ppm_r g25
  have r6 : IsNum (f2 .GPR)[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hnum
  ihave #Hv : □ valOk (f2 .GPR)[6]! $$ []
  · imodintro; iapply num_valOk r6
  iapply (pk_ec hal hn hsl (by decide) hcfg hrip r4 r7 (e := e0)
    ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩) $$ Hc HC HΦ Hv Lo HV HW HPs
  iintro %f3 %e' %⟨⟨hcfg3, hrip3, h43, hk3⟩, hok⟩ Lo HV HW HPs
  have g35 : (f3 .GPR)[5]! = G0[7]! := by rw [hk3 5 (by decide), r5]
  replace hrip3 : f3 .RIP = 0x403677#64 := by rw [hrip3]; rfl
  iapply (pk_back hok (a := _) (by simp [pkBack]) hcfg3 hrip3 g35 h43)
    $$ HP HF Lo HW HGl HV HPs HN

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x403114`: after `-`: a number is a negative literal, otherwise unary minus. -/
theorem pkj_minus (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403114#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  xstep Hc
  split at hrip
  · iapply (pkj_neg hal hn hsl hbs hinv hcfg hrip (by pkgr c4) (by pkgr c5))
      $$ HP HF Lo HW HGl HV HPs HN
  · iapply (pki_un hal hn hsl hbs hsrc hinv (a := _) (op := 27)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hcfg hrip (by pkgr c4) (by pkgr c5))
      $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
