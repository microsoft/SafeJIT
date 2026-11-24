/-
`primary_postfix` (`0x402620`): a string literal (`0x402a99`): advance, `str_value` of the
token's bytes, `emit_const`, then the join point `0x40267b`.
-/
import SafeJIT.X86.Sep.CompPPM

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

private theorem ppn_sext {L : Nat} (h : L ≤ 2 ^ 30) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 L))).toNat = L := by
  have hm : (BitVec.setWidth 32 (BitVec.ofNat 64 L)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  simp; omega

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.str_value_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `str_value(p, len)` from the body, `p` the token's (persistent) bytes. -/
theorem ppn_sv (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {sp : Addr} {sb : List Byte} {a : Addr}
    (hc : (a, 0x4062c0#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = sp) (h6 : (f .GPR)[6]!.toNat = sb.length) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ bytesQ sp .discard rwPerm sb -∗
      ppLo G0 n -∗ rtWorld -∗
      (∀ f2 p, ⌜ppRet f f2 a G0 ∧ (f2 .GPR)[0]! = objTag ||| p⌝ -∗ objAt p (.str sb) -∗
        ppLo G0 n -∗ rtWorld -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hb Lo HW K
  ihave #HR := cCtx_rt $$ HC
  have hm : 200 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 200 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := str_value_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (ps := rwPerm) (dq := .discard) (bs := sb) hcfg' hrip' rfl
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) rfl (by rw [hk' 6 (by decide)]; exact h6.symm)
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1600) (by bv_omega) $$ Hsp
  iapply M $$ HR HΦ Hsp HW Hb Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%p, %hp, Ho, -, Hsp, HW⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 200)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %p %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hp⟩ Ho Lo HW
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402a99`: a string (its bytes `sb` at R15, their length in R12): advance,
`emit_const(c, str_value(sb, len))`, then the join point. -/
theorem ppn_str (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hinv : e0.Inv opn)
    {sp : Addr} {sb : List Byte} (hsb : sb.length ≤ 2 ^ 30)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402a99#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 sb.length) (h15 : (f .GPR)[15]! = sp) :
    ⊢ □ bytesQ sp .discard rwPerm (sb ++ [0]) -∗ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #Hsb #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave #Hsb' : □ bytesQ sp .discard rwPerm sb $$ []
  · imodintro
    ihave ⟨H, -⟩ := (bytesQ_append sb [0] sp).1 $$ Hsb
    iexact H
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  -- `cur = next`
  xstep Hc with C0 (v := v0)
  all_goals try qside h7
  xstep Hc with C1 (v := v1)
  all_goals try qside h7
  xstep Hc
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc with C2 (v := v2)
  all_goals try qside h7
  all_goals try qside c7
  have z4 : (f .ZMM)[4]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h7
  all_goals try qside c7
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by ppm_r h4
  have m6 : (f .GPR)[6]! = G0[7]! := by ppm_r h7
  have m3 : (f .GPR)[3]! = G0[7]! := by ppm_r h3
  have m12 : (f .GPR)[12]! = BitVec.ofNat 64 sb.length := by ppm_r h12
  have m15 : (f .GPR)[15]! = sp := by ppm_r h15
  iapply (pp_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g3 : (f4 .GPR)[3]! = G0[7]! := by rw [hk4 3 (by decide), m3]
  have g12 : (f4 .GPR)[12]! = BitVec.ofNat 64 sb.length := by rw [hk4 12 (by decide), m12]
  have g15 : (f4 .GPR)[15]! = sp := by rw [hk4 15 (by decide), m15]
  replace hrip4 : f4 .RIP = 0x402ac1#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m12 m15 c7 z3 z4 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  -- `line = cur.line`, the arguments, `next = tmp`, `cur_line = line`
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
  have e1 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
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
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have z3 : (f4 .ZMM)[3]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  -- `emit_const(c, str_value(sb, len))`
  have m4 : (f4 .GPR)[4]! = G0[4]! - 120 := by ppm_r h44
  have m3 : (f4 .GPR)[3]! = G0[7]! := by ppm_r g3
  have m7 : (f4 .GPR)[7]! = sp := by ppm_r g15
  have m6 : (f4 .GPR)[6]!.toNat = sb.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32]; rw [e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g12]; exact ppn_sext hsb
  iapply (ppn_sv (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl (by decide) hcfg hrip
    m4 m7 m6) $$ Hc HC HΦ Hsb' Lo HW
  iintro %f2 %p %⟨⟨hcfg2, hrip2, h42, hk2⟩, hp⟩ Ho Lo HW
  have g23 : (f2 .GPR)[3]! = G0[7]! := by rw [hk2 3 (by decide), m3]
  replace hrip2 : f2 .RIP = 0x402af3#64 := by rw [hrip2]; rfl
  clear hk2 hgpr hzmm hcfg hrip m4 m3 m6 m7 hG4 h44 g3 e1 k0 el0 g12 g15
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  have r4 : (f2 .GPR)[4]! = G0[4]! - 120 := by ppm_r h42
  have r7 : (f2 .GPR)[7]! = G0[7]! := by ppm_r g23
  have r3 : (f2 .GPR)[3]! = G0[7]! := by ppm_r g23
  have r6 : (f2 .GPR)[6]! = objTag ||| p := by ppm_r hp
  ihave #Hv : □ valOk (f2 .GPR)[6]! $$ [Ho]
  · rw [r6]; icases Ho with #Ho; imodintro; iapply objAt_valOk $$ Ho
  iapply (pp_ec hal hn hsl (by decide) hcfg hrip r4 r7 (e := e0)
    ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩) $$ Hc HC HΦ Hv Lo HV HW HPs
  iintro %f3 %e' %⟨⟨hcfg3, hrip3, h43, hk3⟩, hok⟩ Lo HV HW HPs
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide), r3]
  replace hrip3 : f3 .RIP = 0x402afe#64 := by rw [hrip3]; rfl
  clear hk3 hgpr hcfg hrip r4 r7 r3 r6 hG2
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  iapply (pp_k0 hok hcfg hrip (by ppm_r g33) (by ppm_r h43)) $$ Hc IH HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
