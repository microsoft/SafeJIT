/-
`primary_postfix` (`0x402620`): the postfix loop's `.name` (`0x402715`): advance, `load_lv` the
lvalue so far, then `prop_name`, and back to the loop head with the property lvalue.
-/
import SafeJIT.X86.Sep.CompPPR

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

set_option hygiene false in
/-- A register fact one instruction later, rewriting the earlier-state reads with `hs`. -/
macro "ppqv" "[" hs:term,* "]" : tactic => `(tactic| (rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, $[$hs:term],*]); first | done | rfl | bv_decide))

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_name_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402715`: `.name`. -/
theorem ppq_dot (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402715#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = kd) :
    ⊢ ppLB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f e kd i := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  have hkd := hlv.2.1
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  -- `cur = next`
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  all_goals try qside c3
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z7
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z7
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z0
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  all_goals try qside c3
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z7
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z0
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z7
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z0
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v2 := by ppm_z z1
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z1])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by pprr h4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by pprr h4
  have m6 : (f .GPR)[6]! = G0[7]! := by pprr h3
  have m3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have m5 : (f .GPR)[5]! = Gr[5]! <<< 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]
  have m12 : (f .GPR)[12]! = Gr[12]! := by pprr rfl
  iapply (pp_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g3 : (f4 .GPR)[3]! = G0[7]! := by rw [hk4 3 (by decide), m3]
  have g5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by rw [hk4 5 (by decide), m5]
  have g12 : (f4 .GPR)[12]! = Gr[12]! := by rw [hk4 12 (by decide), m12]
  replace hrip4 : f4 .RIP = 0x402741#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m5 m12 c3 z7 z0 z1 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  -- `next = tmp`, `cur_line = cur.line`, the lvalue argument
  have q12 : gpr32 f4 12 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; rw [hG4]; exact congrArg (BitVec.setWidth 32) g12
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by rw [hG4]; exact g5
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by ppqv [q12]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2', Q2, P22, #D2⟩ := tokAtX_eq.1 $$ T1
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [c3]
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
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by first | pprr w6 | ppqv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by first | pprr w6 | ppqv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pprr k0
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by first | pprr w6 | ppqv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  have z2 : (f4 .ZMM)[2]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pprr k0
  have q6 : gpr32 f4 6 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; exact (congrArg (BitVec.setWidth 32) w6).trans (by bv_decide)
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by ppqv [q6]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pprr k0
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppqv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! <<< 32 := by pprr q5
  have w12 : (f4 .GPR)[12]! = 4#64 := by ppqv [q5]
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pprr k0
  xstep Hc
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pprr k0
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
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  have z2 : (f4 .ZMM)[2]!.extractLsb' 0 128 = x0 := by ppm_z z2
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z2])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  have z3 : (f4 .ZMM)[3]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppqv [q6, g5]
  have w12 : (f4 .GPR)[12]! = 4#64 := by pprr w12
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  -- `load_lv(c, lv)`
  have r4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pprr h44
  have r7 : (f4 .GPR)[7]! = G0[7]! := by pprr g3
  have r3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  have r12 : (f4 .GPR)[12]! = 4#64 := w12
  have r6 : (f4 .GPR)[6]!.extractLsb' 0 32 = kd ∧
      (f4 .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i := by
    rw [w6, show Gr[5]! <<< 32 = Gr[5]! <<< (32#8 &&& 63#8) by
      simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]]
    exact pp_lv h5 h12 hkd
  iapply (pp_llv (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (ls := ls) hal hn hsl (by decide) hcfg hrip r4 r7 r6.1 r6.2 hok hlv) $$ Hc HC HΦ Hpn Lo HW HV
    HPs
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hok2⟩ Lo HW HV HPs
  have g23 : (f2 .GPR)[3]! = G0[7]! := by rw [hk2 3 (by decide), r3]
  have g212 : (f2 .GPR)[12]! = 4#64 := by rw [hk2 12 (by decide), r12]
  replace hrip2 : f2 .RIP = 0x40277f#64 := by rw [hrip2]; rfl
  clear hk2 hgpr hzmm hcfg hrip r4 r7 r3 r6 r12 hG4 h44 g3 g5 g12 c3 z2 z3 z4 k0 el0
  generalize hG2 : f2 .GPR = G2 at *
  -- `prop_name(c)`
  xstep Hc
  have s4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pprr h42
  have s7 : (f2 .GPR)[7]! = G0[7]! := by pprr g23
  have s3 : (f2 .GPR)[3]! = G0[7]! := by pprr g23
  have s12 : (f2 .GPR)[12]! = 4#64 := by pprr g212
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply (pp_pn (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs hsrc
    (by decide) hcfg hrip s4 s7) $$ Hc HC HΦ Hsrc Lo HW HGl HV HT
  iintro %f3 %idx %⟨⟨hcfg3, hrip3, h43, hk3⟩, hidx, hlt⟩ #Hq Lo HW HGl HV HT
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide), s3]
  have g312 : (f3 .GPR)[12]! = 4#64 := by rw [hk3 12 (by decide), s12]
  replace hrip3 : f3 .RIP = 0x402787#64 := by rw [hrip3]; rfl
  clear hk3 hgpr hcfg hrip s4 s7 s3 s12 hG2 h42 g23 g212
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  ihave HPs : pStX G0[7]! src bs s (lvLoad e kd i) ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave #Hq4 : □ lvPN 4#32 idx $$ []
  · imodintro; iapply ppp_lvPN_prop $$ Hq
  iapply IH $$ %f3 %(lvLoad e kd i) %4#32 %idx %⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_⟩ Hq4
    HF Lo HW HGl HV HPs HN
  · pprr g33
  · pprr h43
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hG3, hidx]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g312]; decide
  · simpa [lvW] using hok2
  · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

end

end SafeJIT.X86.Sep
