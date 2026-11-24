/-
`primary_postfix` (`0x402620`): the postfix loop's call `(args)` (`0x402790`): advance,
`load_lv` the callee, and the argument loop.
-/
import SafeJIT.X86.Sep.CompPPV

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
macro "ppwv" "[" hs:term,* "]" : tactic => `(tactic| (rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, $[$hs:term],*]); first | done | rfl | bv_decide))

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402790`: a call `(args)`. -/
theorem ppw_call (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402790#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = kd) :
    ⊢ ppLB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f e kd i := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave #HCL := ppv_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e0) (opn := opn) (ls := ls)
    (n := n) (G0 := G0) hal hn hsl hbs hsrc hlv.1 $$ HP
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
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z0
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  all_goals try qside c3
  have z0 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z0
  have z7 : (f .ZMM)[7]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z7])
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
  replace hrip4 : f4 .RIP = 0x4027b8#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m5 m12 c3 z0 z7 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  -- `next = tmp`, `cur_line = cur.line`, the lvalue argument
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
  have q12 : gpr32 f4 12 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact congrArg (BitVec.setWidth 32) g12
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr g5
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by ppwv [q12]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have q6 : gpr32 f4 6 = Gr[12]!.setWidth 32 := by
    simp only [gpr32]; exact (congrArg (BitVec.setWidth 32) w6).trans (by bv_decide)
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by ppwv [q6]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by ppwv [q5]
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
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have q5 : (f4 .GPR)[5]! = Gr[5]! := by pprr q5
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have w0 : (f4 .GPR)[0]! = Gr[5]! := by ppwv [q5]
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have w0 : (f4 .GPR)[0]! = Gr[5]! := by pprr w0
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have w0 : (f4 .GPR)[0]! = Gr[5]! := by pprr w0
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  have w6 : (f4 .GPR)[6]! = (Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have w0 : (f4 .GPR)[0]! = Gr[5]! <<< 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, w0, g5]
    simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]
  xstep Hc
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by ppwv [w6, w0, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x1 := by ppm_z z7
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  have w6 : (f4 .GPR)[6]! = ((Gr[12]!.setWidth 32 &&& 7#32).setWidth 64 ||| Gr[5]! <<< 32) := by first | pprr w6 | ppwv [q6, g5]
  have w12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := by pprr w12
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
  have r5 : (f4 .GPR)[5]! = Gr[5]! := by pprr g5
  have r12 : (f4 .GPR)[12]!.setWidth 32 = 0#32 := w12
  have r6 : (f4 .GPR)[6]!.extractLsb' 0 32 = kd ∧
      (f4 .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i := by
    rw [w6, show Gr[5]! <<< 32 = Gr[5]! <<< (32#8 &&& 63#8) by
      simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]]
    exact pp_lv h5 h12 hkd
  iapply (pp_llv (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (ls := ls) hal hn hsl (by decide) hcfg hrip r4 r7 r6.1 r6.2 hok hlv) $$ Hc HC HΦ Hpn Lo HW HV
    HPs
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hok2⟩ Lo HW HV HPs
  replace hrip2 : f2 .RIP = 0x4027fa#64 := by rw [hrip2]; rfl
  iapply HCL $$ %f2 %(lvLoad e kd i) %0 %⟨hcfg2, hrip2, ?_, h42, ?_, ?_, by simpa using hok2⟩ HF Lo
    HW HGl HV HPs HN
  · rw [hk2 3 (by decide), r3]
  · rw [hk2 5 (by decide), r5]; exact h5
  · rw [hk2 12 (by decide)]; exact r12

end

end SafeJIT.X86.Sep
