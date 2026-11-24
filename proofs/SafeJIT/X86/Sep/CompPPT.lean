/-
`primary_postfix` (`0x402620`): the call's argument loop: the invariant `ppCL` at the loop head
`0x4027fa`, and the advance over `,` (`0x40291d`) back to it.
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

theorem ppt_inc {x : BitVec 64} {m : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 m) :
    (x + 1#64).setWidth 32 = BitVec.ofNat 32 (m + 1) := by
  have k : BitVec.ofNat 32 (m + 1) = BitVec.ofNat 32 m + 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
  rw [k, ← h]; bv_decide

theorem ppt_sw8 {m : Nat} (x : BitVec 64) (h : x.setWidth 32 = BitVec.ofNat 32 m) :
    BitVec.ofNat 8 m = (x.setWidth 32).setWidth 8 := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

theorem ppt_le {m : Nat} (hm : m ≤ 30000)
    (h : ¬(BitVec.ofBool (BitVec.ofNat 32 m - 255#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 m - 255#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 m).ssubOverflow 255#32))) : m ≤ 255 := by
  have h1 : BitVec.ofNat 32 m ≤ 30000#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show m ≤ 30000; omega
  have h2 : BitVec.ofNat 32 m ≤ 255#32 := by
    generalize BitVec.ofNat 32 m = x at h h1; revert h h1; bv_decide
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2; exact h2

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The argument loop head `0x4027fa`, with `m` arguments so far (R12D) after the callee (the
lvalue index `i` stays in EBP). -/
abbrev ppCL (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) (i : Nat) : IP :=
  iprop(∀ (f : Regs) (e : Em) (m : Nat), ⌜Cfg f ∧ f .RIP = 0x4027fa#64 ∧
      (f .GPR)[3]! = G0[7]! ∧ (f .GPR)[4]! = G0[4]! - 120 ∧
      (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i ∧
      (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m ∧ ExprOk e0 e opn (1 + m)⌝ -∗
    ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40291d`: `,`: advance, and the loop head. -/
theorem ppt_comma (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {i m : Nat}
    (hok : ExprOk e0 e opn (1 + m))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40291d#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      □ ppCL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 i -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP #HL HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  xstep Hc with C0 (v := v0)
  all_goals try qside h3
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  xstep Hc with C1 (v := v1)
  all_goals try qside h3
  all_goals try qside c3
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have c3 : (f .GPR)[3]! = G0[7]! := by pprr h3
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by ppm_z z2
  xstep Hc with C2 (v := v2)
  all_goals try qside h3
  all_goals try qside c3
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by ppm_z z2
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z1])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z2])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h3
  all_goals try qside c3
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z3])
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
  replace hrip4 : f4 .RIP = 0x402945#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m5 m12 c3 z1 z2 z3 hG
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x0 := by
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
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x0 := by ppm_z z4
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have z5 : (f4 .ZMM)[5]!.extractLsb' 0 128 = x1 := by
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
  have z5 : (f4 .ZMM)[5]!.extractLsb' 0 128 = x1 := by ppm_z z5
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g3
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z6 : (f4 .ZMM)[6]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g3
  all_goals try qside c3
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  xstep Hc
  iapply HL $$ %f4 %e %m %⟨hcfg, hrip, ?_, ?_, ?_, ?_, hok⟩ HF Lo HW HGl HV HPs HN
  · pprr g3
  · pprr h44
  · pprr (show G4[5]!.setWidth 32 = BitVec.ofNat 32 i by rw [g5]; exact h5)
  · pprr (show G4[12]!.setWidth 32 = BitVec.ofNat 32 m by rw [g12]; exact h12)

end

end SafeJIT.X86.Sep
