/-
`parse_prec_inner` (`0x402e50`): after the operand (`0x402edf`): an lvalue starts the assignment
scan, anything else goes to the operator loop; and the postfix `++`/`--` (`0x40367f`).
-/
import SafeJIT.X86.Sep.CompPKS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pkp_lo32 (z : BitVec 512) (v : BitVec 64) :
    (setXmm z (v.setWidth 128)).extractLsb' 0 32 = v.extractLsb' 0 32 := by
  unfold setXmm; bv_decide

theorem pkp_adr1 (a : Addr) (q : Nat) :
    a + BitVec.ofNat 64 q + 1#64 = a + BitVec.ofNat 64 (q + 1) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem pkp_aw0 : pkAW 0 = 0x418212#64 := by decide

theorem pkp_eq0 {x y : BitVec 32} (h : ¬BitVec.ofBool (x - y == 0) = 0#1) : x = y := by
  revert h; bv_decide

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The body with the operand's lvalue `w` (kind `kd`, index `i`) saved at `RSP`. -/
abbrev pkpB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (kd : BitVec 32) (i : Nat) (w : BitVec 64) (f : Regs) : IP :=
  iprop(□ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗ □ lvPN kd i -∗
    pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.increment_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402edf`: save the lvalue's kind at `RSP + 12`; a non-lvalue goes to the operator loop, an
lvalue to the assignment scan. -/
theorem pkp_kd (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402edf#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkpB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Sw, Sl, Fra, Fk⟩
  ihave ⟨⟨%u, Su⟩, Sl⟩ := slots_succ.1 $$ Sl
  ihave ⟨⟨%u1, Su⟩, ⟨%u2, Sk⟩⟩ := lx_split8 $$ Su
  rw [show G0[4]! - (112 : Addr) + (4 : Addr) = G0[4]! - 108 by bv_omega,
    show G0[4]! - (112 : Addr) + (8 : Addr) = G0[4]! - 104 by bv_omega]
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sw (v := w)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [h4] <;> bv_omega))
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload h4)
  ihave Sw := ptsN_of_bytes $$ Sw
  have z0 : (f .ZMM)[0]!.extractLsb' 0 32 = kd := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self, pkp_lo32]; exact hw.1
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have a0 : (f .GPR)[0]!.setWidth 32 = kd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, pkp_lo32]
    rw [← hw.1]; bv_decide
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr c5
  have z0 : (f .ZMM)[0]!.extractLsb' 0 32 = kd := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self, pkp_lo32]; exact hw.1
  clear hgpr hzmm
  generalize hG1' : f .GPR = G1' at *
  rw [ptsN_eq_bytes 4 (G0[4]! - 108)]
  xstep Hc with Sk writes (bytesOf 4 kd)
  all_goals try (rw [z0])
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) (by rw [d4]; bv_omega)
  all_goals try exact writable_at (hdat.writable4 hfit rfl) (by rw [d4]; bv_omega)
  all_goals try exact readable_at (hdat.readable4 hfit rfl) (by rw [d4]; bv_omega)
  all_goals try exact writes_store_at _ (by rw [d4]; bv_omega) (by simp)
  all_goals try exact holds_store_at hdat (by simp) (by decide) _ (by rw [d4]; bv_omega)
  ihave Sk := ptsN_of_bytes $$ Sk
  ihave HF : pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$
      [F15 F14 F13 F12 F5 F3 Sw Su Sk Sl Fra Fk]
  · unfold pkFA; rw [hw.1]; iframe; try (iexists u1; iexact Su)
  have e0' : gpr32 f 0 = kd := by simp only [gpr32]; pkgr a0
  have g4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr d4
  have g5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    rw [e0'] at hc
    have hk : kd = 0#32 := by revert hc; bv_decide
    have hok1 : ExprOk e0 e opn 1 := by
      have : lvW kd = 1 := by subst hk; decide
      rw [this] at hok; exact hok
    ihave HF := pkk_fa $$ HF
    ihave HF := pkk_fl $$ HF
    iapply IH $$ %f %e %⟨hcfg, hrip, by pkgr g5, by pkgr g4, hok1⟩ HF Lo HW HGl HV HPs HN
  rename_i hc
  rw [e0'] at hc
  have k0 : kd ≠ 0#32 := by intro hk; subst hk; revert hc; bv_decide
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr g4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr g5
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (pks_all hpr' hal hn hsl hbs hsrc hok hlv k0 hw 11 0 (by omega) f hcfg hrip
    (by pkgr c4) (by pkgr c5) (by pkgr rfl) (by rw [pkp_aw0]; pkgr rfl)
    (Or.inl (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)))
    $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4036a9`: postfix `++`/`--` (`b = 1` for `++`): advance, then `increment(c, lv, b, 0)`. -/
theorem pkp_adv (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {kd : BitVec 32}
    {i b : Nat} {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i) (hb : b ≤ 1)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4036a9#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 b) :
    ⊢ pkpB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hGd : f .GPR = Gd at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Sw, Sl, Fra, Fk⟩
  ihave ⟨Su, Sl⟩ := (slots_split (b := G0[4]! - 104) 1 7 (by bv_omega)).1 $$ Sl
  ihave ⟨S6, S1⟩ := (slots_split (b := G0[4]! - 56) 6 1 (by bv_omega)).1 $$ Sl
  xstep Hc with C0 (v := v0)
  all_goals try qside h5
  have z1 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  xstep Hc with C1 (v := v1)
  all_goals try qside h5
  all_goals try qside c5
  have z1 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have z1 : (f .ZMM)[7]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z2
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z1])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h5
  all_goals try qside c5
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have z2 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z2
  xstep Hc with C2 (v := v2)
  all_goals try qside h5
  all_goals try qside c5
  have z2 : (f .ZMM)[0]!.extractLsb' 0 128 = v1 := by ppm_z z2
  have z3 : (f .ZMM)[7]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [z2])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h5
  all_goals try qside c5
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [z3])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h5
  all_goals try qside c5
  have m4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have m7 : (f .GPR)[7]! = G0[4]! - 104 := by pkgr h4
  have m6 : (f .GPR)[6]! = G0[7]! := by pkgr h5
  have m5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have m13 : (f .GPR)[13]! = Gd[13]! := by pkgr rfl
  iapply (pk_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide), m5]
  have g13 : (f4 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 b := by
    rw [hk4 13 (by decide), m13]; exact h13
  replace hrip4 : f4 .RIP = 0x4036d1#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m5 m13 c5 z1 z2 z3
  ihave T1 := adv_tok $$ D0 D1 D2 W2
  ihave ⟨%x0, %x1, %x2, E0, E1, E2, W3⟩ := adv_tok_open $$ HT
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with E0 (v := x0)
  all_goals try qside h44
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by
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
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr h44
  have c13 : (f4 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 b := by pkgr g13
  clear hgpr
  generalize hG5 : f4 .GPR = G5 at *
  xstep Hc
  have r1 : (f4 .GPR)[1]!.setWidth 8 = 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pkgr k0'
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have c13 : (f4 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 b := by pkgr c13
  clear hgpr
  generalize hG6 : f4 .GPR = G6 at *
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sw (v := w)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [c4] <;> bv_omega))
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload c4)
  ihave Sw := ptsN_of_bytes $$ Sw
  have r6 : (f4 .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have r1 : (f4 .GPR)[1]!.setWidth 8 = 0#8 := by pkgr r1
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pkgr k0'
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have c13 : (f4 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 b := by pkgr c13
  clear hgpr
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc
  have r2 : (f4 .GPR)[2]!.setWidth 8 = BitVec.ofNat 8 b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [← c13]; simp only [gpr32, hG7]; bv_decide
  have r6 : (f4 .GPR)[6]! = w := by pkgr r6
  have r1 : (f4 .GPR)[1]!.setWidth 8 = 0#8 := by pkgr r1
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pkgr k0'
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  clear hgpr
  generalize hG8 : f4 .GPR = G8 at *
  xstep Hc
  have r7 : (f4 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact c5
  have r2 : (f4 .GPR)[2]!.setWidth 8 = BitVec.ofNat 8 b := by pkgr r2
  have r6 : (f4 .GPR)[6]! = w := by pkgr r6
  have r1 : (f4 .GPR)[1]!.setWidth 8 = 0#8 := by pkgr r1
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by pkgr k0'
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x0 := by ppm_z z0
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  clear hgpr
  generalize hG9 : f4 .GPR = G9 at *
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside c5
  xstep Hc with E1 (v := x1)
  all_goals try qside c4
  have z7 : (f4 .ZMM)[7]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%wl, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f4 0 = t2.line := by simp only [gpr32]; pkgr k0'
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
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside c5
  xstep Hc with E2 (v := x2)
  all_goals try qside c4
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr c5
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside c5
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  iapply (pk_incr (E := E) (Φ := Φ) (pre := false) hal hn hsl (by decide) hcfg hrip
    (by pkgr c4) (by pkgr r7) (by rw [show (f4 .GPR)[6]! = w by pkgr r6]; exact hw.1)
    (by rw [show (f4 .GPR)[6]! = w by pkgr r6]; exact hw.2) hb (by pkgr r2) (by pkgr r1) hok hlv)
    $$ Hc HC HΦ Hpn Lo HW HV HPs
  iintro %f2 %⟨⟨hcfg2, hrip2, h24, hk2⟩, hok2⟩ Lo HW HV HPs
  have g25 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; pkgr c5
  ihave Sl := slots_cat (b := G0[4]! - 56) 6 1 (by bv_omega) $$ S6 S1
  ihave Sl := slots_cat (b := G0[4]! - 104) 1 7 (by bv_omega) $$ Su Sl
  rw [show (1 + 7 : Nat) = 8 from rfl]
  ihave HF : pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$
      [F15 F14 F13 F12 F5 F3 Sw Sl Fra Fk]
  · unfold pkFL; iframe
  ihave HF := pkk_fl $$ HF
  simp only [BitVec.reduceAdd] at hrip2
  iapply (pk_back hok2 (a := _) (by simp [pkBack]) hcfg2 hrip2 g25 h24)
    $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403738`: the token (at `RAX`) is `--` (else on at `0x402edf`). -/
theorem pkp_m (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {off : Nat} (hoff : off + 1 ≤ bs.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403738#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 off) :
    ⊢ pkpB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkp_kd hpr' hal hn hsl hbs hsrc hok hlv hw hcfg hrip (by pkgr h4) (by pkgr h5))
      $$ HP Hpn HF Lo HW HGl HV HPs HN
  have r0 : (f .GPR)[0]! = src + BitVec.ofNat 64 off := by pkgr h0
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (off + 1) 0)
  all_goals try (rw [r0, pkp_adr1])
  all_goals try exact (huser (off + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (i := off + 1) (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (n := 1) (off := off + 1) (by simp; omega)
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr d4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hz
    have r13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      revert hz; (try simp only [gpr32]); generalize G2[13]! = y; bv_decide
    iapply (pkp_adv hal hn hsl hbs hok hlv hw (by omega : 0 ≤ 1) hcfg hrip (by pkgr d4)
      (by pkgr d5) r13) $$ HP Hpn HF Lo HW HGl HV HPs HN
  xstep Hc
  iapply (pkp_kd hpr' hal hn hsl hbs hsrc hok hlv hw hcfg hrip (by pkgr d4) (by pkgr d5))
    $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403699`: the token (at `RAX`) starts with `+`: `++` (else on at `0x403738`). -/
theorem pkp_pl (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {off : Nat} (hoff : off + 1 ≤ bs.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403699#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 off) :
    ⊢ pkpB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (off + 1) 0)
  all_goals try (rw [h0, pkp_adr1])
  all_goals try exact (huser (off + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (i := off + 1) (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (n := 1) (off := off + 1) (by simp; omega)
  xstep Hc
  have r13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    first | rfl | decide | bv_decide
  have r0 : (f .GPR)[0]! = src + BitVec.ofNat 64 off := by pkgr h0
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  split at hrip
  · iapply (pkp_m hpr' hal hn hsl hbs hsrc hok hlv hw hoff hcfg hrip (by pkgr d4) (by pkgr d5)
      (by pkgr r0)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  iapply (pkp_adv hal hn hsl hbs hok hlv hw (by omega : 1 ≤ 1) hcfg hrip (by pkgr d4)
    (by pkgr d5) (by pkgr r13)) $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40367f`: a postfix `++`/`--` token (length 2, `++` or `--`), else on at `0x402edf`. -/
theorem pkp_post (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40367f#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkpB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [h5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave N1 := ptsN_of_bytes $$ N1
  rw [← q48]
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  xstep Hc
  split at hrip
  · ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (pkp_kd hpr' hal hn hsl hbs hsrc hok hlv hw hcfg hrip (by pkgr c4) (by pkgr c5))
      $$ HP Hpn HF Lo HW HGl HV HPs HN
  rename_i hc
  have hl2 : t1.len = 2 := by
    have := pkp_eq0 hc
    have h3 : t1.len < 2 ^ 32 := by omega
    have := congrArg BitVec.toNat this
    simp at this; omega
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr c5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [d5]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  ihave X1 := ptsN_of_bytes $$ X1
  rw [← q40]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have r0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr d4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try (rw [r0])
  all_goals try exact (huser t1.off (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  have r0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by pkgr r0
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr d4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr d5
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkp_m hpr' hal hn hsl hbs hsrc hok hlv hw (off := t1.off) (by omega) hcfg hrip
      (by pkgr d4) (by pkgr d5) (by pkgr r0)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  iapply (pkp_pl hpr' hal hn hsl hbs hsrc hok hlv hw (off := t1.off) (by omega) hcfg hrip
    (by pkgr d4) (by pkgr d5) (by pkgr r0)) $$ HP Hpn HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
