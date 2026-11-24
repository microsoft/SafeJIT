/-
`parse_prec_inner` (`0x402e50`): the operator loop's binary operator match: the precedence check,
the advance and the dispatch (`0x4031df`).
-/
import SafeJIT.X86.Sep.CompPKT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pkg_c2 : ∀ p ≤ 12, ¬BitVec.ofBool (BitVec.ofNat 32 p - 2#32 == 0) = 1#1 → p ≠ 2 := by
  decide

theorem pkg_c34 : ∀ p ≤ 12, (BitVec.ofBool ((BitVec.ofNat 32 p - 3#32).usubOverflow 1#32) = 1#1 ∨
    BitVec.ofBool (BitVec.ofNat 32 p - 3#32 - 1#32 == 0) = 1#1) → p = 3 ∨ p = 4 := by
  decide

theorem pkg_n34 : ∀ p ≤ 12, ¬(BitVec.ofBool ((BitVec.ofNat 32 p - 3#32).usubOverflow 1#32) = 1#1 ∨
    BitVec.ofBool (BitVec.ofNat 32 p - 3#32 - 1#32 == 0) = 1#1) → p ≠ 3 ∧ p ≠ 4 := by
  decide

theorem pkg_lea3 (x : BitVec 32) :
    (((x.setWidth 64 + 18446744073709551613#64).setWidth 32).setWidth 64).setWidth 32 = x - 3#32 := by
  bv_decide

theorem pkg_lea1 : ∀ p ≤ 12,
    ((((BitVec.ofNat 32 p).setWidth 64 + 1#64).setWidth 32).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 (p + 1) := by
  decide

theorem pkg_shl (j : Nat) (hj : j < 2 ^ 32) :
    BitVec.ofNat 64 j <<< (4#8 &&& 63#8) = BitVec.ofNat 64 (16 * j) := by
  simp only [BitVec.reduceAnd, BitVec.shiftLeft_eq', BitVec.reduceToNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  omega

set_option hygiene false in
/-- A register fact after a step, kept or recomputed through `hgpr`. -/
macro "pkgr" h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self];
     done)
  | ppm_r $h)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The operator loop's body from `f` with the left operand's state `e`. -/
abbrev pkB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (f : Regs) : IP :=
  iprop(□ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
    pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4031df`: the token is operator `j`: unless its precedence is below the minimum, advance and
dispatch on it. -/
theorem pkg_d (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {j : Nat} (hj : j < 22) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4031df#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_bp j hj) $$ HC
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have q12 : Gr[12]! <<< (4#8 &&& 63#8) + 4295936#64 + 8#64 =
      0x418d00#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by
    rw [h12, pkg_shl j (by omega)]; ac_rfl
  xstep Hc with Hw (v := BitVec.ofNat 32 (pkBP j))
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) q12
  all_goals try exact load_at q12 (hdat.load4 hfit)
  all_goals try exact readable_at (hdat.readable4 hfit hpm) q12
  have s3 := hgpr
  have b3 : (f .GPR)[3]! = (BitVec.ofNat 32 (pkBP j)).setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pk_exit hpr' hn hsl hok hcfg hrip (by pkgr h4)) $$ Hc HF Lo HW HGl HV HPs HN
  have b3 : (f .GPR)[3]! = (BitVec.ofNat 32 (pkBP j)).setWidth 64 := by pkgr b3
  have b12 : (f .GPR)[12]! = 0x418d00#64 + BitVec.ofNat 64 (16 * j) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s3]
    rw [h12, pkg_shl j (by omega)]; ac_rfl
  have b4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have b5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear s1 s3 q12 hgpr h4 h5 h12
  generalize hGd : f .GPR = Gd at *
  rename_i h4' h5'
  have h4 := b4
  have h5 := b5
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  xstep Hc with C0 (v := v0)
  all_goals try qside h5
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  xstep Hc with C1 (v := v1)
  all_goals try qside h5
  all_goals try qside c5
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc
  xstep Hc
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by ppm_z z2
  xstep Hc with C2 (v := v2)
  all_goals try qside h5
  all_goals try qside c5
  have z1 : (f .ZMM)[1]!.extractLsb' 0 128 = v0 := by ppm_z z1
  have z2 : (f .ZMM)[2]!.extractLsb' 0 128 = v1 := by ppm_z z2
  have z3 : (f .ZMM)[3]!.extractLsb' 0 128 = v2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [z1])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside h5
  all_goals try qside c5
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
  have m3 : (f .GPR)[3]! = Gd[3]! := by pkgr rfl
  have m12 : (f .GPR)[12]! = Gd[12]! := by pkgr rfl
  iapply (pk_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide), m5]
  have g3 : (f4 .GPR)[3]! = Gd[3]! := by rw [hk4 3 (by decide), m3]
  have g12 : (f4 .GPR)[12]! = Gd[12]! := by rw [hk4 12 (by decide), m12]
  replace hrip4 : f4 .RIP = 0x403220#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m3 m5 m12 c5 z1 z2 z3 hG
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
  have z4 : (f4 .ZMM)[4]!.extractLsb' 0 128 = x0 := by ppm_z z4
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z4])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
  have z5 : (f4 .ZMM)[5]!.extractLsb' 0 128 = x1 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%wl, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f4 0 = t2.line := by simp only [gpr32]; pkgr k0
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
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z5])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z6 : (f4 .ZMM)[6]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z6])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold pkFr; iframe
  have hp := pk_bprec j hj
  have hp12 : pkBP j ≤ 12 := by omega
  have e3 : gpr32 f4 3 = BitVec.ofNat 32 (pkBP j) := by
    simp only [gpr32]
    rw [show (f4 .GPR)[3]! = (BitVec.ofNat 32 (pkBP j)).setWidth 64 by
      pkgr (show G4[3]! = _ by rw [g3, b3])]
    exact pk_sw3264 _
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pk_tern hal hn hsl hbs hsrc hok hcfg hrip (by pkgr h44) (by pkgr g5)) $$ HP HF Lo HW HGl
      HV HPs HN
  rename_i hc2
  rw [e3] at hc2
  have hp2 := pkg_c2 _ hp12 hc2
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have k13 : (f4 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (pkBP j + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
    rw [g3, b3]
    exact pkg_lea1 _ hp12
  have e0 : gpr32 f4 0 = BitVec.ofNat 32 (pkBP j) - 3#32 := by
    simp only [gpr32]
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
    rw [g3, b3]
    exact pkg_lea3 _
  have k3 : (f4 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (pkBP j) := by
    pkgr (show G4[3]!.setWidth 32 = _ by rw [g3, b3]; exact pk_sw3264 _)
  have k4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pkgr h44
  have k5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  have k12 : (f4 .GPR)[12]! = 0x418d00#64 + BitVec.ofNat 64 (16 * j) := by
    pkgr (show G4[12]! = _ by rw [g12, b12])
  clear hgpr s1
  generalize hG5 : f4 .GPR = G5 at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    rw [e0] at hc
    iapply (pk_andor hal hn hsl hbs hsrc (pkg_c34 _ hp12 hc) hok hcfg hrip (by ppk k4) (by ppk k5)
      (by ppk k3) (by ppk k13)) $$ HP HF Lo HW HGl HV HPs HN
  · rename_i hc
    rw [e0] at hc
    have hj3 : 3 ≤ j := by
      have := pkg_n34 _ hp12 hc
      omega
    iapply (pk_binop hal hn hsl hbs hsrc hj3 hj hok hcfg hrip (by ppk k4) (by ppk k5) (by ppk k12)
      (by ppk k13)) $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
