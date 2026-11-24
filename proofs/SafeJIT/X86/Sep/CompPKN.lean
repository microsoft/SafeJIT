/-
`parse_prec_inner` (`0x402e50`): after the scan for an assignment operator (`0x402f5a`): no
assignment loads the lvalue (`0x40316b`); else advance (`0x402f6e`) and dispatch on the operator
and the lvalue's kind (`0x402fbd`).
-/
import SafeJIT.X86.Sep.CompPKL
import SafeJIT.X86.Sep.CompPKM

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pkn_eq {x y : BitVec 32} (h : BitVec.ofBool (x - y == 0) = 1#1) : x = y := by
  revert h; bv_decide

theorem pkn_ne {x y : BitVec 32} (h : ¬BitVec.ofBool (x - y == 0) = 1#1) : x ≠ y := by
  intro hxy; subst hxy; apply h; bv_decide

theorem pkn_ao0 : ∀ j < 12, pkAO j = 0xffffffff#32 → j = 0 := by decide

theorem pkn_ao2 : ∀ j < 12, pkAO j ≠ 0xfffffffe#32 := by decide

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The scan's view: the body with the lvalue `w` (kind `kd`, index `i`) in the frame. -/
abbrev pknB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (kd : BitVec 32) (i : Nat) (w : BitVec 64) (f : Regs) : IP :=
  iprop(□ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗ □ lvPN kd i -∗
    pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402fbd`: dispatch on the assignment operator `j` (`=` or `op=`) and the lvalue's kind. -/
theorem pkn_kd (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402fbd#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h15 : (f .GPR)[15]!.setWidth 32 = pkAO j) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  have e15 : gpr32 f 15 = pkAO j := by simp only [gpr32]; exact h15
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    rw [e15] at hc
    have hj0 := pkn_ao0 j hj (pkn_eq hc)
    ihave HF := pkk_fa $$ HF
    iapply (pkm_plain hpr' hal hn hsl hbs hsrc hok hlv k0 hw hcfg hrip (by pkgr h4) (by pkgr h5))
      $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV HPs HN
  rename_i hc
  rw [e15] at hc
  have hj0 : j ≠ 0 := by rintro rfl; exact hc (by decide)
  have hop : pkAO j = BitVec.ofNat 32 (j + 7) := by simp [pkAO, hj0]
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have c15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (j + 7) := by
    rw [← hop]; pkgr h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Sw, Su, Sk, Sl, Fra, Fk⟩
  rw [ptsN_eq_bytes 4 (G0[4]! - 108)]
  xstep Hc with Sk (v := w.extractLsb' 0 32)
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) (by rw [c4]; bv_omega)
  all_goals try exact load_at (by rw [c4]; bv_omega) (hdat.load4 hfit)
  all_goals try exact readable_at (hdat.readable4 hfit rfl) (by rw [c4]; bv_omega)
  xstep Hc
  split at hrip
  · rename_i hc3
    rw [hw.1] at hc3
    have hk3 := pkn_eq hc3
    ihave Sk := ptsN_of_bytes $$ Sk
    ihave HF : pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$
        [F15 F14 F13 F12 F5 F3 Sw Su Sk Sl Fra Fk]
    · unfold pkFA; iframe
    ihave HF := pkk_fa $$ HF
    iapply (pkl_dup hpr' hal hn hsl hbs hsrc (Or.inl ⟨rfl, hk3⟩) hok hlv hw (op := j + 7)
      (by omega) (by omega) hcfg hrip (by pkgr c4) (by pkgr c5) (by pkgr c15))
      $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV HPs HN
  rename_i hc3
  rw [hw.1] at hc3
  have hk3 := pkn_ne hc3
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have d5 : (f .GPR)[5]! = G0[7]! := by pkgr c5
  have d15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (j + 7) := by pkgr c15
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Sk (v := w.extractLsb' 0 32)
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) (by rw [d4]; bv_omega)
  all_goals try exact load_at (by rw [d4]; bv_omega) (hdat.load4 hfit)
  all_goals try exact readable_at (hdat.readable4 hfit rfl) (by rw [d4]; bv_omega)
  xstep Hc
  ihave Sk := ptsN_of_bytes $$ Sk
  ihave HF : pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$
      [F15 F14 F13 F12 F5 F3 Sw Su Sk Sl Fra Fk]
  · unfold pkFA; iframe
  ihave HF := pkk_fa $$ HF
  split at hrip
  · rename_i hc4
    rw [hw.1] at hc4
    have hk4 := pkn_eq hc4
    iapply (pkl_dup hpr' hal hn hsl hbs hsrc (Or.inr ⟨rfl, hk4⟩) hok hlv hw (op := j + 7)
      (by omega) (by omega) hcfg hrip (by pkgr d4) (by pkgr d5) (by pkgr d15))
      $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV HPs HN
  rename_i hc4
  rw [hw.1] at hc4
  have hk4 := pkn_ne hc4
  have hw0 : lvW kd = 0 := by unfold lvW; simp [k0, hk3, hk4]
  have hok' : ExprOk e0 e opn (lvW kd + lvW kd) := by rw [hw0]; rw [hw0] at hok; exact hok
  iapply (pkl_comp hpr' hal hn hsl hbs hsrc hok' hlv k0 hw (op := j + 7) (by omega) (by omega)
    hcfg hrip (by pkgr d4) (by pkgr d5) (by pkgr d15))
    $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f6e`: an assignment operator `j`: advance, then dispatch. -/
theorem pkn_adv (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402f6e#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h15 : (f .GPR)[15]!.setWidth 32 = pkAO j) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hGd : f .GPR = Gd at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t2, %v0, %v1, %v2, %u0, %u1, %u2, HL, C0, C1, C2, D0, D1, D2, W2⟩ :=
    adv_open $$ HT
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Sw, Su, Sk, Sl, Fra, Fk⟩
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
  have m15 : (f .GPR)[15]! = Gd[15]! := by pkgr rfl
  iapply (pk_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip m4 m7 m6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have g5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide), m5]
  have g15 : (f4 .GPR)[15]! = Gd[15]! := by rw [hk4 15 (by decide), m15]
  replace hrip4 : f4 .RIP = 0x402f96#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hzmm hcfg hrip m4 m7 m6 m5 m15 c5 z1 z2 z3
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
  xstep Hc with C0 writes (bytesOf 16 x0)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E1 (v := x1)
  all_goals try qside h44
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
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C1 writes (bytesOf 16 x1)
  all_goals try (erw [z7])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  xstep Hc with E2 (v := x2)
  all_goals try qside h44
  have z0 : (f4 .ZMM)[0]!.extractLsb' 0 128 = x2 := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      tk_setXmm_lo]
  have c5 : (f4 .GPR)[5]! = G0[7]! := by pkgr g5
  xstep Hc with C2 writes (bytesOf 16 x2)
  all_goals try (erw [z0])
  all_goals try (simp only [tk_setXmm_lo])
  all_goals try qside g5
  all_goals try qside c5
  ihave T2 := adv_tok $$ C0 C1 C2 W3
  ihave S6 := adv_slots $$ E0 E1 E2
  ihave Sl := slots_cat (b := G0[4]! - 56) 6 1 (by bv_omega) $$ S6 S1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave HF : pkFA E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$
      [F15 F14 F13 F12 F5 F3 Sw Su Sk Sl Fra Fk]
  · unfold pkFA; iframe
  iapply (pkn_kd hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hcfg hrip (by pkgr h44) (by pkgr g5)
    (by rw [show (f4 .GPR)[15]! = Gd[15]! by pkgr g15]; exact h15))
    $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f5a`: after the scan (R15 the operator found, or `-2`): no assignment, or one below the
minimum precedence, loads the lvalue; else advance and dispatch. -/
theorem pkn_post (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402f5a#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h15 : (f .GPR)[15]!.setWidth 32 = 0xfffffffe#32 ∨
      ∃ j < 12, (f .GPR)[15]!.setWidth 32 = pkAO j) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  have e15 : gpr32 f 15 = 0xfffffffe#32 ∨ ∃ j < 12, gpr32 f 15 = pkAO j := by
    simp only [gpr32]; exact h15
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HF := pkk_fa $$ HF
    iapply (pkm_load hal hn hsl hok hlv hw hcfg hrip (by pkgr h4) (by pkgr h5))
      $$ HP Hpn HF Lo HW HGl HV HPs HN
  rename_i hc
  rcases e15 with h | ⟨j, hj, hj15⟩
  · exact absurd h (pkn_ne hc)
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  have c15 : (f .GPR)[15]!.setWidth 32 = pkAO j := by
    simp only [gpr32, hG] at hj15; pkgr hj15
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HF := pkk_fa $$ HF
    iapply (pkm_load hal hn hsl hok hlv hw hcfg hrip (by pkgr c4) (by pkgr c5))
      $$ HP Hpn HF Lo HW HGl HV HPs HN
  iapply (pkn_adv hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hcfg hrip (by pkgr c4) (by pkgr c5)
    (by pkgr c15)) $$ HP Hpn HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
