/-
`parse_prec_inner` (`0x402e50`): the operator loop's scan of the binary operator table
`binops` for the current token (`0x403098`–`0x4031dd`).
-/
import SafeJIT.X86.Sep.CompPKG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pkh_addr : ∀ j < 22, (BitVec.ofNat 64 j + 1#64) <<< (4#8 &&& 63#8) + 4295936#64 =
    0x418d00#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
  decide

theorem pkh_sx : ∀ j < 22, BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j + 1#64)) =
    BitVec.ofNat 64 (j + 1) := by
  decide

theorem pkh_sx0 : ∀ j < 22, BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j)) =
    BitVec.ofNat 64 j := by
  decide

theorem pkh_inc : ∀ j < 22, BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  decide

theorem pkh_bw0 : pkBW 0 = 0x41814b#64 := by decide

set_option hygiene false in
/-- A register fact after a step, kept or recomputed through `hgpr`. -/
macro "pkhr" h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self];
     done)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self];
     exact $h)
  | ppm_r $h)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The scan's next entry, at `0x4031a0` with RBX = `j`. -/
def pkS3 (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4031a0#64 → (f .GPR)[4]! = G0[4]! - 120 →
    (f .GPR)[5]! = G0[7]! → (f .GPR)[3]! = BitVec.ofNat 64 j →
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e f

/-- The scan's first loop, at `0x403098` with RBX = `j` and R15 = `binops[j].name`. -/
def pkS1 (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x403098#64 → (f .GPR)[4]! = G0[4]! - 120 →
    (f .GPR)[5]! = G0[7]! → (f .GPR)[3]! = BitVec.ofNat 64 j → (f .GPR)[15]! = pkBW j →
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e f

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4031cb`: the lengths match: compare the token's text with `binops[j].name`. -/
theorem pkh_m (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {j : Nat} (hj : j < 22) (hs3 : pkS3 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4031cb#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 j) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j)
    (h15 : (f .GPR)[15]! = pkBW j) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  obtain ⟨-, hro, hp0⟩ := pk_bs j hj
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [h5]
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  ihave X1 := ptsN_of_bytes $$ X1
  rw [← q40]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkhr h4
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  ihave ⟨Sa, Sb⟩ := (slots_split (b := G0[4]! - 112) 1 1 (by bv_omega)).1 $$ S2
  ihave ⟨⟨%w, Sa⟩, -⟩ := slots_succ.1 $$ Sa
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  have s1 := hgpr
  xstep Hc with Sa (v := w)
  all_goals try pside c4
  all_goals try (pside)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload h4)
  ihave Sa := ptsN_of_bytes $$ Sa
  ihave Sa := slots_of_ptsN $$ Sa
  ihave S2 := slots_cat (b := G0[4]! - 112) 1 1 (by bv_omega) $$ Sa Sb
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold pkFr; iframe
  have s2 := hgpr
  xstep Hc
  have d7 : (f .GPR)[7]! = src + BitVec.ofNat 64 t1.off := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have d6 : (f .GPR)[6]! = pkBW j := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h15
  have d2 : (f .GPR)[2]!.toNat = w.toNat := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h4
  have d5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h5
  have d3 : (f .GPR)[3]! = BitVec.ofNat 64 j := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have d12 : (f .GPR)[12]! = BitVec.ofNat 64 j := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  iapply (pk_strncmp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 (off := t1.off)
    (len := w.toNat) (by omega) hn hsl (a := 0x4031d6#64) (by decide) hcfg hrip d4 d7 d6 d2)
    $$ Hc HC Hsrc Lo
  iintro %f2 %hr Lo
  obtain ⟨hcfg2, hrip2, h42, hk2⟩ := hr
  have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 j := by rw [hk2 3 (by decide), d3]
  have e5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), d5]
  have e12 : (f2 .GPR)[12]! = BitVec.ofNat 64 j := by rw [hk2 12 (by decide), d12]
  clear d7 d6 d2 d4 d5 d3 d12 s1 s2 c7 c4 hgpr hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (hs3 f2 hcfg hrip (by ppk h42) (by ppk e5) (by ppk e3)) $$ HP HF Lo HW HGl HV HPs HN
  · iapply (pkg_d hpr' hal hn hsl hbs hsrc hok hj hcfg hrip (by ppk h42) (by ppk e5) (by ppk e12))
      $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4031a0`: the next entry `j + 1`: the end of the table exits, else compare the lengths. -/
theorem pkh_s3 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {j : Nat} (hj : j < 22)
    (hnext : j + 1 < 22 → pkS3 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e (j + 1)) :
    pkS3 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j := by
  intro f hcfg hrip h4 h5 h3
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_bw (j + 1) (by omega)) $$ HC
  have qa := pkh_addr j hj
  rw [← h3] at qa
  generalize hG : f .GPR = Gr at *
  rw [bytesOf_qword (pkBW (j + 1))]
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with Hw (v := pkBW (j + 1))
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) qa
  all_goals try exact load_at qa (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) qa
  have s4 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pk_exit hpr' hn hsl hok hcfg hrip (by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h4))
      $$ Hc HF Lo HW HGl HV HPs HN
  rename_i hc
  have hj1 : j + 1 < 22 := by
    refine Nat.lt_of_not_le (fun hge => ?_)
    obtain rfl : j = 21 := by omega
    revert hc
    (try simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self])
    decide
  obtain ⟨-, hro, hp0⟩ := pk_bs (j + 1) hj1
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have c7 : (f .GPR)[7]! = pkBW (j + 1) := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 (j + 1) := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, gpr32]
    rw [h3]; exact pkh_sx j hj
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 (j + 1) := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    rw [h3]; exact pkh_inc j hj
  have c15 : (f .GPR)[15]! = pkBW (j + 1) := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
  have c5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
  iapply (pk_strlen (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 hn hsl
    (a := 0x4031c1#64) (by decide) hcfg hrip c4 c7) $$ Hc HC Lo
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ Lo
  have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (j + 1) := by rw [hk2 3 (by decide), c3]
  have e5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), c5]
  have e12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (j + 1) := by rw [hk2 12 (by decide), c12]
  have e15 : (f2 .GPR)[15]! = pkBW (j + 1) := by rw [hk2 15 (by decide), c15]
  clear c3 c4 c5 c7 c12 c15 s1 s2 s3 s4 s5 hgpr hrip hcfg qa
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (hnext hj1 f2 hcfg hrip (by ppk h42) (by ppk e5) (by ppk e3)) $$ HP HF Lo HW HGl HV
      HPs HN
  · iapply (pkh_m hpr' hal hn hsl hbs hsrc hok hj1 (hnext hj1) hcfg hrip (by ppk h42) (by ppk e5)
      (by ppk e3) (by ppk e12) (by ppk e15)) $$ HP HF Lo HW HGl HV HPs HN

theorem pkh_s3_all (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1) :
    ∀ k j, j + k = 21 → pkS3 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact pkh_s3 hpr' hal hn hsl hbs hsrc hok (by omega) (fun h => absurd h (by omega))
  | succ k ih =>
    intro j hj
    exact pkh_s3 hpr' hal hn hsl hbs hsrc hok (by omega) (fun _ => ih (j + 1) (by omega))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40317f`: the token is a punctuator or an operator: keep its length and compare it with
`binops[j].name`'s. -/
theorem pkh_s2 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {j : Nat} (hj : j < 22) (hs3 : pkS3 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40317f#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 j) (h15 : (f .GPR)[15]! = pkBW j) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  obtain ⟨-, hro, hp0⟩ := pk_bs j hj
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
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have s4 := hgpr
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  ihave ⟨Sa, Sb⟩ := (slots_split (b := G0[4]! - 112) 1 1 (by bv_omega)).1 $$ S2
  ihave ⟨⟨%w, Sa⟩, -⟩ := slots_succ.1 $$ Sa
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sa writes (bytesOf 8 (BitVec.signExtend 64 (BitVec.ofNat 32 t1.len)))
  all_goals try pside c4
  all_goals try (pside)
  ihave Sa := ptsN_of_bytes $$ Sa
  ihave Sa := slots_of_ptsN $$ Sa
  ihave S2 := slots_cat (b := G0[4]! - 112) 1 1 (by bv_omega) $$ Sa Sb
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold pkFr; iframe
  have c7 : (f .GPR)[7]! = pkBW j := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    exact h15
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 j := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, gpr32]
    rw [h3]; exact pkh_sx0 j hj
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 j := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h3
  have c15 : (f .GPR)[15]! = pkBW j := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h15
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
  have c5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
  iapply (pk_strlen (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 hn hsl
    (a := 0x403190#64) (by decide) hcfg hrip c4 c7) $$ Hc HC Lo
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ Lo
  have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 j := by rw [hk2 3 (by decide), c3]
  have e5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), c5]
  have e12 : (f2 .GPR)[12]! = BitVec.ofNat 64 j := by rw [hk2 12 (by decide), c12]
  have e15 : (f2 .GPR)[15]! = pkBW j := by rw [hk2 15 (by decide), c15]
  clear c3 c4 c5 c7 c12 c15 s1 s2 s3 s4 hgpr hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkh_m hpr' hal hn hsl hbs hsrc hok hj hs3 hcfg hrip (by ppk h42) (by ppk e5)
      (by ppk e3) (by ppk e12) (by ppk e15)) $$ HP HF Lo HW HGl HV HPs HN
  · xstep Hc
    iapply (hs3 f2 hcfg hrip (by ppk h42) (by ppk e5) (by ppk e3)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403098`: a token that is not a punctuator or an operator skips to the end of the table. -/
theorem pkh_s1 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {j : Nat} (hj : j < 22)
    (hnext : j + 1 < 22 → pkS1 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e (j + 1)) :
    pkS1 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j := by
  intro f hcfg hrip h4 h5 h3 h15
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_bw (j + 1) (by omega)) $$ HC
  have qa := pkh_addr j hj
  rw [← h3] at qa
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkh_s2 hpr' hal hn hsl hbs hsrc hok hj
      (pkh_s3_all hpr' hal hn hsl hbs hsrc hok (21 - j) j (by omega)) hcfg hrip (by ppk h4)
      (by ppk h5) (by ppk h3) (by ppk h15)) $$ HP HF Lo HW HGl HV HPs HN
  rw [bytesOf_qword (pkBW (j + 1))]
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with Hw (v := pkBW (j + 1))
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) qa
  all_goals try exact load_at qa (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) qa
  have s4 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    have hj1 : j + 1 < 22 := by
      refine Nat.lt_of_not_le (fun hge => ?_)
      obtain rfl : j = 21 := by omega
      revert hc
      (try simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self])
      decide
    have c15 : (f .GPR)[15]! = pkBW (j + 1) := by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
    have c3 : (f .GPR)[3]! = BitVec.ofNat 64 (j + 1) := by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      rw [h3]; exact pkh_inc j hj
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
    have c5 : (f .GPR)[5]! = G0[7]! := by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
    iapply (hnext hj1 f hcfg hrip c4 c5 c3 c15) $$ HP HF Lo HW HGl HV HPs HN
  · iapply (pk_exit hpr' hn hsl hok hcfg hrip (by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h4))
      $$ Hc HF Lo HW HGl HV HPs HN

theorem pkh_s1_all (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1) :
    ∀ k j, j + k = 21 → pkS1 E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact pkh_s1 hpr' hal hn hsl hbs hsrc hok (by omega) (fun h => absurd h (by omega))
  | succ k ih =>
    intro j hj
    exact pkh_s1 hpr' hal hn hsl hbs hsrc hok (by omega) (fun _ => ih (j + 1) (by omega))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- The operator loop `0x403088`, by Löb induction. -/
theorem pkh_loop (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ pkH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 := by
  iintro #Hc #HPI #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e %⟨hcfg, hrip, h5, h4, hok⟩ HF Lo HW HGl HV HPs HN
  generalize hG : f .GPR = Gr at *
  xstep Hc
  ihave #HP := pkP_mk (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e0) (opn := opn) (ls := ls) (n := n)
    (G0 := G0) $$ Hc HPI HC HΦ Hsrc IH
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
  have c5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 0 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    all_goals first | rfl | decide | (simp; done) | (simp [gpr32]; done)
  have c15 : (f .GPR)[15]! = pkBW 0 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    all_goals rw [pkh_bw0]
    all_goals first | rfl | decide | (simp; done)
  iapply (pkh_s1_all hpr' hal hn hsl hbs hsrc hok 21 0 rfl f hcfg hrip c4 c5 c3 c15)
    $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
