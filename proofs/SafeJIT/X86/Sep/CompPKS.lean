/-
`parse_prec_inner` (`0x402e50`): the scan of the assignment operator table `assignops`
(`0x418c20`) for the current token (`0x402f10`–`0x402f58`); R15 keeps the last match's opcode.
-/
import SafeJIT.X86.Sep.CompPKN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pks_a8 : ∀ j < 12, 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 + 8#64 =
    0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
  decide

theorem pks_a16 : ∀ j < 12, 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 + 16#64 =
    0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) + 8#64 := by
  decide

/-- What R15 holds during the scan: `-2` (no match) or a match's opcode. -/
def pksR (v : BitVec 32) : Prop := v = 0xfffffffe#32 ∨ ∃ j < 12, v = pkAO j

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The scan at entry `j` (`0x402f1e`). -/
def pksS (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (e : Em)
    (kd : BitVec 32) (i : Nat) (w : BitVec 64) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x402f1e#64 → (f .GPR)[4]! = G0[4]! - 120 →
    (f .GPR)[5]! = G0[7]! → (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 →
    (f .GPR)[13]! = pkAW j → pksR ((f .GPR)[15]!.setWidth 32) →
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f10`: no match at entry `j`: on to entry `j + 1`, or to `0x402f5a` at the end. -/
theorem pks_t (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12)
    (hnext : j + 1 < 12 → pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w (j + 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402f10#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64)
    (h15 : pksR ((f .GPR)[15]!.setWidth 32)) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_aw (j + 1) (by omega)) $$ HC
  have qa : (f .GPR)[12]! + 8#64 = 0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [h12]; exact pks_a8 j hj
  generalize hG : f .GPR = Gr at *
  rw [bytesOf_qword (pkAW (j + 1))]
  xstep Hc with Hw (v := pkAW (j + 1))
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) qa
  all_goals try exact load_at qa (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) qa
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h4
  have c5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h5
  have c15 : pksR ((f .GPR)[15]!.setWidth 32) := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h15
  split at hrip
  · iapply (pkn_post hpr' hal hn hsl hbs hsrc hok hlv k0 hw hcfg hrip c4 c5 c15)
      $$ HP Hpn HF Lo HW HGl HV HPs HN
  rename_i hc
  have hj1 : j + 1 < 12 := by
    refine Nat.lt_of_not_le (fun hge => ?_)
    obtain rfl : j = 11 := by omega
    revert hc
    (try simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self])
    decide
  have c12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) + 8#64 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    rw [h12]; exact pks_a16 j hj
  have c13 : (f .GPR)[13]! = pkAW (j + 1) := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  iapply (hnext hj1 f hcfg hrip c4 c5 c12 c13 c15) $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f48`: entry `j` matches: R15 = its opcode; on to entry `j + 1`, or to `0x402f5a`. -/
theorem pks_m (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12)
    (hnext : j + 1 < 12 → pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w (j + 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402f48#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Ho := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_ao j hj) $$ HC
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) (pk_aw (j + 1) (by omega)) $$ HC
  have qa : (f .GPR)[12]! + 8#64 = 0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [h12]; exact pks_a8 j hj
  generalize hG : f .GPR = Gr at *
  xstep Hc with Ho (v := pkAO j)
  all_goals try exact canonical_at (user_canonical0 (by simp) huser) h12
  all_goals try exact load_at h12 (hdat.load4 hfit)
  all_goals try exact readable_at (hdat.readable4 hfit hpm) h12
  all_goals try exact (user_canonical0 (by simp) huser)
  all_goals try (rw [h12]; exact hdat.load4 hfit)
  all_goals try (rw [h12]; exact hdat.readable4 hfit hpm)
  have s0 := hgpr
  have qa' : (f .GPR)[12]! + 8#64 = 0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact qa
  clear hgpr
  generalize hG' : f .GPR = Gr' at *
  rw [bytesOf_qword (pkAW (j + 1))]
  xstep Hc with Hw (v := pkAW (j + 1))
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) qa'
  all_goals try exact load_at qa' (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) qa'
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    rw [s0]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have c5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    rw [s0]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have c15 : pksR ((f .GPR)[15]!.setWidth 32) := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    rw [s0]; simp (disch := decide) only [vector_set!_getElem!_self]
    refine Or.inr ⟨j, hj, ?_⟩
    first | rfl | exact pk_sw3264 _ | bv_decide
  split at hrip
  · rename_i hc
    have hj1 : j + 1 < 12 := by
      refine Nat.lt_of_not_le (fun hge => ?_)
      obtain rfl : j = 11 := by omega
      revert hc
      (try simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self])
      decide
    have c12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * (j + 1)) + 8#64 := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      rw [s0]; simp (disch := decide) only [vector_set!_getElem!_ne]
      rw [h12]; exact pks_a16 j hj
    have c13 : (f .GPR)[13]! = pkAW (j + 1) := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
    iapply (hnext hj1 f hcfg hrip c4 c5 c12 c13 c15) $$ HP Hpn HF Lo HW HGl HV HPs HN
  · iapply (pkn_post hpr' hal hn hsl hbs hsrc hok hlv k0 hw hcfg hrip c4 c5 c15)
      $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f35`: the lengths match: compare the token's text with entry `j`'s name. -/
theorem pks_c (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12)
    (hnext : j + 1 < 12 → pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w (j + 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402f35#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64)
    (h13 : (f .GPR)[13]! = pkAW j) (h15 : pksR ((f .GPR)[15]!.setWidth 32)) :
    ⊢ pknB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w f := by
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  obtain ⟨-, hro, hp0⟩ := pk_as j hj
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
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  have d7 : (f .GPR)[7]! = src + BitVec.ofNat 64 t1.off := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  have d6 : (f .GPR)[6]! = pkAW j := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    exact h13
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
  have d5 : (f .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
  have d12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h12
  have d15 : pksR ((f .GPR)[15]!.setWidth 32) := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h15
  iapply (pk_strncmp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 (off := t1.off)
    (by omega) hn hsl (a := 0x402f3f#64) (by decide) hcfg hrip d4 d7 d6 rfl)
    $$ Hc HC Hsrc Lo
  iintro %f2 %hr Lo
  obtain ⟨hcfg2, hrip2, h42, hk2⟩ := hr
  have e5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), d5]
  have e12 : (f2 .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by
    rw [hk2 12 (by decide), d12]
  have e15 : pksR ((f2 .GPR)[15]!.setWidth 32) := by rw [hk2 15 (by decide)]; exact d15
  clear d7 d6 d4 d5 d12 d15 s1 s2 s3 hgpr hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pks_t hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hnext hcfg hrip (by ppk h42)
      (by ppk e5) (by ppk e12) (by ppk e15)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  · iapply (pks_m hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hnext hcfg hrip (by ppk h42)
      (by ppk e5) (by ppk e12)) $$ HP Hpn HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402f1e`: entry `j`: a token that is not a punctuator or an operator skips it; else compare
the lengths. -/
theorem pks_s (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    {j : Nat} (hj : j < 12)
    (hnext : j + 1 < 12 → pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w (j + 1)) :
    pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w j := by
  intro f hcfg hrip h4 h5 h12 h13 h15
  iintro #HP #Hpn HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  obtain ⟨-, hro, hp0⟩ := pk_as j hj
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pks_t hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hnext hcfg hrip (by ppk h4)
      (by ppk h5) (by ppk h12) (by ppk h15)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  xstep Hc
  have c7 : (f .GPR)[7]! = pkAW j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h13
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkhr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkhr h5
  have c12 : (f .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by pkhr h12
  have c13 : (f .GPR)[13]! = pkAW j := by pkhr h13
  have c15 : pksR ((f .GPR)[15]!.setWidth 32) := by pkhr h15
  iapply (pk_strlen (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 hn hsl
    (a := 0x402f26#64) (by decide) hcfg hrip c4 c7) $$ Hc HC Lo
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ Lo
  have e5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), c5]
  have e12 : (f2 .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by
    rw [hk2 12 (by decide), c12]
  have e13 : (f2 .GPR)[13]! = pkAW j := by rw [hk2 13 (by decide), c13]
  have e15 : pksR ((f2 .GPR)[15]!.setWidth 32) := by rw [hk2 15 (by decide)]; exact c15
  clear c4 c5 c7 c12 c13 c15 hgpr hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have s1 := hgpr
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have b5 : (f2 .GPR)[5]! = G0[7]! := by pkhr e5
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [b5]
  all_goals try rw [e5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave N1 := ptsN_of_bytes $$ N1
  rw [← q48]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have s2 := hgpr
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h42
  have d5 : (f2 .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact e5
  have d12 : (f2 .GPR)[12]! = 0x418c20#64 + BitVec.ofNat 64 (16 * j) + 8#64 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact e12
  have d13 : (f2 .GPR)[13]! = pkAW j := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact e13
  have d15 : pksR ((f2 .GPR)[15]!.setWidth 32) := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact e15
  clear hgpr s1 s2
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pks_t hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hnext hcfg hrip (by ppk d4)
      (by ppk d5) (by ppk d12) (by ppk d15)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  · iapply (pks_c hpr' hal hn hsl hbs hsrc hok hlv k0 hw hj hnext hcfg hrip (by ppk d4)
      (by ppk d5) (by ppk d12) (by ppk d13) (by ppk d15)) $$ HP Hpn HF Lo HW HGl HV HPs HN

theorem pks_all (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i) :
    ∀ k j, j + k = 11 → pksS E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e kd i w j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact pks_s hpr' hal hn hsl hbs hsrc hok hlv k0 hw (by omega) (fun h => absurd h (by omega))
  | succ k ih =>
    intro j hj
    exact pks_s hpr' hal hn hsl hbs hsrc hok hlv k0 hw (by omega) (fun _ => ih (j + 1) (by omega))

end

end SafeJIT.X86.Sep
