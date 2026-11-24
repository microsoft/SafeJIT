/-
`parse_prec_inner` (`0x402e50`): `||` and `&&` (`0x4032a0`): `DUP`, a conditional jump over the
right operand, `POP`, the right operand (nested), and the inline patch (`0x403343`).
-/
import SafeJIT.X86.Sep.CompPKD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pk_cltq_aux : ∀ x : BitVec 32, 2#32 ≤ x → x < 65536#32 →
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 x + 18446744073709551614#64))) = x - 2#32 := by
  intro x; bv_decide

theorem pk_cltq {L : Nat} (h2 : 2 ≤ L) (hL : L < 65536) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 L) + 18446744073709551614#64)))) =
      BitVec.ofNat 64 (L - 2) := by
  rw [pk_cltq_aux _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  rw [show BitVec.ofNat 32 L - 2#32 = BitVec.ofNat 32 (L - 2) by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  exact cs_sext_ofNat (by omega)

@[simp] theorem pk_eb_nc (e : Em) (b : BitVec 8) : (e.emitByte b).nconsts = e.nconsts := rfl
@[simp] theorem pk_eb_nl (e : Em) (b : BitVec 8) : (e.emitByte b).nlocals = e.nlocals := rfl
@[simp] theorem pk_eb_ni (e : Em) (b : BitVec 8) : (e.emitByte b).nics = e.nics := rfl

theorem pk_jpp {J : Nat} (hJ : J = 34 ∨ J = 35) : cPops J = 1 ∧ cPushes J = 0 := by
  rcases hJ with rfl | rfl <;> decide +kernel

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4032a0`: `||` (`ebx = 3`) or `&&` (`ebx = 4`). -/
theorem pk_andor (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {p : Nat} (hp : p = 3 ∨ p = 4)
    {e : Em} (hok : ExprOk e0 e opn 1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4032a0#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 p)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (p + 1)) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, -⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have hsp1 : 1 ≤ e.sp := by have := hok.2.2.1; omega
  iapply (pk_eoe (e := e) (op := 2) (pops := 1) (pushes := 2) hal hn hsl (a := 0x4032b2#64)
    (by decide) hcfg hrip (by ppk h4)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact h5)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by decide) hsp1 (by decide)) $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ Lo HV HW Hfs HE
  have g3 : (f2 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 p := by
    rw [hk2 3 (by decide)]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h3
  have g5 : (f2 .GPR)[5]! = G0[7]! := by
    rw [hk2 5 (by decide)]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h5
  have g13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (p + 1) := by
    rw [hk2 13 (by decide)]; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h13
  clear hk2 s1 s2 s3 hrip hcfg h3 h5 h13 h4
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have s4 := hgpr
  xstep Hc
  generalize hJ : (if p = 3 then 35 else 34) = Jo
  have hJ' : Jo = 34 ∨ Jo = 35 := by subst hJ; split <;> simp
  obtain ⟨jp1, jp2⟩ := pk_jpp hJ'
  have M := pk_eop (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s)
    (e := e.emitOpEffect 2 1 2) (op := Jo) hal hn hsl (a := 0x4032c6#64) (by decide) hcfg hrip
    (by ppk h42)
    (by simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]; exact g5)
    (by
      simp (disch := decide) only [hgpr, s4, s3, s2, s1, gpr32, gprAt, hG2, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, g3]
      subst hJ; rcases hp with rfl | rfl <;> decide)
    (by omega) (by rw [jp1]; simp [emitOpEffect]; try omega)
  rw [jp1, jp2] at M
  iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ Lo HV HW Hfs HE
  have k3 : (f3 .GPR)[3]! = G2[3]! := by
    rw [hk3 3 (by decide)]; simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]
  have k5 : (f3 .GPR)[5]! = G0[7]! := by
    rw [hk3 5 (by decide)]; simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]
    exact g5
  have k13 : (f3 .GPR)[13]! = G2[13]! := by
    rw [hk3 13 (by decide)]; simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne]
  rw [← k3] at g3
  rw [← k13] at g13
  clear hk3 s1 s2 s3 s4 hrip hcfg M k3 k13 g5
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  -- the two placeholder bytes
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [k5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := (e.emitOpEffect 2 1 2).emitOpEffect Jo 1 0) hal hn hsl (a := 0x4032d7#64) (by decide)
    hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h43)
  rw [show (f3 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f3 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Lo HV HW HE
  have l3 : (f4 .GPR)[3]! = G3[3]! := by
    rw [hk4 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
  have l5 : (f4 .GPR)[5]! = G0[7]! := by
    rw [hk4 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    first | exact k5 | (rw [hG3]; exact k5)
  have l13 : (f4 .GPR)[13]! = G3[13]! := by
    rw [hk4 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
  rw [← l3] at g3
  rw [← l13] at g13
  clear hk4 s1 hrip hcfg M l3 l13 k5
  have hcfg := hcfg4
  have hrip := hrip4
  simp only [BitVec.reduceAdd] at hrip
  clear hrip4 hcfg4
  generalize hG4 : f4 .GPR = G4 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [l5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := ((e.emitOpEffect 2 1 2).emitOpEffect Jo 1 0).emitByte 255#8) hal hn hsl (a := 0x4032e8#64)
    (by decide) hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h44)
  rw [show (f4 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f4 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Lo HV HW HE
  have m5 : (f5 .GPR)[5]! = G0[7]! := by
    rw [hk5 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    first | exact l5 | (rw [hG4]; exact l5)
  have m13 : (f5 .GPR)[13]! = G4[13]! := by
    rw [hk5 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
  first | rw [← m13] at g13 | (rw [← hG4] at g13; rw [← m13] at g13)
  clear hk5 s1 hrip hcfg M m13 l5 g3
  have hcfg := hcfg5
  have hrip := hrip5
  simp only [BitVec.reduceAdd] at hrip
  clear hrip5 hcfg5
  generalize hG5 : f5 .GPR = G5 at *
  -- `ebx = c->fs->len`, then `POP`
  generalize he4 : (((e.emitOpEffect 2 1 2).emitOpEffect Jo 1 0).emitByte 255#8).emitByte 255#8 = e4
  have hl4 : e4.len = e.len + 4 := by
    subst he4; simp only [emitByte_len, emitOpEffect_len]
  ihave ⟨%hl, Hlen, KL⟩ := emAt_len $$ HE
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (first | rw [m5] | (simp (disch := decide) only [s3, s2, s1, vector_set!_getElem!_ne] <;> rw [m5]))
  all_goals try mside
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  rw [ptsN_eq_bytes 4 (s + 24#64) _]
  xstep Hc with Hlen (v := BitVec.ofNat 32 e4.len)
  all_goals try (simp (disch := decide) only [s5, s4, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try pside4
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave HE := KL $$ Hlen
  have hsp4 : 1 ≤ e4.sp := by
    subst he4; simp [emitByte, emitOpEffect]; try omega
  iapply (pk_eoe (e := e4) (op := 1) (pops := 1) (pushes := 0) hal hn hsl (a := 0x403306#64)
    (by decide) hcfg hrip (by ppk h45)
    (by simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]; exact m5)
    (by simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]; rfl)
    (by decide) hsp4 (by decide)) $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ Lo HV HW Hfs HE
  have n3 : (f6 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 e4.len) := by
    rw [hk6 3 (by decide)]; simp (disch := decide) only [hgpr, s5, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  have n5 : (f6 .GPR)[5]! = G0[7]! := by
    rw [hk6 5 (by decide)]; simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1,
      vector_set!_getElem!_ne]; exact m5
  have n13 : (f6 .GPR)[13]! = G5[13]! := by
    rw [hk6 13 (by decide)]; simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1,
      vector_set!_getElem!_ne]
  first | rw [← n13] at g13 | rw [← hG5, ← n13] at g13
  clear hk6 s1 s2 s3 s4 s5 hrip hcfg n13 m5
  have hcfg := hcfg6
  have hrip := hrip6
  simp only [BitVec.reduceAdd] at hrip
  clear hrip6 hcfg6
  ihave ⟨%hb5, HE⟩ := emAt_ok $$ HE
  have ok5 := pk_andor_ok hJ' hok (by rw [← he4] at hb5; exact hb5.2) (by rw [← he4] at hb5; exact hb5.1)
  rw [he4] at ok5
  -- the right operand
  iapply (pk_nest_inc hal hn hsl (a := 0x40330b#64) (b := 0x403325#64) (by simp) hcfg hrip n5 h46)
    $$ Hc HC HΦ Lo HV HW HN
  iintro %f7 %⟨hcfg7, hrip7, hn7, hk7⟩ Lo HV HW HN
  have q3 : (f7 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 e4.len) := by
    rw [hk7 3 (by decide), n3]
  have q4 : (f7 .GPR)[4]! = G0[4]! - 120 := by rw [hk7 4 (by decide), h46]
  have q5 : (f7 .GPR)[5]! = G0[7]! := by rw [hk7 5 (by decide), n5]
  have q13 : (f7 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (p + 1) := by
    rw [hk7 13 (by decide), g13]
  clear hk7 hrip hcfg n3 n5 g13 h46
  have hcfg := hcfg7
  have hrip := hrip7
  clear hrip7 hcfg7
  generalize hG7 : f7 .GPR = G7 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  ihave HPs : pStX G0[7]! src bs s (e4.emitOpEffect 1 1 0) ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX lvCs
    rw [← he4]
    simp only [eoe_nc, eoe_ni, eoe_nl, pk_eb_nc, pk_eb_ni, pk_eb_nl]
    iframe
  iapply (pk_ppi (prec := p + 1) (by omega) hn7 hal hsl hbs hsrc (a := 0x40332b#64) (by decide)
    hcfg hrip (by ppk q4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact q5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, hG7]
      rw [ppf_sw32]; exact q13) ok5.2.1)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f8 %e' %⟨⟨hcfg8, hrip8, h48, hk8⟩, hok8⟩ Lo HW HGl HV HPs HN
  have r3 : (f8 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 e4.len) := by
    rw [hk8 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact q3
  have r5 : (f8 .GPR)[5]! = G0[7]! := by
    rw [hk8 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact q5
  clear hk8 s1 hrip hcfg q3 q5 q13
  have hcfg := hcfg8
  have hrip := hrip8
  simp only [BitVec.reduceAdd] at hrip
  clear hrip8 hcfg8
  generalize hG8 : f8 .GPR = G8 at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [r5])
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  have t1 : (f8 .GPR)[1]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  have t3 : (f8 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 e4.len) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact r3
  have t5 : (f8 .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact r5
  have t4 : (f8 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h48
  clear hgpr r3 r5 h48
  try simp only [BitVec.reduceAdd] at hrip
  iapply (pk_nest_dec (a := 0x403337#64) (by simp) hcfg hrip t5 hn7) $$ Hc HN
  iintro %f9 %⟨hcfg9, hrip9, hg9⟩ HN
  rw [← hg9] at t1 t3 t4 t5
  clear hg9 hrip hcfg
  have hcfg := hcfg9
  have hrip := hrip9
  simp only [BitVec.reduceAdd] at hrip
  clear hrip9 hcfg9
  generalize hG9 : f9 .GPR = G9 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  -- the patch at `e.len + 2`
  have ok9 := ok5.trans hok8
  have ha' : e.len + 2 + 1 < e'.len := ok9.2.1.key_lt (List.mem_cons_self ..)
  have hok' : ExprOk e0 (e'.patch (e.len + 2)) opn 1 := by
    exact patch_ok ok9 (by have := ok9.2.2.1; omega)
  iapply (pk_ptail ha' hok' (a := 0x403343#64) (Or.inl rfl) hcfg hrip
    (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact t5)
    (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact t4)
    (by simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact t1)
    (by
      simp (disch := decide) only [hgpr, s1, gpr32, hG9, vector_set!_getElem!_self, t3]
      rw [pk_cltq (by omega) (by omega)]; congr 1; omega))
    $$ HP HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  unfold pStX; iframe

end

end SafeJIT.X86.Sep
