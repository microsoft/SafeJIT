/-
`parse_prec_inner` (`0x402e50`): the conditional operator `?:` (`0x403378`).
-/
import SafeJIT.X86.Sep.CompPKE
import SafeJIT.X86.Sep.CompPKF
import SafeJIT.X86.Sep.CompObjLitA
import SafeJIT.Sep.Model.CompPPIE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem pkt_sub2 : ∀ L : Nat, 2 ≤ L → L < 2 ^ 32 →
    ((BitVec.setWidth 64 (BitVec.ofNat 32 L)) - 2#64).setWidth 32 = BitVec.ofNat 32 (L - 2) := by
  intro L h1 h2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := L) (by omega), Nat.mod_eq_of_lt (a := L) (by omega)]
  omega

@[simp] theorem pkt_setSp_nc (e : Em) (k : Nat) : (e.setSp k).nconsts = e.nconsts := rfl
@[simp] theorem pkt_setSp_nl (e : Em) (k : Nat) : (e.setSp k).nlocals = e.nlocals := rfl
@[simp] theorem pkt_setSp_ni (e : Em) (k : Nat) : (e.setSp k).nics = e.nics := rfl
theorem pkt_len (e : Em) (k a : Nat) : ((e.setSp k).patch a).len = e.len := by
  simp [Em.patch, Em.setSp, Em.len]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403469`: the `else` operand of `?:`, then the patch of the jump over it (at R12D). -/
theorem pk_tern2 (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {a : Nat}
    {e : Em} (hok : ExprOk e0 e ((a, e0.sp + 1) :: opn) 0) (hla : e.len = a + 2)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403469#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 a) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, -⟩ := HP
  iapply (pk_nest_inc hal hn hsl (a := 0x403469#64) (b := 0x403483#64) (by simp) hcfg hrip h5 h4)
    $$ Hc HC HΦ Lo HV HW HN
  iintro %f7 %⟨hcfg7, hrip7, hn7, hk7⟩ Lo HV HW HN
  have q4 : (f7 .GPR)[4]! = G0[4]! - 120 := by rw [hk7 4 (by decide), h4]
  have q5 : (f7 .GPR)[5]! = G0[7]! := by rw [hk7 5 (by decide), h5]
  have q12 : (f7 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 a := by rw [hk7 12 (by decide), h12]
  clear hk7 hrip hcfg h4 h5 h12
  have hcfg := hcfg7
  have hrip := hrip7
  clear hrip7 hcfg7
  generalize hG7 : f7 .GPR = G7 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  iapply (pk_ppi (prec := 1) (by omega) hn7 hal hsl hbs hsrc (a := 0x40348b#64) (by decide)
    hcfg hrip (by ppk q4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact q5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      first | rfl | decide) hok.2.1)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f8 %e' %⟨⟨hcfg8, hrip8, h48, hk8⟩, hok8⟩ Lo HW HGl HV HPs HN
  have r5 : (f8 .GPR)[5]! = G0[7]! := by
    rw [hk8 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact q5
  have r12 : (f8 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 a := by
    rw [hk8 12 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact q12
  clear hk8 s1 hrip hcfg q5 q12 q4
  have hcfg := hcfg8
  have hrip := hrip8
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip8 hcfg8
  generalize hG8 : f8 .GPR = G8 at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%hb9, HE⟩ := emAt_ok $$ HE
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [r5])
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  have t1 : (f8 .GPR)[1]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  have t12 : (f8 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 a := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact r12
  have t5 : (f8 .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact r5
  have t4 : (f8 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h48
  clear hgpr r12 r5 h48
  try simp only [BitVec.reduceAdd] at hrip
  iapply (pk_nest_dec (a := 0x403497#64) (by simp) hcfg hrip t5 hn7) $$ Hc HN
  iintro %f9 %⟨hcfg9, hrip9, hg9⟩ HN
  rw [← hg9] at t1 t12 t4 t5
  clear hg9 hrip hcfg
  have hcfg := hcfg9
  have hrip := hrip9
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip9 hcfg9
  generalize hG9 : f9 .GPR = G9 at *
  xstep Hc
  -- the patch at `a`
  have ok9 := hok.trans hok8
  have ha' : a + 1 < e'.len := ok9.2.1.key_lt (List.mem_cons_self ..)
  have hok' : ExprOk e0 (e'.patch a) opn 1 := by
    exact patch_ok ok9 (by have := ok9.2.2.1; omega)
  have hal16 : a < 0x10000 := by have := hb9.1; omega
  iapply (pk_ptail ha' hok' (a := 0x4034a1#64) (Or.inr rfl) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact t5)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact t4)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact t1)
    (by
      simp (disch := decide) only [hgpr, gpr32, vector_set!_getElem!_self]
      first
        | (rw [hG9, t12]; exact cs_sext_ofNat (by omega))
        | (rw [t12]; exact cs_sext_ofNat (by omega))
        | (simp only [gpr32] at t12; rw [t12]; exact cs_sext_ofNat (by omega))))
    $$ HP HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  unfold pStX; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403378`: `?:`. -/
theorem pk_tern (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    {e : Em} (hok : ExprOk e0 e opn 1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403378#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ □ pkP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      pkFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ pkLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, -⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit (pm := pm) (fa := fa) (fn := fn) pk_colon_ro (by decide) $$ HC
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
  iapply (pk_eoe (e := e) (op := 34) (pops := 1) (pushes := 0) hal hn hsl (a := 0x403387#64)
    (by decide) hcfg hrip (by ppk h4)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact h5)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by decide) hsp1 (by decide)) $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ Lo HV HW Hfs HE
  have g5 : (f2 .GPR)[5]! = G0[7]! := by
    rw [hk2 5 (by decide)]; simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]
    exact h5
  clear hk2 s1 s2 s3 hrip hcfg h4 h5
  have hcfg := hcfg2
  have hrip := hrip2
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  -- the two placeholder bytes
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := e.emitOpEffect 34 1 0) hal hn hsl (a := 0x403398#64) (by decide)
    hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h42)
  rw [show (f2 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f2 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Lo HV HW HE
  have k5 : (f3 .GPR)[5]! = G0[7]! := by
    rw [hk3 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact g5
  clear hk3 s1 hrip hcfg M g5 h42
  have hcfg := hcfg3
  have hrip := hrip3
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [k5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := (e.emitOpEffect 34 1 0).emitByte 255#8) hal hn hsl (a := 0x4033a9#64)
    (by decide) hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h43)
  rw [show (f3 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f3 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Lo HV HW HE
  have l5 : (f4 .GPR)[5]! = G0[7]! := by
    rw [hk4 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact k5
  clear hk4 s1 hrip hcfg M k5 h43
  have hcfg := hcfg4
  have hrip := hrip4
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip4 hcfg4
  generalize hG4 : f4 .GPR = G4 at *
  -- `rcx = c->fs->len`, `r13d = c->fs->sp`
  generalize hE1 : ((e.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8 = E1
  have hl1 : E1.len = e.len + 3 := by subst hE1; simp only [emitByte_len, emitOpEffect_len]
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 : ExprOk e0 E1 ((e.len + 1, e0.sp) :: opn) 0 := by
    subst hE1; exact tern_ok1 hok hb1.1
  ihave ⟨%hll, Hlen, KL⟩ := emAt_len $$ HE
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [l5])
  all_goals try mside
  have s1 := hgpr
  rw [ptsN_eq_bytes 4 (s + 24#64) _]
  xstep Hc with Hlen (v := BitVec.ofNat 32 E1.len)
  all_goals try (simp (disch := decide) only [s1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try pside4
  have s2 := hgpr
  ihave HE := KL $$ Hlen
  ihave ⟨%hsp, Hsp, KS⟩ := pk_emAt_sp $$ HE
  rw [ptsN_eq_bytes 4 (s + 48#64) _]
  xstep Hc with Hsp (v := BitVec.ofNat 32 E1.sp)
  all_goals try (simp (disch := decide) only [s2, s1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try pside4
  ihave HE := KS $$ Hsp
  ihave Hfs := ptsN_of_bytes $$ Hfs
  have c13 : (f4 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; exact pk_sw3264 _
  have c1 : (f4 .GPR)[1]! = BitVec.setWidth 64 (BitVec.ofNat 32 E1.len) := by
    simp (disch := decide) only [hgpr, s2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c5 : (f4 .GPR)[5]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact l5
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; exact h44
  clear s1 s2 l5 h44
  iapply (pk_nest_inc2 hal hn hsl hcfg hrip c5 c4) $$ Hc HC HΦ Lo HV HW HN
  iintro %f5 %⟨hcfg5, hrip5, hn5, hk5, hb5⟩ Lo HV HW HN
  have d3 : (f5 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hb5, c1, pkt_sub2 _ (by omega) (by omega)]; congr 1; omega
  have d13 : (f5 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk5 13 (by decide) (by decide), c13]
  have d5 : (f5 .GPR)[5]! = G0[7]! := by rw [hk5 5 (by decide) (by decide), c5]
  have d4 : (f5 .GPR)[4]! = G0[4]! - 120 := by rw [hk5 4 (by decide) (by decide), c4]
  clear hk5 hb5 c1 c13 c5 c4 hrip hcfg
  have hcfg := hcfg5
  have hrip := hrip5
  clear hrip5 hcfg5
  generalize hG5 : f5 .GPR = G5 at *
  -- the middle operand
  xstep Hc
  have s1 := hgpr
  xstep Hc
  ihave HPs : pStX G0[7]! src bs s E1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX lvCs
    rw [← hE1]
    simp only [eoe_nc, eoe_ni, eoe_nl, pk_eb_nc, pk_eb_ni, pk_eb_nl]
    iframe
  iapply (pk_ppi (prec := 1) (by omega) hn5 hal hsl hbs hsrc (a := 0x4033e1#64) (by decide)
    hcfg hrip (by ppk d4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact d5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      first | rfl | decide) ok1.2.1)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f6 %e3 %⟨⟨hcfg6, hrip6, h46, hk6⟩, hok3⟩ Lo HW HGl HV HPs HN
  have u3 : (f6 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hk6 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact d3
  have u5 : (f6 .GPR)[5]! = G0[7]! := by
    rw [hk6 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact d5
  have u13 : (f6 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk6 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact d13
  clear hk6 s1 hrip hcfg d3 d5 d13 d4
  have hcfg := hcfg6
  have hrip := hrip6
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip6 hcfg6
  iapply (pk_nest_dec (a := 0x4033e6#64) (by simp) hcfg hrip u5 hn5) $$ Hc HN
  iintro %f7 %⟨hcfg7, hrip7, hg7⟩ HN
  rw [← hg7] at u3 u5 u13 h46
  clear hg7 hrip hcfg
  have hcfg := hcfg7
  have hrip := hrip7
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip7 hcfg7
  generalize hG7 : f7 .GPR = G7 at *
  -- `expect(c, ":")`
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have c6 : (f7 .GPR)[6]! = 0x418151#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have c7 : (f7 .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact u5
  have c4 : (f7 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact h46
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pk_expect (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [58]) hpm hal hn hsl hbs hsrc (by decide) (a := 0x4033f5#64) (by decide) hcfg hrip c4 c7
    (by rw [c6]; decide)
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8⟩ Lo HV HW HT
  have v3 : (f8 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hk8 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact u3
  have v5 : (f8 .GPR)[5]! = G0[7]! := by
    rw [hk8 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact u5
  have v13 : (f8 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk8 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact u13
  clear hk8 s1 hrip hcfg u3 u5 u13 h46 c4 c6 c7 M
  have hcfg := hcfg8
  have hrip := hrip8
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip8 hcfg8
  generalize hG8 : f8 .GPR = G8 at *
  -- `JMP` with its placeholder
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  iapply (pk_eoe (e := e3) (op := 33) (pops := 0) (pushes := 0) hal hn hsl (a := 0x403406#64)
    (by decide) hcfg hrip (by ppk h48)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact v5)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by decide) (Nat.zero_le _) (by decide)) $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f9 %⟨⟨hcfg9, hrip9, h49, hk9⟩, -⟩ Lo HV HW Hfs HE
  have w3 : (f9 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hk9 3 (by decide)]
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact v3
  have w5 : (f9 .GPR)[5]! = G0[7]! := by
    rw [hk9 5 (by decide)]
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact v5
  have w13 : (f9 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk9 13 (by decide)]
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact v13
  clear hk9 s1 s2 s3 hrip hcfg v3 v5 v13 h48
  have hcfg := hcfg9
  have hrip := hrip9
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip9 hcfg9
  generalize hG9 : f9 .GPR = G9 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [w5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := e3.emitOpEffect 33 0 0) hal hn hsl (a := 0x403417#64) (by decide)
    hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h49)
  rw [show (f9 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f9 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f10 %⟨hcfg10, hrip10, h410, hk10⟩ Lo HV HW HE
  have x3 : (f10 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hk10 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact w3
  have x5 : (f10 .GPR)[5]! = G0[7]! := by
    rw [hk10 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact w5
  have x13 : (f10 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk10 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact w13
  clear hk10 s1 hrip hcfg M w3 w5 w13 h49
  have hcfg := hcfg10
  have hrip := hrip10
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip10 hcfg10
  generalize hG10 : f10 .GPR = G10 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [x5])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have M := pk_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := (e3.emitOpEffect 33 0 0).emitByte 255#8) hal hn hsl (a := 0x403428#64) (by decide)
    hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h410)
  rw [show (f10 .GPR)[7]! = s by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self],
    show (f10 .GPR)[6]!.setWidth 8 = 255#8 by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f11 %⟨hcfg11, hrip11, h411, hk11⟩ Lo HV HW HE
  have y3 : (f11 .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 (e.len + 1) := by
    rw [hk11 3 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact x3
  have y5 : (f11 .GPR)[5]! = G0[7]! := by
    rw [hk11 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact x5
  have y13 : (f11 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 E1.sp := by
    rw [hk11 13 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact x13
  clear hk11 s1 hrip hcfg M x3 x5 x13 h410
  have hcfg := hcfg11
  have hrip := hrip11
  try simp only [BitVec.reduceAdd] at hrip
  clear hrip11 hcfg11
  -- the inline patch, then the `else` operand
  generalize hE3 : ((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8 = E3
  have hl3 : E3.len = e3.len + 3 := by subst hE3; simp only [emitByte_len, emitOpEffect_len]
  ihave ⟨%hb3, HE⟩ := emAt_ok $$ HE
  have ok13 := ok1.trans hok3
  have hka : e.len + 1 + 1 < e3.len := ok13.2.1.key_lt (List.mem_cons_self ..)
  have hsp0 : E1.sp = e0.sp := by have := ok1.2.2.1; omega
  have ok4 := tern_ok2 ok1 hok3 (by rw [hE3]; exact hb3.1)
  rw [hE3, ← hsp0] at ok4
  iapply (pk_tpatch (E := E) (Φ := Φ) (e := E3) (a' := e.len + 1) (sp0 := E1.sp) (by omega) hsp
    hcfg hrip y5 y3 y13) $$ Hc Hfs HE
  iintro %f12 %⟨hcfg12, hrip12, hk12, h1212⟩ Hfs HE
  have z4 : (f12 .GPR)[4]! = G0[4]! - 120 := by
    rw [hk12 4 (by decide) (by decide) (by decide) (by decide)]; exact h411
  have z5 : (f12 .GPR)[5]! = G0[7]! := by
    rw [hk12 5 (by decide) (by decide) (by decide) (by decide)]; exact y5
  have z12 : (f12 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (e3.len + 1) := by
    rw [h1212]; congr 1; omega
  rw [hsp0] at ok4
  iapply (pk_tern2 (a := e3.len + 1) hal hn hsl hbs hsrc ok4 (by rw [pkt_len]; omega)
    hcfg12 hrip12 z4 z5 z12) $$ HP HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  unfold pStX lvCs
  rw [← hE3, hsp0]
  simp only [Em.patch_nc, Em.patch_ni, Em.patch_nl, pkt_setSp_nc, pkt_setSp_ni, pkt_setSp_nl,
    eoe_nc, eoe_ni, eoe_nl, pk_eb_nc, pk_eb_ni, pk_eb_nl]
  iframe

end

end SafeJIT.X86.Sep
