/-
`primary_postfix` (`0x402620`): the calls of `emit_op_effect` and `emit_byte`, and the end of
an array literal `[e1, ..., em]` (`0x402c81`).
-/
import SafeJIT.X86.Sep.CompPPE
import SafeJIT.X86.Sep.Intf.CompOps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

section eoe
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_op_effect(c, op, pops, pushes)` from the body. -/
theorem pp_eoe {e : Em} {op pops pushes : Nat} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x401a80#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ ppLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ e.sp - pops + pushes ≤ 30000⌝ -∗ ppLo G0 n -∗ cpVarsF fa -∗
        rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitOpEffect op pops pushes) -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW Hfs HE K
  have hm : 232 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 232 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (op := op) (pops := pops) (pushes := pushes)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact h6) (by rw [hk' 2 (by decide)]; exact h2)
    (by rw [hk' 1 (by decide)]; exact h1) hop hpo hpu
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1856) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%hb, Hsp, HW, HV, Hfs, HE⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 232)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hb⟩ Lo HV HW Hfs HE
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end eoe

section eb
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `emit_byte(fs, b)` from the body. -/
theorem pp_eb {e : Em} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4019c0#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ ppLo G0 n -∗ cpVarsF fa -∗
      rtWorld -∗ emAt (f .GPR)[7]! e -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗
        emAt (f .GPR)[7]! (e.emitByte ((f .GPR)[6]!.setWidth 8)) -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Lo HV HW HE K
  have hm : 228 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 228 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (e := e) hcfg' hrip' rfl (by rw [h4']; bv_omega)
    (by rw [h4']; bv_omega)
  rw [h4', hk' 7 (by decide), hk' 6 (by decide)] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1824) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ HV Hsp HW HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, HE⟩ Hr
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 228)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo HV HW HE
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end eb

private theorem ppf_eff_arr {m : Nat} (h : m < 65536) : effOf 38 (Em.u16b m) = (m, 1) := by
  simp [effOf, FnCode.effect, FnCode.byte, FnCode.u16, Em.u16b, Op.NEW_ARRAY, Op.CALL, Op.CONST,
    Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE,
    Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP]
  omega

theorem ppf_sw32 (x : BitVec 64) : ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 := by
  bv_decide

theorem ppf_sw8 {x : BitVec 64} {m : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 m) :
    ((x.setWidth 8).setWidth 64).setWidth 8 = BitVec.ofNat 8 m := by
  have k : ((x.setWidth 8).setWidth 64).setWidth 8 = (x.setWidth 32).setWidth 8 := by bv_decide
  rw [k, h]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

theorem ppf_hi {x : BitVec 64} {m : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 m) (hm : m ≤ 30000) :
    ((BitVec.extractLsb' 8 8 ((x.setWidth 32).setWidth 64)).setWidth 64).setWidth 8 =
      BitVec.ofNat 8 (m / 256) := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem ppf_m_le {e : Em} {m : Nat} (hok : ExprOk e0 e opn m) : m ≤ 30000 ∧ m ≤ e.sp := by
  have := hok.2.1; have := hok.2.2.1; unfold Em.Inv at *; omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402c81`: `expect(c, "]")`, emit `NEW_ARRAY m` and go to the join point. -/
theorem pp_arr_end (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {m : Nat}
    (hok : ExprOk e0 e opn m) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402c81#64)
    (h3 : (f .GPR)[3]! = G0[7]!) (h4 : (f .GPR)[4]! = G0[4]! - 120)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_rbrack_ro (by decide) $$ HC
  have ⟨hm3, hme⟩ := ppf_m_le hok
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x418421#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact h4
  have M := pp_expect (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [93]) hpm hal hn hsl hbs hsrc (by decide) (a := 0x402c89#64) (by decide) hcfg hrip c4 c7
    (by rw [c6]; decide)
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hk2 j hj]; simp only [hgpr, s1]; repeat rw [ppcs_set hj (by decide)]
  have g3 : (f2 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), h3]
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by rw [hk 12 (by decide), h12]
  clear hk2 c6 c7 c4 M s1 hk
  clear hrip hcfg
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
  have b12 : (G2[12]!).setWidth 32 = BitVec.ofNat 32 m := g12
  have c2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 m := by
    simp (disch := decide) only [hgpr, s1, gpr32, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [ppf_sw32]; exact b12
  have c1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 1 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have c6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 38 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have c7 : (f2 .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3
  have c4 : (f2 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h42
  iapply (pp_eoe (s := s) (e := e) (op := 38) (pops := m) (pushes := 1) hal hn hsl
    (a := 0x402c9e#64) (by decide) hcfg hrip c4 c7 c6 c2 c1 (by decide) hme (by decide))
    $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ Lo HV HW Hfs HE
  have k3 : ∀ j ∈ calleeSaved, (f3 .GPR)[j]! = G2[j]! := by
    intro j hj; rw [hk3 j hj]; simp only [hgpr, s3, s2, s1]; repeat rw [ppcs_set hj (by decide)]
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [k3 3 (by decide), g3]
  have g312 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by rw [k3 12 (by decide), g12]
  clear hk3 c1 c2 c4 c6 c7 s1 s2 s3 hrip hcfg
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g33])
  all_goals try mside
  have s1 := hgpr
  xstep Hc
  have b0 : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 m := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ppf_sw8 g312
  have c7 : (f3 .GPR)[7]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := pp_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := e.emitOpEffect 38 m 1) hal hn hsl (a := 0x402cae#64) (by decide) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h43)
  rw [c7, b0] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Lo HV HW HE
  have k4 : ∀ j ∈ calleeSaved, (f4 .GPR)[j]! = G3[j]! := by
    intro j hj; rw [hk4 j hj]; simp only [hgpr, s1]; repeat rw [ppcs_set hj (by decide)]
  have g43 : (f4 .GPR)[3]! = G0[7]! := by rw [k4 3 (by decide), g33]
  have g412 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by rw [k4 12 (by decide), g312]
  clear hk4 c7 b0 M s1 hrip hcfg
  have hcfg := hcfg4
  have hrip := hrip4
  simp only [BitVec.reduceAdd] at hrip
  clear hrip4 hcfg4
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  have s1 := hgpr
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g43])
  all_goals try mside
  have s2 := hgpr
  xstep Hc
  have b1 : (f4 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (m / 256) := by
    simp (disch := decide) only [hgpr, gpr32, hG4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ppf_hi g412 hm3
  have c7 : (f4 .GPR)[7]! = s := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := pp_eb (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (e := (e.emitOpEffect 38 m 1).emitByte (BitVec.ofNat 8 m)) hal hn hsl (a := 0x402cc0#64)
    (by decide) hcfg hrip (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h44)
  rw [c7, b1] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ Hc HC HΦ Lo HV HW HE
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Lo HV HW HE
  have g53 : (f5 .GPR)[3]! = G0[7]! := by
    rw [hk5 3 (by decide)]; simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]
    exact g43
  rw [show (((e.emitOpEffect 38 m 1).emitByte (BitVec.ofNat 8 m)).emitByte
    (BitVec.ofNat 8 (m / 256))) = e.emitIns 38 m 1 (Em.u16b m) from rfl]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok2 := oins_ok (op := 38) (po := m) (pu := 1) (args := Em.u16b m) hok (by decide)
    (by decide) rfl (ppf_eff_arr (by omega)) (by omega) hb2.2 hb2.1 (by onop) (by onop) (by onop)
  have ok3 : ExprOk e0 (e.emitIns 38 m 1 (Em.u16b m)) opn 1 := by simpa using ok2
  clear hrip hcfg
  have hcfg := hcfg5
  have hrip := hrip5
  simp only [BitVec.reduceAdd] at hrip
  clear hrip5 hcfg5
  xstep Hc
  unfold lvCs
  icases Hcs with ⟨%cs, %hcs, Hcs⟩
  iapply (pp_k0 ok3 hcfg hrip (by ppk g53) (by ppk h45)) $$ Hc IH HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  unfold pStX lvCs
  rw [emitIns_nc, emitIns_ni, emitIns_nl]
  iframe HT Hfs HE Hlc
  iexists _
  iframe Hcs
  ipureintro; exact hcs

end

end SafeJIT.X86.Sep
