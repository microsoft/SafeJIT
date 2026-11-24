/-
`parse_prec_inner` (`0x402e50`): a compound assignment `lv op= e` (`0x402fdd`): `load_lv(c, lv)`,
the right operand at precedence `1` (nested), `emit_op(c, op)`, then `store_lv` (`0x403022`); and
the `DUP`s before it for an element (`0x4035e5`) or a property (`0x4035c9`).
-/
import SafeJIT.X86.Sep.CompPKK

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

section llv
variable [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `pk_llv` on top of `k ≥ lvW kd` values. -/
theorem pkl_llvK {e : Em} {kd : BitVec 32} {i k : Nat} (hal : G0[4]!.toNat % 16 = 8)
    (hn : n ≤ 1000) (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4023e0#64) ∈ pkCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd)
    (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hok : ExprOk e0 e opn k) (hw : lvW kd ≤ k) (hlv : LvC e kd i) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ pkLo G0 n -∗
      rtWorld -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ ExprOk e0 (lvLoad e kd i) opn (k - lvW kd + 1)⌝ -∗ pkLo G0 n -∗
        rtWorld -∗ cpVarsF fa -∗ pStX G0[7]! src bs s (lvLoad e kd i) ls -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hpn Lo HW HV HPs K
  have hm : 241 ≤ ppS n - 16 := by unfold ppS at *; omega
  have hG := pk_G hn hsl
  have hsp := hok.2.2.1
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply (pk_call (E := E) (Φ := Φ) hn hsl 241 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := load_lv_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (kd := kd) (i := i)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact hk) (by rw [hk' 6 (by decide)]; exact hi) hlv.1
    (fun h => by subst h; simp [lvW] at hw; omega)
    (fun h => by subst h; simp [lvW] at hw; omega)
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1928) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hpn Hcs HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, Hfs, HE, Hcs⟩ Hr
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 241)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, pk_lvLoadK_ok hok hw hlv hb1.2 hb1.1⟩ Lo HW HV
    [HT Hfs HE Hcs Hlc]
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]
  · rw [lvLoad_nl]; isplitl [HT]; · iexact HT
    isplitl [Hfs]; · iexact Hfs
    isplitl [HE]; · iexact HE
    isplitl [Hcs]; · iexact Hcs
    iexact Hlc

end llv

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402fdd`: `lv op= e` with the lvalue's `lvW kd` values twice on the stack. -/
theorem pkl_comp (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} {op : Nat} (hok : ExprOk e0 e opn (lvW kd + lvW kd)) (hlv : LvC e kd i)
    (k0 : kd ≠ 0#32) (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (ho : 8 ≤ op) (ho' : op ≤ 26) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402fdd#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ lvPN kd i -∗
      pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #Hpn HF Lo HW HGl HV HPs HN
  icases HF with ⟨H15, H14, H13, H12, H5, H3, Sw, Hl, Hra, K⟩
  generalize hG0 : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) w]
  xstep Hc with Sw (v := w)
  all_goals try (exact canonical_at (user_canonical0 (by simp) huser) (by rw [h4] <;> bv_omega))
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload h4)
  have s1 := hgpr
  xstep Hc
  have a4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]; exact h4
  have a5 : (f .GPR)[5]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]; exact h5
  have a6 : (f .GPR)[6]! = w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
  have a7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s1]
    exact h5
  have a15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]; exact h15
  clear s1 hgpr
  try rw [← bytesOf_qword w]
  ihave Sw := ptsN_of_bytes $$ Sw
  ihave HF : pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w $$ [H15 H14 H13 H12 H5 H3 Sw Hl Hra K]
  · unfold pkFL; iframe
  iapply (pkl_llvK (k := lvW kd + lvW kd) hal hn hsl (a := 0x402fe4#64) (by decide) hcfg hrip a4 a7
    (by rw [a6]; exact hw.1) (by rw [a6]; exact hw.2) hok (by omega) hlv) $$ Hc HC HΦ Hpn Lo HW HV HPs
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, ok1⟩ Lo HW HV HPs
  rw [Nat.add_sub_cancel] at ok1
  have b5 : (f1 .GPR)[5]! = G0[7]! := by rw [hk1 5 (by decide)]; exact a5
  have b15 : (f1 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk1 15 (by decide)]; exact a15
  simp only [BitVec.reduceAdd] at hrip1
  clear hk1 hrip hcfg a4 a5 a6 a7 a15
  iapply (pk_nest_inc hal hn hsl (a := 0x402fe9#64) (b := 0x403003#64)
    (by decide) hcfg1 hrip1 b5 h41)
    $$ Hc HC HΦ Lo HV HW HN
  iintro %f2 %⟨hcfg2, hrip2, hn1, hk2⟩ Lo HV HW HN
  have c4 : (f2 .GPR)[4]! = G0[4]! - 120 := by rw [hk2 4 (by decide), h41]
  have c5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide), b5]
  have c15 : (f2 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk2 15 (by decide), b15]
  clear hk2 hrip1 hcfg1 h41 b5 b15
  have hcfg := hcfg2
  have hrip := hrip2
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  iapply (pk_ppi (prec := 1) (by omega) hn1 hal hsl hbs hsrc (a := 0x40300b#64) (by decide)
    hcfg hrip (by ppk c4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact c5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, hG2]
      all_goals first | rfl | decide) ok1.2.1)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f3 %e' %⟨⟨hcfg3, hrip3, h43, hk3⟩, ok2⟩ Lo HW HGl HV HPs HN
  have d5 : (f3 .GPR)[5]! = G0[7]! := by
    rw [hk3 5 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact c5
  have d15 : (f3 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hk3 15 (by decide)]; simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]
    exact c15
  clear hk3 s1 hrip hcfg
  have hcfg := hcfg3
  have hrip := hrip3
  simp only [BitVec.reduceAdd] at hrip
  clear hrip3 hcfg3
  iapply (pk_nest_dec (a := _) (by simp) hcfg hrip d5 hn1) $$ Hc HN
  iintro %f4 %⟨hcfg4, hrip4, hg4⟩ HN
  clear hrip hcfg
  have hcfg := hcfg4
  have hrip := hrip4
  simp only [BitVec.reduceAdd] at hrip
  clear hrip4 hcfg4
  rw [← hg4] at d5 d15 h43
  clear hg4
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have ok3 := ok1.trans ok2
  obtain ⟨p1, p2⟩ := pk_bin_pp ⟨op, by omega⟩ ho
  simp only at p1 p2
  have hpo : cPops op ≤ e'.sp := by rw [p1]; have := ok3.2.2.1; omega
  have M := pk_eop (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e')
    (op := op) hal hn hsl (a := 0x40301d#64) (by decide) hcfg hrip
    (by ppk h43)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s1,
      vector_set!_getElem!_ne]; exact d5)
    (by
      rw [hgpr]; simp (disch := decide) only [s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [pk_sw3264]; simp only [gpr32, hG4]; exact d15)
    (by omega) hpo
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ Lo HV HW Hfs HE
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  rw [p1, p2] at hb2
  have okB := pk_binK_ok ok3 (by omega) ho ho' hb2.2 hb2.1
  rw [show lvW kd + 1 + 1 - 1 = lvW kd + 1 by omega] at okB
  have hlvB : LvC (e'.emitOpEffect op 2 1) kd i :=
    ⟨hlv.1, hlv.2.1, fun h => by rw [okB.2.2.2.1, ← hok.2.2.2.1]; exact hlv.2.2.1 h, hlv.2.2.2⟩
  have k55 : (f5 .GPR)[5]! = G0[7]! := by
    rw [hk5 5 (by decide)]
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; exact d5
  simp only [BitVec.reduceAdd] at hrip5
  iapply (pkk_tail hpr' hal hn hsl okB hlvB k0 hw hcfg5 hrip5 h45 k55)
    $$ Hc HC HΦ Hpn HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
  rw [p1, p2]
  unfold pStX lvCs
  rw [eoe_nc, eoe_ni, eoe_nl]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4035e5` / `0x4035c9`: the `DUP`s for an element (`eoe(3, 2, 4)`) or a property
(`eoe(2, 1, 2)`), then `0x402fdd`. -/
theorem pkl_dup (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {kd : BitVec 32} {i : Nat}
    {w : BitVec 64} {op : Nat} {a : Addr} (ha : (a = 0x4035e5#64 ∧ kd = 3#32) ∨
      (a = 0x4035c9#64 ∧ kd = 4#32))
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hw : w.extractLsb' 0 32 = kd ∧ w.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (ho : 8 ≤ op) (ho' : op ≤ 26) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op) :
    ⊢ codeAt 0x402e50#64 pkCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ lvPN kd i -∗
      pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 w -∗ pkLo G0 n -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #Hpn HF Lo HW HGl HV HPs HN
  have hsp := hok.2.2.1
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG0 : f .GPR = Gr at *
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [show lvW 3#32 = 2 by decide] at hsp hok
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc
    have M := pk_eoe (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e)
      (op := 3) (pops := 2) (pushes := 4) hal hn hsl (a := 0x4035f7#64) (by decide) hcfg hrip
      (by simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
        exact h5)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by omega) (by omega) (by omega)
    have g4 : (f .GPR)[4]! = G0[4]! - 120 := by
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4
    have g5 : (f .GPR)[5]! = G0[7]! := by
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
    have g15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h15
    iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
    iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ Lo HV HW Hfs HE
    ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
    have okD := pk_dup_ok hok (op := 3) (Or.inr rfl) (by decide) (by omega) hb2.2 hb2.1
    have k5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide)]; exact g5
    have k15 : (f4 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
      rw [hk4 15 (by decide)]; exact g15
    simp only [BitVec.reduceAdd] at hrip4
    clear hk4 hgpr s1 s2 s3 g4 g5 g15 hrip hcfg M
    generalize hG4 : f4 .GPR = G4 at *
    xstep Hc
    iapply (pkl_comp hpr' hal hn hsl hbs hsrc (kd := 3#32)
      (by simpa only [show lvW 3#32 = 2 by decide] using okD)
      ⟨hlv.1, hlv.2.1, fun h => absurd h (by decide), hlv.2.2.2⟩ (by decide) hw ho ho' hcfg hrip
      (by ppk h44) (by ppk k5) (by ppk k15))
      $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
    unfold pStX lvCs
    rw [eoe_nc, eoe_ni, eoe_nl]
    iframe
  · simp only [show lvW 4#32 = 1 by decide] at hsp hok
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc
    have M := pk_eoe (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e)
      (op := 2) (pops := 1) (pushes := 2) hal hn hsl (a := 0x4035db#64) (by decide) hcfg hrip
      (by simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h4)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
        exact h5)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by
        simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, gpr32]
        all_goals first | rfl | decide)
      (by omega) (by omega) (by omega)
    have g5 : (f .GPR)[5]! = G0[7]! := by
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h5
    have g15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
      simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne]; exact h15
    iapply M $$ Hc HC HΦ Lo HV HW Hfs HE
    iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, -⟩ Lo HV HW Hfs HE
    ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
    have okD := pk_dup_ok hok (op := 2) (Or.inl rfl) (by decide) (by omega) hb2.2 hb2.1
    have k5 : (f4 .GPR)[5]! = G0[7]! := by rw [hk4 5 (by decide)]; exact g5
    have k15 : (f4 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
      rw [hk4 15 (by decide)]; exact g15
    simp only [BitVec.reduceAdd] at hrip4
    clear hk4 hgpr s1 s2 s3 g5 g15 hrip hcfg M
    generalize hG4 : f4 .GPR = G4 at *
    xstep Hc
    iapply (pkl_comp hpr' hal hn hsl hbs hsrc (kd := 4#32)
      (by simpa only [show lvW 4#32 = 1 by decide] using okD)
      ⟨hlv.1, hlv.2.1, fun h => absurd h (by decide), hlv.2.2.2⟩ (by decide) hw ho ho' hcfg hrip
      (by ppk h44) (by ppk k5) (by ppk k15))
      $$ Hc HPI HC HΦ Hsrc Hpn HF Lo HW HGl HV [HT Hfs HE Hcs Hlc] HN
    unfold pStX lvCs
    rw [eoe_nc, eoe_ni, eoe_nl]
    iframe

end

end SafeJIT.X86.Sep
