/-
`primary_postfix` (`0x402620`): the array literal `[e1, ..., em]` (`0x402c0b`): the element loop
(`0x402c28`, head `0x402c67`) by Löb induction.
-/
import SafeJIT.X86.Sep.CompPPF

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

/-- The array-literal loop head `0x402c67`, with `m` elements so far (R12D). -/
abbrev ppAL (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(∀ (f : Regs) (e : Em) (m : Nat), ⌜Cfg f ∧ f .RIP = 0x402c67#64 ∧
      (f .GPR)[3]! = G0[7]! ∧ (f .GPR)[4]! = G0[4]! - 120 ∧
      (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m ∧ ExprOk e0 e opn m⌝ -∗
    ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

theorem pp_comma_ro : RoHas 0x418119#64 ([44] ++ [0]) := by decide +kernel

theorem ppg_inc {x : BitVec 64} {m : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 m) (hm : m ≤ 30000) :
    ((x.setWidth 32 + 1#32).setWidth 64).setWidth 32 = BitVec.ofNat 32 (m + 1) := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp; try omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402c28`: an element `parse_prec_inner(c, 1)` (one nesting level deeper), then `,` and the
loop head, or the end `0x402c81`. -/
theorem pp_arr_el (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {m : Nat}
    (hok : ExprOk e0 e opn m) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402c28#64)
    (h3 : (f .GPR)[3]! = G0[7]!) (h4 : (f .GPR)[4]! = G0[4]! - 120)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      □ ppAL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP #HL HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_comma_ro (by decide) $$ HC
  have ⟨hm3, hme⟩ := ppf_m_le hok
  iapply (pp_nest_inc hal hn hsl (a := 0x402c28#64) (b := 0x402c3e#64) (by simp) hcfg hrip
    h3 h4) $$ Hc HC HΦ Lo HV HW HN
  iintro %f3 %⟨hcfg3, hrip3, hn1, hk3⟩ Lo HV HW HN
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide)]; exact h3
  have g34 : (f3 .GPR)[4]! = G0[4]! - 120 := by rw [hk3 4 (by decide)]; exact h4
  have g312 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by rw [hk3 12 (by decide)]; exact h12
  clear hrip hcfg hk3 h3 h4 h12
  have hcfg := hcfg3
  have hrip := hrip3
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have r12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (m + 1) := by
    simp (disch := decide) only [hgpr, gpr32, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ppg_inc g312 hm3
  iapply (pp_ppi (src := src) hn1 hal hsl hbs hsrc (a := 0x402c4a#64) (by decide) hcfg hrip
    (by simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; try exact g34)
    (by simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact g33)
    (by simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    hok.2.1) $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f4 %e' %⟨⟨hcfg4, hrip4, h44, hk4⟩, hok4⟩ Lo HW HGl HV HPs HN
  have g43 : (f4 .GPR)[3]! = G0[7]! := by
    rw [hk4 3 (by decide)]; simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; try exact g33
  have g412 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (m + 1) := by
    rw [hk4 12 (by decide)]; exact r12
  have ok5 := hok.trans hok4
  clear hrip hcfg s1 s2 r12 hk4
  have hcfg := hcfg4
  have hrip := hrip4
  simp only [BitVec.reduceAdd] at hrip
  clear hrip4 hcfg4
  iapply (pp_nest_dec (a := 0x402c4f#64) (by simp) hcfg hrip g43 hn1) $$ Hc HN
  iintro %f5 %⟨hcfg5, hrip5, hg5⟩ HN
  rw [← hg5] at g43 h44 g412
  clear hrip hcfg
  have hcfg := hcfg5
  have hrip := hrip5
  simp only [BitVec.reduceAdd] at hrip
  clear hrip5 hcfg5
  generalize hG5 : f5 .GPR = G5 at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have c6 : (f5 .GPR)[6]! = 0x418119#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have c7 : (f5 .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact g43
  have c4 : (f5 .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne]; try exact h44
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [44]) hpm hal hn hsl hbs (a := 0x402c5e#64) (by decide) hcfg hrip c4 c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f6 .GPR)[j]! = G5[j]! := by
    intro j hj; rw [hk6 j hj]; simp only [hgpr, s1]; repeat rw [ppcs_set hj (by decide)]
  have g63 : (f6 .GPR)[3]! = G0[7]! := by rw [hk 3 (by decide), g43]
  have g612 : (f6 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (m + 1) := by rw [hk 12 (by decide), g412]
  ihave HPs : pStX G0[7]! src bs s e' ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  clear hrip hcfg hk6 hk c6 c7 c4 M s1
  have hcfg := hcfg6
  have hrip := hrip6
  simp only [BitVec.reduceAdd] at hrip
  clear hrip6 hcfg6
  generalize hG6 : f6 .GPR = G6 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_arr_end hal hn hsl hbs hsrc ok5 hcfg hrip (by ppk g63) (by ppk h46) (by ppk g612))
      $$ HP HF Lo HW HGl HV HPs HN
  · iapply HL $$ %f6 %e' %(m + 1) %⟨hcfg, hrip, by ppk g63, by ppk h46, by ppk g612, ok5⟩
      HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402c67`: the loop head: unless `cur` is `]`, another element (Löb induction). -/
theorem pp_arr_loop (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppAL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 := by
  iintro #HP
  iloeb as IH
  iintro %f %e %m %⟨hcfg, hrip, h3, h4, h12, hok⟩ HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH0⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_arr_el hal hn hsl hbs hsrc hok hcfg hrip (by ppk h3) (by ppk h4) (by ppk h12))
      $$ HP IH HF Lo HW HGl HV HPs HN
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try (rw [show Gr[3]! = G0[7]! by ppk h3])
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave N1 := ptsN_of_bytes $$ N1
  rw [← q48]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  split at hrip
  · iapply (pp_arr_el hal hn hsl hbs hsrc hok hcfg hrip (by ppk h3) (by ppk h4) (by ppk h12))
      $$ HP IH HF Lo HW HGl HV HPs HN
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try (rw [show Gr[3]! = G0[7]! by ppk h3])
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  ihave X1 := ptsN_of_bytes $$ X1
  rw [← q40]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try exact (huser t1.off (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  split at hrip
  · iapply (pp_arr_el hal hn hsl hbs hsrc hok hcfg hrip (by ppk h3) (by ppk h4) (by ppk h12))
      $$ HP IH HF Lo HW HGl HV HPs HN
  iapply (pp_arr_end hal hn hsl hbs hsrc hok hcfg hrip (by ppk h3) (by ppk h4) (by ppk h12))
    $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402c0b`: `accept(c, "[")`; if so the array literal, else go on at `0x402cca`. -/
theorem pp_st_arr (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402c0b#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
      ppNx E Φ ra dq' pm' fa src bs s e0 opn ls n G0 0x402cca#64 ((f .GPR).set! 12 0#64) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HPs HN K
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit pp_lbrack_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have c6 : (f .GPR)[6]! = 0x418117#64 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have c7 : (f .GPR)[7]! = G0[7]! := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne]; try exact h4
  have c12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, s2, s1, gpr32, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have M := pp_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (p := pm)
    (w := [91]) hpm hal hn hsl hbs (a := 0x402c16#64) (by decide) hcfg hrip c4 c7
  rw [c6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have hk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = (Gr.set! 12 0#64)[j]! := by
    intro j hj; rw [hk2 j hj]
    by_cases hj12 : j = 12
    · subst hj12
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
      try bv_decide
    · simp only [hgpr, s2, s1]
      rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj12), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hj12)]
      repeat rw [ppcs_set hj (by decide)]
  have g3 : (f2 .GPR)[3]! = G0[7]! := by
    rw [hk 3 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hk 12 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  clear hk2 c6 c7 c4 M s1 s2 c12
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_arr_loop hal hn hsl hbs hsrc) $$ HP %f2 %e0 %0
      %⟨hcfg, hrip, by ppk g3, by ppk h42, by ppk g12, ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩⟩
      HF Lo HW HGl HV HPs HN
  · xstep Hc
    iapply K $$ %f2 %⟨hcfg, hrip, by ppk h42, fun j hj => by ppk (hk j hj)⟩ HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
