/-
`primary_postfix` (`0x402620`): the call's argument loop (head `0x4027fa`) by Löb induction: an
argument `parse_prec_inner(c, 1)` one nesting level deeper (`0x402805`), then `,` or `)`.
-/
import SafeJIT.X86.Sep.CompPPU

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

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402871`: `cur` is `)` (RCX points at its text), or the error. -/
theorem ppv_rpar (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {i m : Nat}
    (hok : ExprOk e0 e opn (1 + m)) (hi : i < 2 ^ 16) {o : Nat} {ln : BitVec 32} {t1 t2 : Tok}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402871#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m)
    (h1 : (f .GPR)[1]! = src + BitVec.ofNat 64 t1.off) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 32#64) src bs t1 -∗
      tokAtX (G0[7]! + 80#64) src bs t2 -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
      emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HF Lo HW HGl HV HL T1 T2 Hfs HE Hcs Hlc HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  generalize hG : f .GPR = Gr at *
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try (rw [h1])
  all_goals try exact (huser t1.off (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  split at hrip
  · iapply (ppr_etail (off := t1.off) (by omega) hbs hsrc hn hal hsl (by simp) hcfg hrip
      (by ppk h4) (by ppk h1)) $$ Hc HC HΦ Hsrc Lo HV HW
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  iapply (ppu_close hal hn hsl hbs hok hi hcfg hrip (by ppk h3) (by ppk h4) (by ppk h5)
    (by ppk h12)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x402805`: an argument, then `,` (the loop head) or `)`. -/
theorem ppv_arg (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} {i m : Nat}
    (hok : ExprOk e0 e opn (1 + m)) (hi : i < 2 ^ 16)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402805#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      □ ppCL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 i -∗
      ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP #HL HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  iapply (pp_nest_inc hal hn hsl (a := 0x402805#64) (b := 0x40281f#64) (by simp) hcfg hrip
    h3 h4) $$ Hc HC HΦ Lo HV HW HN
  iintro %f3 %⟨hcfg3, hrip3, hn1, hk3⟩ Lo HV HW HN
  have g33 : (f3 .GPR)[3]! = G0[7]! := by rw [hk3 3 (by decide)]; exact h3
  have g34 : (f3 .GPR)[4]! = G0[4]! - 120 := by rw [hk3 4 (by decide)]; exact h4
  have g35 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by rw [hk3 5 (by decide)]; exact h5
  have g312 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by
    rw [hk3 12 (by decide)]; exact h12
  clear hrip hcfg hk3 h3 h4 h5 h12
  have hcfg := hcfg3
  have hrip := hrip3
  clear hrip3 hcfg3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  iapply (pp_ppi (src := src) hn1 hal hsl hbs hsrc (a := 0x402827#64) (by decide) hcfg hrip
    (by pprr g34) (by pprr g33) (by pprr rfl) hok.2.1) $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f4 %e' %⟨⟨hcfg4, hrip4, h44, hk4⟩, hok4⟩ Lo HW HGl HV HPs HN
  have ok5 : ExprOk e0 e' opn (1 + (m + 1)) := by
    have := hok.trans hok4; rwa [show 1 + m + 1 = 1 + (m + 1) by omega] at this
  obtain ⟨hm3, -⟩ := ppf_m_le ok5
  have g43 : (f4 .GPR)[3]! = G0[7]! := by rw [hk4 3 (by decide)]; pprr g33
  have g45 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hk4 5 (by decide)]; pprr g35
  have g412 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by
    rw [hk4 12 (by decide)]; pprr g312
  replace hrip4 : f4 .RIP = 0x40282c#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hcfg hrip g33 g34 g35 g312 hG3
  have hcfg := hcfg4
  have hrip := hrip4
  clear hrip4 hcfg4
  generalize hG4 : f4 .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL', T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [g43]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  have c3 : (f4 .GPR)[3]! = G0[7]! := by pprr g43
  have c4 : (f4 .GPR)[4]! = G0[4]! - 120 := by pprr h44
  have c5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by pprr g45
  have c12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by pprr g412
  clear hgpr
  iapply (pp_nest_dec (a := 0x40282f#64) (by simp) hcfg hrip c3 hn1) $$ Hc HN
  iintro %f5 %⟨hcfg5, hrip5, hg5⟩ HN
  rw [← hg5] at c3 c4 c5 c12
  clear hrip hcfg
  have hcfg := hcfg5
  have hrip := hrip5
  simp only [BitVec.reduceAdd] at hrip
  clear hrip5 hcfg5
  generalize hG5 : f5 .GPR = G5 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · -- a punctuator: `,` or `)`
    have d3 : (f5 .GPR)[3]! = G0[7]! := by ppk c3
    have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
    have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
    ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
    rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
    xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
    all_goals try (rw [d3])
    all_goals try (rw [c3])
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (exact hdat.readable4 hfit rfl)
    ihave N1 := ptsN_of_bytes $$ N1
    rw [← q48]
    have d3 : (f5 .GPR)[3]! = G0[7]! := by pprr d3
    rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
    xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
    all_goals try (rw [d3])
    all_goals try (rw [c3])
    all_goals try (pside)
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
    ihave X1 := ptsN_of_bytes $$ X1
    rw [← q40]
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    have b12 : (f5 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 m := by ppk c12
    xstep Hc
    have r1 : (f5 .GPR)[1]! = src + BitVec.ofNat 64 t1.off := by pprr rfl
    have r12 : (f5 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (m + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        gpr32]
      exact ppg_inc b12 (by omega)
    have r3 : (f5 .GPR)[3]! = G0[7]! := by pprr d3
    have r4 : (f5 .GPR)[4]! = G0[4]! - 120 := by pprr (show G5[4]! = G0[4]! - 120 by ppk c4)
    have r5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
      pprr (show G5[5]!.setWidth 32 = BitVec.ofNat 32 i by ppk c5)
    clear hgpr
    generalize hG6 : f5 .GPR = G6 at *
    xstep Hc
    xstep Hc
    split at hrip
    · iapply (ppr_etail (off := t1.off) (by omega) hbs hsrc hn hal hsl (by simp) hcfg hrip
        (by ppk r4) (by ppk r1)) $$ Hc HC HΦ Hsrc Lo HV HW
    ihave Hs := lx_cstr $$ Hsrc
    xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
    all_goals try (rw [r1])
    all_goals try exact (huser t1.off (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    xstep Hc
    split at hrip
    · iapply (ppv_rpar hal hn hsl hbs hsrc ok5 hi hcfg hrip (by ppk r3) (by ppk r4) (by ppk r5)
        (by ppk r12) (by ppk r1)) $$ HP HF Lo HW HGl HV HL' T1 T2 Hfs HE Hcs Hlc HN
    ihave HT := cTkX_intro $$ HL' T1 T2
    ihave HPs : pStX G0[7]! src bs s e' ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (ppt_comma hal hn hsl hbs ok5 hcfg hrip (by ppk r3) (by ppk r4) (by ppk r5)
      (by ppk r12)) $$ HP HL HF Lo HW HGl HV HPs HN
  · iapply (ppr_cur_err hbs hsrc hn hal hsl (by simp) hcfg hrip (by ppk c3) (by ppk c4))
      $$ Hc HC HΦ Hsrc Lo HV HW T1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x4027fa`: the loop head: unless `cur` is `)`, another argument (Löb induction). -/
theorem ppv_loop (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {i : Nat} (hi : i < 2 ^ 16) :
    ⊢ □ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
      ppCL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 i := by
  iintro #HP
  iloeb as IH
  iintro %f %e %m %⟨hcfg, hrip, h3, h4, h5, h12, hok⟩ HF Lo HW HGl HV HPs HN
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
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · -- a punctuator: `)`?
    have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
    have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
    rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
    xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
    all_goals try (rw [show Gr[3]! = G0[7]! by ppk h3])
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (exact hdat.readable4 hfit rfl)
    ihave N1 := ptsN_of_bytes $$ N1
    rw [← q48]
    xstep Hc
    xstep Hc
    split at hrip
    · ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
      ihave HT := cTkX_intro $$ HL T1 T2
      ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
      · unfold pStX; iframe
      iapply (ppv_arg hal hn hsl hbs hsrc hok hi hcfg hrip (by ppk h3) (by ppk h4) (by ppk h5)
        (by ppk h12)) $$ HP IH HF Lo HW HGl HV HPs HN
    rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
    xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
    all_goals try (rw [show Gr[3]! = G0[7]! by ppk h3])
    all_goals try (pside)
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
    ihave X1 := ptsN_of_bytes $$ X1
    rw [← q40]
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    have r1 : (f .GPR)[1]! = src + BitVec.ofNat 64 t1.off := by pprr rfl
    ihave Hs := lx_cstr $$ Hsrc
    xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
    all_goals try (rw [r1])
    all_goals try exact (huser t1.off (by simp; omega)).canonical
    all_goals try exact hdat.load1 (by simp; omega)
    all_goals try exact hdat.readable hfit rfl (by simp; omega)
    have r1 : (f .GPR)[1]! = src + BitVec.ofNat 64 t1.off := by pprr r1
    xstep Hc
    split at hrip
    · ihave HT := cTkX_intro $$ HL T1 T2
      ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
      · unfold pStX; iframe
      iapply (ppv_arg hal hn hsl hbs hsrc hok hi hcfg hrip (by ppk h3) (by ppk h4) (by ppk h5)
        (by ppk h12)) $$ HP IH HF Lo HW HGl HV HPs HN
    iapply (ppv_rpar hal hn hsl hbs hsrc hok hi hcfg hrip (by ppk h3) (by ppk h4) (by ppk h5)
      (by ppk h12) (by first | ppk r1 | pprr r1)) $$ HP HF Lo HW HGl HV HL T1 T2 Hfs HE Hcs Hlc HN
  · ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (ppv_arg hal hn hsl hbs hsrc hok hi hcfg hrip (by ppk h3) (by ppk h4) (by ppk h5)
      (by ppk h12)) $$ HP IH HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
