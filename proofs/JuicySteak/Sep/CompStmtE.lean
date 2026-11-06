import JuicySteak.Sep.CompStmtD

/-! # `statement_inner`: `loop_body` and the `while` statement -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- A `Loop`'s fields at `p` (off the chain). -/
def lpS (p : Addr) (l : Lp) : IP :=
  iprop((∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx) ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
    (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
    plAt (p + 32#64) (pl32 l.co))

section lb
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `loop_body(c, loop)` (`40004178`): push the loop, compile the body at nesting `n + 1`, pop
the loop. -/
theorem st_lb {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} {ct : Option Nat}
    (hy10 : y 10 = x 10) (hy11 : y 11 = x 2 - 160)
    (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 (⟨x 2 - 160, ct, [], []⟩ :: L1)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      tlAt s tb -∗ lpAt s L1 -∗ cxX (x 10) -∗ lpS (x 2 - 160) ⟨x 2 - 160, ct, [], []⟩ -∗
      (∀ w g' e2 ls' l' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧
          StE e1 e2 B1 (⟨x 2 - 160, ct, [], []⟩ :: L1) (l' :: L2) ∧ (l'.ct.isSome → l'.co = [])⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗ lpS (x 2 - 160) l' -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004178#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have hle := stW_le n tb
  have h3 := ppW_ge n
  unfold STI lpS
  iintro #HS #HC #HΦ #Hb Hlo HW HG HV HP HN HTl HLp HX ⟨⟨%nx0, Q0⟩, Q8, Q12, QB, QC⟩ K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L1).1 $$ HLp
  have hS : stW (n + 1) tb + 144 ≤ stW n tb := by unfold stW ppW; omega
  have h1' := stW_ge (n + 1) tb
  have h3' := ppW_ge (n + 1)
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb + 4) (by omega) hsl).1 $$ Hlo
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
    (b := x 2 - 448) (stW (n + 1) tb) 4 (by bv_omega)).1 $$ Hs
  simp only [slots]
  ihave ⟨⟨%a0, A0⟩, ⟨%a1, A1⟩, ⟨%a2, A2⟩, ⟨%a3, A3⟩, -⟩ := H4
  sl_step Hc with Hfs
  all_goals try (rw [hy10]; done)
  sl_step Hc
  sl_step Hc with A0
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HH
  all_goals try bv_omega
  sl_step Hc with HN
  all_goals try (rw [hy10]; done)
  sl_step Hc with A3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with A2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with A1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with Q0
  all_goals try (rw [hy11]; done)
  sl_step Hc
  sl_step Hc with HH
  all_goals try bv_omega
  sl_step Hc with HN
  all_goals try (rw [hy10]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    ihave ⟨Hs, H180⟩ := (slots_split_top (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
      (b := x 2 - 448 - 1440) (k := stW (n + 1) tb) 180 (by omega) (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 372 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by omega) (by decide) (by decide) (by decide)
      $$ HC HV [H180] HW HΦ
    rw [← hw]; sl_simp; rw [hy2, show x 2 - 416 + 18446744073709551584#64 - 1440 = x 2 - 448 - 1440 by bv_omega]
    iexact H180
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers y z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers y y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved))
  have z2 : z 2 = x 2 - 448 := by rw [← hz]; sl_simp; rw [hy2]; bv_omega
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact hy10
  have z8 : z 8 = x 10 := by rw [← hz]; sl_simp; exact hy10
  have z9 : z 9 = x 2 - 160 := by rw [← hz]; sl_simp; exact hy11
  have z18 : z 18 = 24576#64 := by rw [← hz]; sl_simp
  have z1 : z 1 = 0x400041c8#64 := by rw [← hz]; sl_simp
  have hEz : pEnv z src bs s (stW (n + 1) tb) :=
    ⟨by rw [zA 0 (by decide)]; exact hy0, by rw [zA 3 (by decide)]; exact hy3,
      by rw [z2]; bv_omega, by rw [z2]; bv_omega, by rw [z10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  have hI' : e1.Inv (B1 ++ chOpn (⟨x 2 - 160, ct, [], []⟩ :: L1) e1.sp) := by
    rw [chOpn_cons]; exact hI
  iapply HS $$ %z %g %Φ %pm %fa %fn %src %bs %s %e1 %B1 %(Lp.mk (x 2 - 160) ct [] [] :: L1) %ls
    %(n + 1) %tb %⟨hEz, by omega, hI', hC⟩ HC HΦ Hb [Hs] HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl
    [HH Q0 Q8 Q12 QB QC HCh] [HX] [K Hlo A0 A1 A2 A3]
  · rw [z2, show x 2 - 448 - BitVec.ofNat 64 (8 * stW (n + 1) tb) =
      x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)) by bv_omega]; iexact Hs
  · rw [z10]; iapply pSt_eq.2; iframe; simp only [psRest]; iframe
  · rw [z10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  · iapply (lpAt_eq _ _).2; iexists (x 2 - 160)
    rw [hy11]; iframe HH
    iapply (lpChain_cons _ _ _).2; isplitr
    · ipureintro; refine ⟨rfl, by bv_omega, by bv_omega, fun _ => rfl⟩
    iexists h; iframe
  · rw [z10]; iexact HX
  iintro %w %g' %e2 %ls' %L' %⟨hc, hg, hok⟩ Hs HW HG HV HP HN HTl HLp HX
  rw [z10, z1, z2, show (0x400041c8#64 : BitVec 64) &&& 18446744073709551614#64 = 0x400041c8#64 by rfl]
  obtain ⟨hext, hsp', hInv, hmap⟩ := hok
  cases L' with
  | nil => simp at hmap
  | cons l' L2 =>
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hhd, hmap⟩ := hmap
  have hla : l'.a = x 2 - 160 := congrArg Prod.fst hhd
  have hlc : l'.ct = ct := congrArg Prod.snd hhd
  have w2 : w 2 = x 2 - 448 := by rw [hc 2 (by decide)]; exact z2
  have w8 : w 8 = x 10 := by rw [hc 8 (by decide)]; exact z8
  have w9 : w 9 = x 2 - 160 := by rw [hc 9 (by decide)]; exact z9
  have w18 : w 18 = 24576#64 := by rw [hc 18 (by decide)]; exact z18
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h', HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
  ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h' l' L2).1 $$ HCh
  rw [ha, hla]
  sl_step Hc with HN
  all_goals try (rw [w8]; done)
  sl_step Hc with Hfs
  all_goals try (rw [w8]; done)
  sl_step Hc with P0
  all_goals try (rw [w9]; bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [w8]; done)
  sl_step Hc with A3
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with A2
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc with HH
  all_goals try (rw [w18]; bv_omega)
  sl_step Hc with A1
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with A0
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hcl : Clobbers y u callerSaved := by
    intro i hi
    have hne : i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hi (by decide)
    rw [← hu]; simp only [updX]
    by_cases e2 : i = 2; · subst e2; simp; rw [w2, hy2]; bv_omega
    by_cases e18 : i = 18; · subst e18; simp
    by_cases e9 : i = 9; · subst e9; simp
    by_cases e8 : i = 8; · subst e8; simp
    by_cases e1 : i = 1; · subst e1; simp
    simp [e2, e18, e9, e8, e1, hne]
    rw [hc i hi, zA i (by simp [callerSaved] at hi ⊢; omega)]
  iapply K $$ %u %g' %e2 %ls' %l' %L2
    %⟨hcl, hg, ⟨hext, hsp', hInv, by simp only [List.map_cons, hhd, hmap]⟩, hco⟩
    [Hlo Hs A0 A1 A2 A3] HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl [HH Hr] HX [P0 P8 P12 PB PC]
  · iapply (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb + 4) (by omega) hsl).2; iframe Hlo
    iapply (slots_split (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
      (b := x 2 - 448) (stW (n + 1) tb) 4 (by bv_omega)).2
    isplitl [Hs]
    · rw [show x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)) =
        x 2 - 448 - BitVec.ofNat 64 (8 * stW (n + 1) tb) by bv_omega]; iexact Hs
    simp only [slots]
    isplitl [A0]; · iexists _; iexact A0
    isplitl [A1]; · iexists _; iexact A1
    isplitl [A2]; · iexists _; iexact A2
    isplitl [A3]; · iexists _; iexact A3
    iempintro
  · iapply pSt_eq.2; iframe; simp only [psRest]; iframe
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  · iapply (lpAt_eq _ _).2; iexists nx; iframe
  · iframe

end lb

end JuicySteak.Sep
