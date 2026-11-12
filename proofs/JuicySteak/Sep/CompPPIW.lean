/-
`parse_prec_inner`: its calls, with the stack below its frame carved for the callee.
-/
import JuicySteak.Sep.CompPPI
import JuicySteak.Sep.CompPPId

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hals hbs hsrc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The recursive call `parse_prec_inner(c, prec)` at nesting `n + 1`. -/
theorem pi_call {y g : Nat → BitVec 64} {e1 : Em} {opn1 : List (Nat × Nat)} {ls : List Loc}
    {prec : Nat} (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (hy11 : y 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn1 : n < 1000) (hI : e1.Inv opn1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) (n + 1) -∗
      (∀ y' g' e2, ⌜Clobbers y y' callerSaved ∧ FKeep g g' ∧ ExprOk e1 e2 opn1 1⌝ -∗ piLo x n -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls -∗ nestAt (x 10) (n + 1) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner#64, y, g⟩) {{ Φ }} := by
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have h1 := ppW_ge n
  unfold PPI
  iintro #HC #HΦ #Hb #HPI Hlo HW HG HV HP HN K
  ihave ⟨H20, Hs⟩ := (piLo_ppi (by omega) hsl).1 $$ Hlo
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal, hals, hbs,
      hsrc.1, hsrc.2⟩
  iapply HPI $$ %y %g %Φ %pm %fa %fn %src %bs %s %e1 %opn1 %ls %(n + 1) %prec
    %⟨hE, hy11, hp, by omega, hI⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN] [K H20]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  simp only [ppiK]
  iintro %y' %g' %e2 %hok Hs HW HG HV HP HN
  iapply K $$ %y' %g' %e2 %hok [H20 Hs] HW HG HV [HP] [HN]
  · iapply (piLo_ppi (by omega) hsl).2; iframe H20; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op_effect(c, op, pops, pushes)` from the body. -/
theorem pi_eoe {y g : Nat → BitVec 64} {e1 : Em} {op pops pushes : Nat}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = BitVec.ofNat 64 op) (h12 : y 12 = BitVec.ofNat 64 pops)
    (h13 : y 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e1.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ e1.sp - pops + pushes ≤ 30000⌝ -∗ piLo x n -∗ rtWorld -∗
        cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.emitOpEffect op pops pushes) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (pi_carve 190 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op(c, op)` from the body. -/
theorem pi_eop {y g : Nat → BitVec 64} {e1 : Em} {op : Nat}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ e1.sp - cPops op + cPushes op ≤ 30000⌝ -∗ piLo x n -∗
        rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e1.emitOpEffect op (cPops op) (cPushes op)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (pi_carve 190 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_byte(c->fs, b)` from the body. -/
theorem pi_eb {y g : Nat → BitVec 64} {e1 : Em} {b : BitVec 8}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = s)
    (h11 : (y 11).setWidth 8 = b) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗ emAt s (e1.emitByte b) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hals) $$ HC HΦ HV [Hs] HW [HE] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %y' %hc Hs HW HV HE
  iapply K $$ %y' %hc [Hlo Hs] HW HV [HE]
  · iapply (pi_carve 184 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10, ← h11]; iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `load_lv(c, lv)` from the body. -/
theorem pi_lvl {y g : Nat → BitVec 64} {e1 : Em} {kd : BitVec 32} {i : Nat}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (hk : (y 11).extractLsb' 0 32 = kd) (hi : (y 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hpo : kd = 3#32 → 2 ≤ e1.sp) (hp4 : kd = 4#32 → 1 ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ lvCs s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (lvLoad e1 kd i) -∗ lvCs s (lvLoad e1 kd i) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_lv#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #HPN HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 198 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hk hi hi16 hpo hp4 $$ HC HΦ HPN HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %y' %hc Hs HW HV Hfs HE Hcs
  iapply K $$ %y' %hc [Hlo Hs] HW HV [Hfs] HE Hcs
  · iapply (pi_carve 198 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `increment(c, lv, b, pre)` from the body. -/
theorem pi_inc {y g : Nat → BitVec 64} {e1 : Em} {opn1 : List (Nat × Nat)} {kd : BitVec 32}
    {i b : Nat} {pre : Bool}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (hk : (y 11).extractLsb' 0 32 = kd) (hi : (y 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hk4 : kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32)
    (hb : b ≤ 1) (h12 : y 12 = BitVec.ofNat 64 b) (h13 : y 13 = if pre then 1#64 else 0#64)
    (hI : e1.Inv opn1) (hl : kd = 1#32 → i < e1.nlocals) (hg : kd = 2#32 → i < 4096)
    (h3 : kd = 3#32 → 2 ≤ e1.sp) (h4 : kd = 4#32 → 1 ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ lvCs s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ kd ≠ 0#32 ∧ IncB e1 kd i b pre⌝ -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (incr e1 kd i b pre) -∗ lvCs s (incr e1 kd i b pre) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&increment#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #HPN HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 206 (by omega) hsl).1 $$ Hlo
  iapply increment_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hk hi hi16 hk4 hb h12 h13 hI hl hg h3 h4 $$ HC HΦ HPN HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hk0 %hB %y' %hc Hs HW HV Hfs HE Hcs
  iapply K $$ %y' %⟨hc, hk0, hB⟩ [Hlo Hs] HW HV [Hfs] HE Hcs
  · iapply (pi_carve 206 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `expect(c, s)` with `s` in the read-only image, from the body. -/
theorem pi_exp {y g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ y' g', ⌜Clobbers y y' callerSaved ∧ FKeep g g'⌝ -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (pi_carve 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm (by rw [h11]; unfold postTextLen at hj; bv_omega)
    (by have := congrArg List.length himg; simp [postText_length, postTextLen] at this; omega) hsrc $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %y' %g' %hc Hs HW HV HT
    iapply K $$ %y' %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (pi_carve 202 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `primary_postfix(c)` from the body, at the same nesting. -/
theorem pi_pp {y g : Nat → BitVec 64} {e1 : Em} {opn1 : List (Nat × Nat)} {ls : List Loc}
    (hy2 : y 2 = x 2 - 192) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (hn : n ≤ 1000) (hI : e1.Inv opn1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      (∀ y' g' e2 kd i, ⌜Clobbers y y' callerSaved ∧ FKeep g g' ∧ ExprOk e1 e2 opn1 (lvW kd) ∧
          LvOk (y' 10) e2 kd i⌝ -∗ □ lvPN kd i -∗ piLo x n -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls -∗ nestAt (x 10) n -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&primary_postfix#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hWl := ppW_le n
  iintro #HC #HΦ #Hb #HPI Hlo HW HG HV HP HN K
  ihave Hs := (piLo_pp hsl).1 $$ Hlo
  have hsl' : 8 * (ppW n - 24) ≤ (y 2).toNat := by rw [hy2]; bv_omega
  iapply pp_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) hsl' (by rw [hy10]; exact hal) hals
    hbs hsrc hn hI $$ HC HΦ Hb HPI [Hs] HW HG HV [HP] [HN] [K]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  simp only [ppK]
  iintro %y' %g' %e2 %kd %i %hok #HPN Hs HW HG HV HP HN
  iapply K $$ %y' %g' %e2 %kd %i %hok HPN [Hs] HW HG HV [HP] [HN]
  · iapply (piLo_pp hsl).2; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

end pi

end JuicySteak.Sep
