import SafeJIT.RV.Sep.Intf.CompStmtG
import SafeJIT.RV.Sep.Intf.CompFD

set_option linter.unusedSectionVars false

/-! # `statement_inner`: the keyword dispatcher -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.fd_spec.Stmt]
variable [Holds SafeJIT.Sep.st_3544.Stmt]
variable [Holds SafeJIT.Sep.st_373c.Stmt]
variable [Holds SafeJIT.Sep.st_37b8.Stmt]
variable [Holds SafeJIT.Sep.st_395c.Stmt]
variable [Holds SafeJIT.Sep.st_3a84.Stmt]
variable [Holds SafeJIT.Sep.st_3fc0.Stmt]
variable [Holds SafeJIT.Sep.st_406c.Stmt]
variable [Holds SafeJIT.Sep.st_acc.Stmt]
variable [Holds SafeJIT.Sep.st_dflt.Stmt]
variable [Holds SafeJIT.Sep.st_ret.Stmt]
variable [Holds SafeJIT.Sep.st_tail.Stmt]
variable [Holds SafeJIT.Sep.st_vd.Stmt]
theorem stK_cs {x z f g : Nat → BitVec 64} {Φ : Byte → IP} {fa src : Addr} {bs : List Byte}
    {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp} {n : Nat} {tb : BitVec 8}
    (hc : Clobbers x z callerSaved) (h10 : z 10 = x 10) (hF : FKeep f g) :
    stK x f Φ fa src bs s e B L n tb ⊢ stK z g Φ fa src bs s e B L n tb := by
  have z1 : z 1 = x 1 := hc 1 (by decide)
  have z2 : z 2 = x 2 := hc 2 (by decide)
  iintro K %x' %f' %e' %ls' %L' %⟨hc', hF', hS⟩
  rw [z1, z2, h10]
  iapply K $$ %x' %f' %e' %ls' %L' %⟨hc.trans hc', hF.trans hF', hS⟩

omit G HG in
theorem SR.of3 {x z : Nat → BitVec 64} (h : SR3 x z) (h18 : z 18 = x 18) (h19 : z 19 = x 19)
    (h20 : z 20 = x 20) : SR x z :=
  ⟨fun j hj => by
    by_cases a : j = 18
    · subst a; exact h18
    by_cases b : j = 19
    · subst b; exact h19
    by_cases c : j = 20
    · subst c; exact h20
    exact h.1 j (fun hm => hj (by simp [callerSaved] at hm ⊢; omega)),
    h.2.1, h.2.2⟩

omit G HG in
theorem SR.to3 {x z : Nat → BitVec 64} (h : SR x z) : SR3 x z :=
  ⟨h.1.mono fun j hj => by simp [callerSaved] at hj ⊢; omega, h.2.1, h.2.2⟩

section sg
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4058`: `accept(c, "continue")`. -/
theorem st_4058 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xb38#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 1072 (cMsg "continue") continue_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xb48#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  sl_step Hc
  sl_cases hb
  · iapply st_dflt hE hn (v := w) Rw w9 hF' hI $$ HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_406c hE hn (v := w) Rw w9 hF' hI hC $$ HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `3fac`: `accept(c, "break")`. -/
theorem st_3fac {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xa8c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 1040 (cMsg "break") break_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xa9c#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  sl_step Hc
  sl_cases hb
  · iapply st_4058 hE hn (v := w) Rw w9 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_3fc0 hE hn (v := w) Rw w9 hF' hI $$ HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `3a70`: `accept(c, "for")`. -/
theorem st_3a70 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr)) (h20 : v 20 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x550#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h19
  have y20 : y 20 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 1008 (cMsg "for") for_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x560#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = (0x40018000#64 : Addr) := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc
  sl_cases hb
  · iapply st_3fac hE hn (v := w) Rw w9 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_3a84 hE hn (v := w) Rw hF' hI hC w9 w18 w19 w20 $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `3948`: `accept(c, "while")`. -/
theorem st_3948 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr)) (h20 : v 20 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x428#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h19
  have y20 : y 20 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 1000 (cMsg "while") while_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x438#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = (0x40018000#64 : Addr) := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc
  sl_cases hb
  · iapply st_3a70 hE hn (v := w) Rw w9 w18 w19 w20 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_395c hE hn (v := w) Rw hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `37a4`: `accept(c, "if")`. -/
theorem st_37a4 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr)) (h20 : v 20 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x284#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h19
  have y20 : y 20 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 984 (cMsg "if") if_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x294#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = (0x40018000#64 : Addr) := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc
  sl_cases hb
  · iapply st_3948 hE hn (v := w) Rw w9 w18 w19 w20 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_37b8 hE hn (v := w) Rw hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `3728`: `accept(c, "return")`. -/
theorem st_3728 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr)) (h20 : v 20 = (0x40018000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp))
    (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x208#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h19
  have y20 : y 20 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 976 (cMsg "return") return_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x218#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = (0x40018000#64 : Addr) := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc
  sl_cases hb
  · iapply st_37a4 hE hn (v := w) Rw w9 w18 w19 w20 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_373c hE hn (v := w) Rw w9 hF' hI $$ HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `36f0`: `accept(c, "function")`, then restore the frame and tail-call
`function_declaration`. -/
theorem st_36f0 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = (0x40018000#64 : Addr)) (h20 : v 20 = (0x40018000#64 : Addr))
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x1d0#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h19
  have y20 : y 20 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 560 (cMsg "function") function_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x1e0#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = (0x40018000#64 : Addr) := by rw [hc 20 (by decide)]; exact y20
  obtain ⟨wR, w2, w8⟩ := Rw
  sl_step Hc
  sl_cases hb
  · iapply st_3728 hE hn (v := w) ⟨wR, w2, w8⟩ w9 w18 w19 w20 hF' hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  sl_step Hc
  sl_step Hc with S8
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) := by
    rw [← hz]; eclobu wR
  have hCz : Clobbers x z callerSaved := by
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_)
      ?_) ?_) ?_) ?_ <;> rw [← hz] <;> sl_simp
    rw [w2]; bv_omega
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact w8
  have z2 : z 2 = x 2 := hCz 2 (by decide)
  have hEz : pEnv z src bs s (stW n tb) :=
    ⟨by rw [hCz 0 (by decide)]; exact hx0, by rw [hCz 3 (by decide)]; exact hgp,
      by rw [z2]; exact hsp, by rw [z2]; exact hsl, by rw [z10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  ihave Hs := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  ihave Hs := st_join (x := x) hsl $$ [Hlo Hs S9 S8 S1]
  · iframe Hlo Hs; iframe
  ihave K := stK_cs hCz z10 hF' $$ K
  iapply fd_spec hEz hn hI $$ HS HC HΦ Hb [Hs] HW HG HV [HT HP] [HN] HTl HLp [HX] K
  · rw [z2]; iexact Hs
  · rw [z10]; iapply pSt_eq.2; iframe
  · rw [z10]; iexact HN
  · rw [z10]; iexact HX

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `36d0`: `var_declaration(c, 0)`, then restore and `accept(c, ";")`. -/
theorem st_36d0 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (h9 : v 9 = (0x40018000#64 : Addr))
    (h20 : v 20 = x 20) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 46 -∗ (∃ a, sv (x 2 - 48) a) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗ cxX (x 10) -∗
      stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x1b0#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  iintro #HC #HΦ #Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y19 : y 19 = v 19 := by rw [← hy]; sl_simp
  have y20 : y 20 = v 20 := by rw [← hy]; sl_simp
  iapply st_vd hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) hI $$ HC HΦ Hb Hlo HW HG HV HP HN HTl
  iintro %w %g1 %e2 %ls' %⟨hc, hg, X2, I2, hs2⟩ Hlo HW HG HV HP HN HTl
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x1bc#64 by rw [← hy]; sl_simp]
  obtain ⟨wR, w2, w8⟩ := Ry.cs hc
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w19 : w 19 = v 19 := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = v 20 := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc
  sl_step Hc with S18
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz3 : SR3 x z := ⟨by rw [← hz]; eclobu wR, by rw [← hz]; sl_simp; exact w2,
    by rw [← hz]; sl_simp; exact w8⟩
  have Rz : SR x z := SR.of3 Rz3 (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp)
    (by rw [← hz]; sl_simp; rw [w20]; exact h20)
  ihave Hs := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  iapply st_tail hE hn (v := z) Rz (by rw [← hz]; sl_simp; exact w8)
    (by rw [← hz]; sl_simp; rw [w9]; rfl) (hF.trans hg) ⟨X2, hs2, I2, rfl⟩ $$ HC HΦ Hb
    [Hlo Hs S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `3670`: `var_declaration(c, 1)`, then restore and `accept(c, ";")`. -/
theorem st_3670 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (h9 : v 9 = (0x40018000#64 : Addr))
    (h19 : v 19 = x 19) (h20 : v 20 = x 20) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 46 -∗ (∃ a, sv (x 2 - 48) a) -∗ (∃ a, sv (x 2 - 40) a) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗ cxX (x 10) -∗
      stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x150#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  iintro #HC #HΦ #Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y19 : y 19 = v 19 := by rw [← hy]; sl_simp
  have y20 : y 20 = v 20 := by rw [← hy]; sl_simp
  iapply st_vd hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) hI $$ HC HΦ Hb Hlo HW HG HV HP HN HTl
  iintro %w %g1 %e2 %ls' %⟨hc, hg, X2, I2, hs2⟩ Hlo HW HG HV HP HN HTl
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x15c#64 by rw [← hy]; sl_simp]
  obtain ⟨wR, w2, w8⟩ := Ry.cs hc
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w19 : w 19 = v 19 := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = v 20 := by rw [hc 20 (by decide)]; exact y20
  sl_step Hc with S18
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz3 : SR3 x z := ⟨by rw [← hz]; eclobu wR, by rw [← hz]; sl_simp; exact w2,
    by rw [← hz]; sl_simp; exact w8⟩
  have Rz : SR x z := SR.of3 Rz3 (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp; rw [w19]; exact h19)
    (by rw [← hz]; sl_simp; rw [w20]; exact h20)
  ihave Hs := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  iapply st_tail hE hn (v := z) Rz (by rw [← hz]; sl_simp; exact w8)
    (by rw [← hz]; sl_simp; rw [w9]; rfl) (hF.trans hg) ⟨X2, hs2, I2, rfl⟩ $$ HC HΦ Hb
    [Hlo Hs S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `369c`: save `s3`, `accept(c, "let")`, then save `s4` and `accept(c, "const")`. -/
theorem st_369c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (h9 : v 9 = (0x40018000#64 : Addr))
    (h18 : v 18 = (0x40018000#64 : Addr)) (h19 : v 19 = x 19) (h20 : v 20 = x 20) (hF : FKeep f g)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 46 -∗ (∃ a, sv (x 2 - 48) a) -∗ (∃ a, sv (x 2 - 40) a) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗ cxX (x 10) -∗
      stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x17c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  iintro #HS #HC #HΦ #Hb Hlo H46 ⟨%a20, S20⟩ ⟨%a19, S19⟩ S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  rw [h19]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h9
  have y18 : y 18 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp; exact h18
  have y19 : y 19 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp
  have y20 : y 20 = x 20 := by rw [← hy]; sl_simp; exact h20
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 960 (cMsg "let") let_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x190#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = (0x40018000#64 : Addr) := by rw [hc 18 (by decide)]; exact y18
  have w19 : w 19 = (0x40018000#64 : Addr) := by rw [hc 19 (by decide)]; exact y19
  have w20 : w 20 = x 20 := by rw [hc 20 (by decide)]; exact y20
  obtain ⟨wR, w2, w8⟩ := Rw
  sl_step Hc
  sl_cases hb
  · iapply st_36d0 hE hn (v := w) ⟨wR, w2, w8⟩ w9 w20 hF' hI $$ HC HΦ Hb Hlo H46 [S20] S19 S18
      S9 S8 S1 HW HG HV HN HTl HX K [HT HP] HLp
    · iexists _; iexact S20
    · iapply pSt_eq.2; iframe
  sl_step Hc with S20
  all_goals try (rw [w2]; bv_omega)
  rw [w20]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR3 x y2 := ⟨by rw [← hy2]; eclobu wR, by rw [← hy2]; sl_simp; exact w2,
    by rw [← hy2]; sl_simp; exact w8⟩
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ [HT HP]
  · iapply pSt_eq.2; iframe
  iapply st_acc hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact w8) 968 (cMsg "const") const_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy2]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %u %g2 %⟨hc2, hg2⟩ Hlo HW HV HT
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0x1a8#64 by rw [← hy2]; sl_simp]
  have Ru := Ry2.cs hc2
  have hF2 := hF'.trans hg2
  have u9 : u 9 = (0x40018000#64 : Addr) := by rw [hc2 9 (by decide), ← hy2]; sl_simp; exact w9
  have u18 : u 18 = (0x40018000#64 : Addr) := by rw [hc2 18 (by decide), ← hy2]; sl_simp; exact w18
  have u19 : u 19 = (0x40018000#64 : Addr) := by rw [hc2 19 (by decide), ← hy2]; sl_simp; exact w19
  have u20 : u 20 = (0x40018000#64 : Addr) := by rw [hc2 20 (by decide), ← hy2]; sl_simp
  obtain ⟨uR, u2, u8⟩ := Ru
  sl_step Hc
  sl_cases hb2
  · iapply st_36f0 hE hn (v := u) ⟨uR, u2, u8⟩ u9 u18 u19 u20 hF2 hI hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  sl_step Hc
  all_goals try (rw [u2]; bv_omega)
  sl_regs z hz
  iapply st_36d0 hE hn (v := z) ⟨by rw [← hz]; eclobu uR, by rw [← hz]; sl_simp; exact u2,
      by rw [← hz]; sl_simp; exact u8⟩ (by rw [← hz]; sl_simp; exact u9) (by rw [← hz]; sl_simp)
      hF2 hI $$ HC HΦ Hb Hlo H46 [S20] S19 S18 S9 S8 S1 HW HG HV HN HTl HX K [HT HP] HLp
  · iexists _; iexact S20
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `3644`: `accept(c, ";")`, then save `s2` and `accept(c, "var")`. -/
theorem st_3644 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR x v) (hF : FKeep f g)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x124#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R3 := R.to3
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = (0x40018000#64 : Addr) := by rw [← hy]; sl_simp
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 952 (cMsg ";") semi_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x134#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hF' := hF.trans hg
  have w9 : w 9 = (0x40018000#64 : Addr) := by rw [hc 9 (by decide)]; exact y9
  have w18 : w 18 = x 18 := Rw.1 18 (by decide)
  have w19 : w 19 = x 19 := Rw.1 19 (by decide)
  have w20 : w 20 = x 20 := Rw.1 20 (by decide)
  sl_step Hc
  sl_cases hb
  · iapply st_ret hE hn (v := w) Rw hF' (StE.refl hI) $$ Hc
      [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB; iframe
    · iapply pSt_eq.2; iframe
  obtain ⟨wR, w2, w8⟩ := Rw.to3
  ihave ⟨H46, S20, S19, ⟨%a18, S18⟩⟩ := st3_split (x := x) (by omega) $$ H49
  sl_step Hc with S18
  all_goals try (rw [w2]; bv_omega)
  rw [w18]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have Ry2 : SR3 x y2 := ⟨by rw [← hy2]; eclobu wR, by rw [← hy2]; sl_simp; exact w2,
    by rw [← hy2]; sl_simp; exact w8⟩
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ [HT HP]
  · iapply pSt_eq.2; iframe
  iapply st_acc hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact w8) 264 (cMsg "var") var_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy2]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %u %g2 %⟨hc2, hg2⟩ Hlo HW HV HT
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0x14c#64 by rw [← hy2]; sl_simp]
  have Ru := Ry2.cs hc2
  have hF2 := hF'.trans hg2
  have u9 : u 9 = (0x40018000#64 : Addr) := by rw [hc2 9 (by decide), ← hy2]; sl_simp; exact w9
  have u18 : u 18 = (0x40018000#64 : Addr) := by rw [hc2 18 (by decide), ← hy2]; sl_simp
  have u19 : u 19 = x 19 := by rw [hc2 19 (by decide), ← hy2]; sl_simp; exact w19
  have u20 : u 20 = x 20 := by rw [hc2 20 (by decide), ← hy2]; sl_simp; exact w20
  sl_step Hc
  sl_cases hb2
  · iapply st_369c hE hn (v := u) Ru u9 u18 u19 u20 hF2 hI hC $$ HS HC HΦ Hb Hlo H46 S20 S19 S18
      S9 S8 S1 HW HG HV HN HTl HX K [HT HP] HLp
    iapply pSt_eq.2; iframe
  iapply st_3670 hE hn (v := u) Ru u9 u19 u20 hF2 hI $$ HC HΦ Hb Hlo H46 S20 S19 S18
    S9 S8 S1 HW HG HV HN HTl HX K [HT HP] HLp
  iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `statement_inner(c)` (`40003520`): the prologue and `accept(c, "{")`. -/
theorem st_entry {ls : List Loc} (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ ▷ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗
      WP (AExpr.run ⟨&statement_inner#64, x, f⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  iintro #HS #HC #HΦ #Hb Hs HW HG HV HP HN HTl HLp HX K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, H49, ⟨%a9, S9⟩, ⟨%a8, S8⟩, ⟨%a1, S1⟩⟩ := st_split hsl $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have R : SR x v := ⟨by rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: 9 :: callerSaved)),
    by rw [← hv]; sl_simp; bv_omega, by rw [← hv]; sl_simp⟩
  have v9 : v 9 = x 9 := by rw [← hv]; sl_simp
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := v) R.2.1 (R.1 0 (by decide) ▸ hx0) (R.1 3 (by decide) ▸ hgp)
    (by rw [← hv]; sl_simp) 552 (cMsg "{") lbrace_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hv]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show v 1 &&& 18446744073709551614#64 = &statement_inner+0x20#64 by rw [← hv]; sl_simp]
  have Rw := R.cs hc
  sl_step Hc
  sl_cases hb
  · iapply st_3644 hE hn (v := w) Rw hg hI hC $$ HS HC HΦ Hb
      [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_3544 hE hn (v := w) Rw hg hI hC $$ HS HC HΦ Hb
      [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB; iframe
    · iapply pSt_eq.2; iframe

end sg

set_option maxRecDepth 200000 in

spec_holds sti_spec := by
  iloeb as IH
  unfold STI
  iintro !> %x %f %Φ %pm %fa %fn %src %bs %s %e %B %L %ls %n %tb %⟨hE, hn, hI, hC⟩ #HC #HΦ #Hb Hs
    HW HG HV HP HN HTl HLp HX K
  iapply st_entry hE hn hI hC $$ [] HC HΦ Hb Hs HW HG HV HP HN HTl HLp HX K
  unfold STI; iexact IH

end SafeJIT.Sep
