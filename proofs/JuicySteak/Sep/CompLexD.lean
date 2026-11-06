/-
`lex`'s dispatch on the first byte of a token, the whitespace/comment loop and the prologue.
-/
import JuicySteak.Sep.CompLexS

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- A `Token`'s six words, contents unknown. -/
abbrev tokW (a : Addr) : IP :=
  iprop(∃ v0 v1 v2 v3 v4 v5 : BitVec 64, ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 v1 ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 v2 ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 v3 ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 v4 ∗ ptsN (a + 40#64) (.own 1) rwPerm 8 v5)

/-- The constants `lex`'s blank/comment loop keeps in `a7, t1, a2, a6, a3`. -/
def LxC (y : Nat → BitVec 64) : Prop :=
  y 17 = 32#64 ∧ y 6 = 4#64 ∧ y 12 = 10#64 ∧ y 16 = 47#64 ∧ y 13 = 42#64

omit G HG in
theorem LxC.upd {y : Nat → BitVec 64} (h : LxC y) {r : Nat} (hr : r ∉ [17, 6, 12, 16, 13])
    (v : BitVec 64) : LxC (updX y r v) := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [updX] <;> split <;> first | omega | assumption

/-- Prove `LxC (updX (updX y ..) ..)` from `LxC y` for writes to other registers. -/
macro "lxc" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxC.upd ?_ (by decide) _))

/-- What the blank/comment loop passes through untouched. -/
abbrev lxW (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(lexK x f Φ fa src bs ∗ lxFr x ∗ tokW (x 10) ∗ cpVarsF fa ∗ rtWorld)

/-- The blank/comment loop's head `400005a0`, at `src + o` on line `ln`. -/
abbrev lxHd (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ y g o ln, ⌜LxR x y ∧ FAgS f g ∧ y 15 = (lb bs o).setWidth 64 ∧
      y 18 = src + BitVec.ofNat 64 o ∧ y 19 = ln.signExtend 64 ∧ LxC y ∧ o ≤ bs.length⌝ -∗
    lxW x f Φ fa src bs -∗ lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨0x400005a0#64, y, g⟩) {{ Φ }})

/-- The block-comment loop's head `40000638`, at the nonzero byte `src + j`. -/
abbrev lxBc (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ y g j ln, ⌜LxR x y ∧ FAgS f g ∧ y 14 = src + BitVec.ofNat 64 j ∧
      y 15 = (lb bs j).setWidth 64 ∧ lb bs j ≠ 0 ∧ y 19 = ln.signExtend 64 ∧ LxC y ∧ j ≤ bs.length⌝ -∗
    lxW x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗ WP (AExpr.run ⟨0x40000638#64, y, g⟩) {{ Φ }})

omit HG in
theorem lx_unframe (s : Addr) : slots (s - 1536) 192 ⊢
    slots (s - 1536) 180 ∗ slots (s - 96) 6 ∗ (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗
      (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨Hs, H⟩ := (slots_split (a := s - 1536) (b := s - 96) 180 12 (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 96) (b := s - 48) 6 6 (by bv_omega)).1 $$ H
  iframe Hs; iframe H6
  simp only [slots]
  rw [show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, H4, H5, -⟩ := H
  iframe

section lexd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length < 2 ^ 30)
include hx0 hgp hsp hsl hal hal11 hbs

set_option maxHeartbeats 8000000 in
/-- `400006b8`: not a digit; a `.` number, an identifier, a string or a punctuator. -/
theorem lex_d2 {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = (lb bs o).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o < bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨0x400006b8#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb HP HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
  sl_step Hc
  sl_step Hc
  sl_cases e
  · sl_step Hc with Hj
    all_goals try (rw [h18]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases e'
    · sl_regs w hw
      ihave ⟨K, HF, HT, HV, HW⟩ := HP
      iapply lex_num hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
        (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega)
        $$ HC Hb K HF HT HL HV HW
    sl_regs w hw
    iapply lex_punct hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega) $$ HC HΦ Hb HP HL
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases e1
  · sl_regs w hw
    iapply lex_ident hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
      (by rw [← hw]; sl_simp; exact h19) (by omega) $$ Hb Hc HP HL
  sl_step Hc; sl_step Hc
  sl_cases e2
  · sl_regs w hw
    iapply lex_ident hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
      (by rw [← hw]; sl_simp; exact h19) (by omega) $$ Hb Hc HP HL
  sl_step Hc; sl_step Hc
  sl_cases e3
  · sl_regs w hw
    iapply lex_ident hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
      (by rw [← hw]; sl_simp; exact h19) (by omega) $$ Hb Hc HP HL
  sl_step Hc; sl_step Hc
  sl_cases e4
  · sl_step Hc; sl_step Hc
    sl_cases e5
    · sl_regs w hw
      iapply lex_str hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
        (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) ho
        (fun h => by rw [h15, h] at e5; exact absurd e5 (by decide)) $$ HC HΦ Hb HP HL
    sl_step Hc
    sl_regs w hw
    iapply lex_punct hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega) $$ HC HΦ Hb HP HL
  sl_regs w hw
  iapply lex_str hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
    (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) ho
    (fun h => by rw [h15, h] at e4; exact absurd e4 (by decide)) $$ HC HΦ Hb HP HL

set_option maxHeartbeats 8000000 in
/-- `4000082c`: a digit starts a number (`0x` a hex one); otherwise `400006b8`. -/
theorem lex_d1 {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = (lb bs o).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o < bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨0x4000082c#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ #Hb HP HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases e
  · sl_regs w hw
    iapply lex_d2 hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
      (by rw [← hw]; sl_simp; exact h19) ho $$ HC HΦ Hb HP HL
  ihave ⟨K, HF, HT, HV, HW⟩ := HP
  sl_step Hc; sl_step Hc
  sl_cases e1
  · sl_regs w hw
    iapply lex_num hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega)
      $$ HC Hb K HF HT HL HV HW
  sl_step Hc with Hj
  all_goals try (rw [h18]; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases e2
  · sl_regs w hw
    have h1 : (bs ++ [0]).getD (o + 1) 0 ≠ 0 := by
      intro h; revert e2; generalize (bs +++ [0]).getD (o + 1) 0 = b at *; intro e2; subst h
      exact absurd e2 (by decide)
    have := lb_lt (by omega) h1
    iapply lex_hex hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega)
      $$ HC Hb K HF HT HL HV HW
  sl_regs w hw
  iapply lex_num hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
    (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19) (by omega)
    $$ HC Hb K HF HT HL HV HW

set_option maxHeartbeats 8000000 in
/-- `400005b4`: no more blanks or comments; clear the token and dispatch, or return `TK_EOF`. -/
theorem lex_z1 {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = (lb bs o).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokW (x 10) -∗ cpVarsF fa -∗ rtWorld -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x400005b4#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have h9 := hy.2.2.2
  iintro #HC #HΦ #Hb K HF ⟨%v0, %v1, %v2, %v3, %v4, %v5, T0, T1, T2, T3, T4, T5⟩ HV HW HL
  ihave ⟨Va, %w, Vl⟩ := (show cpVarsF fa ⊢ iprop(ptsN 0x4001e2e8#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN 0x4001e2e0#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with T0
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T1
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with Vl
  all_goals try (rw [hy3]; rfl)
  ihave HV : cpVarsF fa $$ [Va Vl]
  · unfold cpVarsF; iframe Va; iexists _; iexact Vl
  sl_step Hc
  sl_cases e
  · sl_regs w hw
    have hq : lb bs o ≠ 0 := fun h => e (by rw [h15, h]; (try rw [hy0]); rfl)
    iapply lex_d1 hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
      (by rw [← hw]; sl_simp; exact h19) (lb_lt ho hq) $$ HC HΦ Hb [K HF T0 T1 T2 T3 T4 T5 HV HW] HL
    isplitl [K]; · iexact K
    isplitl [HF]; · iexact HF
    isplitl [T0 T1 T2 T3 T4 T5]
    · isplitl [T0]; · iexact T0
      isplitl [T1]; · iexact T1
      isplitl [T2]; · iexact T2
      isplitl [T3]; · iexact T3
      isplitl [T4]; · iexact T4
      iexact T5
    iframe
  sl_step Hc with T1
  all_goals try (rw [h9]; bv_omega)
  ihave ⟨T2a, T2b⟩ := (ptsN_8_split _).1 $$ T2
  sl_step Hc with T2b
  all_goals try (rw [h9]; bv_omega)
  ihave T2 := ptsN_4_4 _ _ $$ [T2a T2b]
  · isplitl [T2a]; · iexact T2a
    iexact T2b
  sl_regs w hw
  iapply lex_ret (y := w) (o := o) (ln := ln) (tk := ⟨0, o, 0, ln, 0, 0, []⟩) (by rw [← hw]; lxr hy) hg hsp
    $$ Hc K HF [T0 T1 T2 T3 T4 T5] HL HV HW
  iapply tokAt_eq.2
  isplitr; · ipureintro; simp; omega
  have w18 : w 18 = src + BitVec.ofNat 64 o := by rw [← hw]; sl_simp; exact h18
  have w19 : w 19 = ln.signExtend 64 := by rw [← hw]; sl_simp; exact h19
  isplitl [T0]; · iapply ptsN_cong rfl (by rfl) $$ T0
  isplitl [T1]; · iapply ptsN_cong rfl w18 $$ T1
  isplitl [T2]
  · iapply ptsN_cong rfl (by rw [w19]; dsimp only; bv_decide) $$ T2
  isplitl [T3]; · iapply ptsN_cong rfl rfl $$ T3
  isplitl [T4]; · iapply ptsN_cong rfl rfl $$ T4
  isplitl [T5]; · iapply ptsN_cong rfl (by rfl) $$ T5
  ileft; ipureintro; simp

set_option maxHeartbeats 8000000 in
/-- `4000069c`: a `/` that starts no comment; clear the token and dispatch. -/
theorem lex_z2 {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h15 : y 15 = (lb bs o).setWidth 64)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64) (ho : o < bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗ lxFr x -∗
      tokW (x 10) -∗ cpVarsF fa -∗ rtWorld -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x4000069c#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have h9 := hy.2.2.2
  iintro #HC #HΦ #Hb K HF ⟨%v0, %v1, %v2, %v3, %v4, %v5, T0, T1, T2, T3, T4, T5⟩ HV HW HL
  ihave ⟨Va, %w, Vl⟩ := (show cpVarsF fa ⊢ iprop(ptsN 0x4001e2e8#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN 0x4001e2e0#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with T0
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T1
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc with Vl
  all_goals try (rw [hy3]; rfl)
  ihave HV : cpVarsF fa $$ [Va Vl]
  · unfold cpVarsF; iframe Va; iexists _; iexact Vl
  sl_regs w hw
  iapply lex_d2 hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
    (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) ho $$ HC HΦ Hb [K HF T0 T1 T2 T3 T4 T5 HV HW] HL
  isplitl [K]; · iexact K
  isplitl [HF]; · iexact HF
  isplitl [T0 T1 T2 T3 T4 T5]
  · isplitl [T0]; · iapply ptsN_cong rfl (by rfl) $$ T0
    isplitl [T1]; · iapply ptsN_cong rfl (by rfl) $$ T1
    isplitl [T2]; · iapply ptsN_cong rfl (by rfl) $$ T2
    isplitl [T3]; · iapply ptsN_cong rfl (by rfl) $$ T3
    isplitl [T4]; · iapply ptsN_cong rfl (by rfl) $$ T4
    iapply ptsN_cong rfl (by rfl) $$ T5
  iframe

set_option maxHeartbeats 8000000 in
/-- `4000060c`: step over a blank at `src + o`. -/
theorem lex_ws {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (hc : LxC y) (ho : o < bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ □ lxHd x f Φ fa src bs -∗
      lxW x f Φ fa src bs -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x4000060c#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  iintro #HC #Hb #IH HW HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h18]; bv_omega)
  sl_step Hc
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [show src + BitVec.ofNat 64 (o + 1) = y 18 + 1#64 by rw [h18]; bv_omega]
      iexact HLp
    iexact HLn
  sl_regs w hw
  iapply IH $$ %w %g %(o + 1) %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
    by rw [← hw]; sl_simp; rw [h18]; bv_omega, by rw [← hw]; sl_simp; exact h19,
    by rw [← hw]; lxc hc, by omega⟩ HW HL

set_option maxHeartbeats 8000000 in
/-- `40000680`: skip a `//` comment up to (not past) its newline. -/
theorem lex_lc :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ □ lxHd x f Φ fa src bs -∗
      ∀ y g j o ln, ⌜LxR x y ∧ FAgS f g ∧ y 14 = src + BitVec.ofNat 64 j ∧ y 11 = 10#64 ∧
        y 19 = ln.signExtend 64 ∧ LxC y ∧ j ≤ bs.length⌝ -∗
      lxW x f Φ fa src bs -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x40000680#64, y, g⟩) {{ Φ }} := by
  iintro #HC #Hb #Hd
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %y %g %j %o %ln %⟨hy, hg, h14, h11, h19, hc, hj⟩ HW HL
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) j src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := j) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [← h14]; iexact HLp
    iexact HLn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e
  · sl_regs w hw
    iapply Hd $$ %w %g %j %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
      by rw [← hw]; sl_simp; exact h14, by rw [← hw]; sl_simp; exact h19,
      by rw [← hw]; lxc hc, hj⟩ HW HL
  have hq : lb bs j ≠ 0 := fun h => e (by (try rw [hy0]); exact (congrArg (BitVec.setWidth 64) h).trans (by decide))
  have hj' := lb_lt hj hq
  sl_step Hc
  sl_cases e'
  · sl_regs w hw
    iapply IH $$ %w %g %(j + 1) %j %ln %⟨by rw [← hw]; lxr hy, hg,
      by rw [← hw]; sl_simp; rw [h14]; bv_omega, by rw [← hw]; sl_simp; exact h11,
      by rw [← hw]; sl_simp; exact h19, by rw [← hw]; lxc hc, by omega⟩ HW HL
  sl_step Hc
  sl_regs w hw
  iapply Hd $$ %w %g %j %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
    by rw [← hw]; sl_simp; exact h14, by rw [← hw]; sl_simp; exact h19,
    by rw [← hw]; lxc hc, hj⟩ HW HL

set_option maxHeartbeats 8000000 in
/-- `40000648`: step over the comment byte at `src + j`. -/
theorem lex_b648 {y g : Nat → BitVec 64} {j : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h14 : y 14 = src + BitVec.ofNat 64 j)
    (h19 : y 19 = ln.signExtend 64) (hc : LxC y) (hj : j < bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ □ lxHd x f Φ fa src bs -∗
      □ lxBc x f Φ fa src bs -∗ lxW x f Φ fa src bs -∗ lxAt (x 11) src bs j ln -∗
      WP (AExpr.run ⟨0x40000648#64, y, g⟩) {{ Φ }} := by
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #Hb #Hd #IH HW HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (j + 1) src (by simp; omega) $$ HS
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_step Hc with HLp
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with Hj
  all_goals try (rw [h14]; bv_omega)
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := j + 1) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]
    · rw [show src + BitVec.ofNat 64 (j + 1) = y 14 + 1#64 by rw [h14]; bv_omega]
      iexact HLp
    iexact HLn
  sl_step Hc
  sl_cases e
  · sl_regs w hw
    iapply IH $$ %w %g %(j + 1) %ln %⟨by rw [← hw]; lxr hy, hg,
      by rw [← hw]; sl_simp; rw [h14]; bv_omega, by rw [← hw]; sl_simp,
      fun h => e (by (try rw [hy0]); exact (congrArg (BitVec.setWidth 64) h).trans (by decide)),
      by rw [← hw]; sl_simp; exact h19, by rw [← hw]; lxc hc, by omega⟩ HW HL
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply Hd $$ %w %g %(j + 1) %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
    by rw [← hw]; sl_simp; rw [h14]; bv_omega, by rw [← hw]; sl_simp; exact h19,
    by rw [← hw]; lxc hc, by omega⟩ HW HL

set_option maxHeartbeats 8000000 in
/-- `40000638`: skip a block comment, counting its lines. -/
theorem lex_bc :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ □ lxHd x f Φ fa src bs -∗
      lxBc x f Φ fa src bs := by
  iintro #HC #Hb #Hd
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %y %g %j %ln %⟨hy, hg, h14, h15, hq, h19, hc, hjl⟩ HW HL
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have ⟨c17, c6, c12, c16, c13⟩ := hc
  have hj := lb_lt hjl hq
  sl_step Hc
  sl_cases e
  · ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (j + 1) src (by simp; omega) $$ HS
    sl_step Hc with Hj
    all_goals try (rw [h14]; bv_omega)
    sl_step Hc
    sl_cases e'
    · sl_regs w hw
      iapply lex_b648 hx0 hgp hsp hsl hal hal11 hbs (y := w) (j := j) (ln := ln) (by rw [← hw]; lxr hy) hg
        (by rw [← hw]; sl_simp; exact h14) (by rw [← hw]; sl_simp; exact h19)
        (by rw [← hw]; lxc hc) hj $$ HC Hb Hd IH HW HL
    have h47 : lb bs (j + 1) = 47 := byte_sw.1 ((Classical.not_not.1 e').trans (by rw [c16]; rfl))
    have hq1 : lb bs (j + 1) ≠ 0 := by rw [h47]; decide
    have hj1 := lb_lt (by omega) hq1
    ihave ⟨#Hj2, -⟩ := bytesQ_read (bs ++ [0]) (j + 2) src (by simp; omega) $$ HS
    ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
    sl_step Hc
    sl_step Hc with HLp
    all_goals try (rw [h8]; bv_omega)
    sl_step Hc with Hj2
    all_goals try (rw [h14]; bv_omega)
    sl_step Hc
    ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := j + 2) (ln := ln)).2 $$ [HLp HLn]
    · isplitr; · ipureintro; omega
      isplitl [HLp]
      · rw [show src + BitVec.ofNat 64 (j + 2) = y 14 + 2#64 by rw [h14]; bv_omega]
        iexact HLp
      iexact HLn
    sl_regs w hw
    iapply Hd $$ %w %g %(j + 2) %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
      by rw [← hw]; sl_simp; rw [h14]; bv_omega, by rw [← hw]; sl_simp; exact h19,
      by rw [← hw]; lxc hc, by omega⟩ HW HL
  sl_step Hc
  sl_cases e'
  · sl_regs w hw
    iapply lex_b648 hx0 hgp hsp hsl hal hal11 hbs (y := w) (j := j) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h14) (by rw [← hw]; sl_simp; exact h19)
      (by rw [← hw]; lxc hc) hj $$ HC Hb Hd IH HW HL
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  sl_step Hc
  sl_step Hc with HLn
  all_goals try (rw [h8]; bv_omega)
  sl_regs w hw
  have w19 : w 19 = (ln + 1).signExtend 64 := by
    rw [← hw]; sl_simp; rw [h19]; bv_decide
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := j) (ln := ln + 1)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    isplitl [HLp]; · iexact HLp
    iapply ptsN_cong rfl (by rw [h19]; bv_decide) $$ HLn
  iapply lex_b648 hx0 hgp hsp hsl hal hal11 hbs (y := w) (j := j) (ln := ln + 1) (by rw [← hw]; lxr hy) hg
    (by rw [← hw]; sl_simp; exact h14) w19
    (by rw [← hw]; lxc hc) hj $$ HC Hb Hd IH HW HL

set_option maxHeartbeats 16000000 in
/-- `400005a0`: skip blanks and comments, then lex a token. -/
theorem lex_hd :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxHd x f Φ fa src bs := by
  iintro #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  iloeb as IH
  iintro %y %g %o %ln %⟨hy, hg, h15, h18, h19, hc, ho⟩ HW HL
  have h8 := hy.2.2.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have ⟨c17, c6, c12, c16, c13⟩ := hc
  sl_step Hc
  sl_step Hc
  sl_cases e1
  · have hb : lb bs o = 32 := byte_sw.1 (by rw [← h15]; exact e1.trans (by rw [c17]; rfl))
    sl_regs w hw
    iapply lex_ws hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19)
      (by rw [← hw]; lxc hc) (lb_lt ho fun h => absurd (hb.symm.trans h) (by decide)) $$ HC Hb IH HW HL
  sl_step Hc
  sl_step Hc
  sl_cases e2
  · have hb0 : lb bs o ≠ 0 := by
      intro h; rw [c6, h15, h] at e2; revert e2; first | decide | bv_decide
    have hol := lb_lt ho hb0
    sl_step Hc
    sl_cases e3
    · sl_regs w hw
      iapply lex_ws hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
        (by rw [← hw]; sl_simp; exact h18) (by rw [← hw]; sl_simp; exact h19)
        (by rw [← hw]; lxc hc) hol $$ HC Hb IH HW HL
    ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
    sl_step Hc
    sl_step Hc with HLn
    all_goals try (rw [h8]; bv_omega)
    sl_regs w hw
    have w19 : w 19 = (ln + 1).signExtend 64 := by
      rw [← hw]; sl_simp; rw [h19]; bv_decide
    ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o) (ln := ln + 1)).2 $$ [HLp HLn]
    · isplitr; · ipureintro; omega
      isplitl [HLp]; · iexact HLp
      iapply ptsN_cong rfl (by rw [h19]; bv_decide) $$ HLn
    iapply lex_ws hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln + 1) (by rw [← hw]; lxr hy) hg
      (by rw [← hw]; sl_simp; exact h18) w19 (by rw [← hw]; lxc hc) hol $$ HC Hb IH HW HL
  sl_step Hc
  sl_cases e4
  · have hb : lb bs o = 47 := byte_sw.1 (by rw [← h15]; exact e4.trans (by rw [c16]; rfl))
    have hol := lb_lt ho fun h => absurd (hb.symm.trans h) (by decide)
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) (o + 1) src (by simp; omega) $$ HS
    sl_step Hc with Hj
    all_goals try (rw [h18]; bv_omega)
    sl_step Hc
    sl_cases e5
    · sl_step Hc
      sl_step Hc
      sl_regs w hw
      iapply lex_lc hx0 hgp hsp hsl hal hal11 hbs $$ HC Hb IH %w %g %(o + 1) %o %ln
        %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp; rw [h18]; bv_omega, by rw [← hw]; sl_simp,
          by rw [← hw]; sl_simp; exact h19, by rw [← hw]; lxc hc, by omega⟩ HW HL
    sl_step Hc
    sl_cases e6
    · sl_regs w hw
      ihave ⟨K, HF, HT, HV, HW⟩ := HW
      iapply lex_z2 hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
        (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
        (by rw [← hw]; sl_simp; exact h19) hol $$ HC HΦ Hb K HF HT HV HW HL
    have h42 : lb bs (o + 1) = 42 := byte_sw.1 ((Classical.not_not.1 e6).trans (by rw [c13]; rfl))
    have hol1 := lb_lt (by omega) fun h => absurd (h42.symm.trans h) (by decide)
    ihave ⟨#Hj2, -⟩ := bytesQ_read (bs ++ [0]) (o + 2) src (by simp; omega) $$ HS
    ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
    sl_step Hc
    sl_step Hc with HLp
    all_goals try (rw [h8]; bv_omega)
    sl_step Hc with Hj2
    all_goals try (rw [h18]; bv_omega)
    ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o + 2) (ln := ln)).2 $$ [HLp HLn]
    · isplitr; · ipureintro; omega
      isplitl [HLp]
      · rw [show src + BitVec.ofNat 64 (o + 2) = y 18 + 2#64 by rw [h18]; bv_omega]
        iexact HLp
      iexact HLn
    sl_step Hc
    sl_cases e7
    · sl_step Hc
      sl_step Hc
      sl_regs w hw
      iapply IH $$ %w %g %(o + 2) %ln %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp,
        by rw [← hw]; sl_simp; rw [h18]; bv_omega, by rw [← hw]; sl_simp; exact h19,
        by rw [← hw]; lxc hc, by omega⟩ HW HL
    sl_regs w hw
    iapply lex_bc hx0 hgp hsp hsl hal hal11 hbs $$ HC Hb IH %w %g %(o + 2) %ln
      %⟨by rw [← hw]; lxr hy, hg, by rw [← hw]; sl_simp; rw [h18]; bv_omega, by rw [← hw]; sl_simp,
        fun h => e7 (by (try rw [hy0]); exact (congrArg (BitVec.setWidth 64) h).trans (by decide)),
        by rw [← hw]; sl_simp; exact h19, by rw [← hw]; lxc hc, by omega⟩ HW HL
  sl_regs w hw
  ihave ⟨K, HF, HT, HV, HW⟩ := HW
  iapply lex_z1 hx0 hgp hsp hsl hal hal11 hbs (y := w) (o := o) (ln := ln) (by rw [← hw]; lxr hy) hg
    (by rw [← hw]; sl_simp; exact h15) (by rw [← hw]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp; exact h19) ho $$ HC HΦ Hb K HF HT HV HW HL

set_option maxHeartbeats 16000000 in
/-- `4000055c`: `lex(t, l)` — lex the next token of `src + o` into `t`. -/
theorem lex_spec {o : Nat} {ln : BitVec 32} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗
      slots (x 2 - 1536) 192 -∗ tokW (x 10) -∗ cpVarsF fa -∗ rtWorld -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨0x4000055c#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb K Hs HT HV HW HL
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨%hlo, HLp, HLn⟩ := lxAt_eq.1 $$ HL
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) o src (by simp; omega) $$ HS
  ihave ⟨Hs, H6, ⟨%a0, S20⟩, ⟨%a1, S19⟩, ⟨%a2, S18⟩, ⟨%a3, S9⟩, ⟨%a4, S8⟩, ⟨%a5, S1⟩⟩ :=
    lx_unframe (x 2) $$ Hs
  sl_step Hc
  sl_step Hc with S18
  all_goals try bv_omega
  sl_step Hc with HLp
  all_goals try bv_omega
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc with S19
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S20
  all_goals try bv_omega
  sl_step Hc with HLn
  all_goals try bv_omega
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
  have hy : LxR x w := ⟨by rw [← hw]; eclobu (fun _ _ => rfl), by rw [← hw]; sl_simp; bv_omega,
    by rw [← hw]; sl_simp, by rw [← hw]; sl_simp⟩
  ihave HL := (lxAt_eq (l := x 11) (src := src) (bs := bs) (o := o) (ln := ln)).2 $$ [HLp HLn]
  · isplitr; · ipureintro; omega
    iframe
  iapply lex_hd hx0 hgp hsp hsl hal hal11 hbs $$ HC HΦ Hb %w %f %o %ln
    %⟨hy, fun _ _ _ _ => rfl, by rw [← hw]; sl_simp, by rw [← hw]; sl_simp, by rw [← hw]; sl_simp,
      by rw [← hw]; exact ⟨by sl_simp, by sl_simp, by sl_simp, by sl_simp, by sl_simp⟩, hlo⟩
    [K Hs H6 S20 S19 S18 S9 S8 S1 HT HV HW] HL
  isplitl [K]; · iexact K
  isplitl [Hs H6 S20 S19 S18 S9 S8 S1]
  · isplitl [Hs]; · iexact Hs
    isplitl [H6]; · iexact H6
    isplitl [S20]; · iexact S20
    isplitl [S19]; · iexact S19
    isplitl [S18]; · iexact S18
    isplitl [S9]; · iexact S9
    isplitl [S8]; · iexact S8
    iexact S1
  iframe

end lexd

end JuicySteak.Sep
