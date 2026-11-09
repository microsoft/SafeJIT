/-
`statement_inner(c)` (`40003520`): the frame, the common exits, and the simple statements.
-/
import JuicySteak.Sep.CompStmtDef
import JuicySteak.Sep.CompStmtPP

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## String literals -/

omit G HG in
theorem lbrace_img : (postText.drop 804).take ((cMsg "{").length + 1) = cMsg "{" ++ [0] := by
  decide +kernel
omit G HG in
theorem rbrace_img : (postText.drop 812).take ((cMsg "}").length + 1) = cMsg "}" ++ [0] := by
  decide +kernel
omit G HG in
theorem semi_img : (postText.drop 820).take ((cMsg ";").length + 1) = cMsg ";" ++ [0] := by
  decide +kernel
omit G HG in
theorem var_img : (postText.drop 156).take ((cMsg "var").length + 1) = cMsg "var" ++ [0] := by
  decide +kernel
omit G HG in
theorem let_img : (postText.drop 828).take ((cMsg "let").length + 1) = cMsg "let" ++ [0] := by
  decide +kernel
omit G HG in
theorem const_img : (postText.drop 836).take ((cMsg "const").length + 1) = cMsg "const" ++ [0] := by
  decide +kernel
omit G HG in
theorem function_img : (postText.drop 428).take ((cMsg "function").length + 1) =
    cMsg "function" ++ [0] := by
  decide +kernel
omit G HG in
theorem return_img : (postText.drop 844).take ((cMsg "return").length + 1) = cMsg "return" ++ [0] := by
  decide +kernel
omit G HG in
theorem if_img : (postText.drop 852).take ((cMsg "if").length + 1) = cMsg "if" ++ [0] := by
  decide +kernel
omit G HG in
theorem lparen_img : (postText.drop 364).take ((cMsg "(").length + 1) = cMsg "(" ++ [0] := by
  decide +kernel
omit G HG in
theorem rparen_img : (postText.drop 396).take ((cMsg ")").length + 1) = cMsg ")" ++ [0] := by
  decide +kernel
omit G HG in
theorem else_img : (postText.drop 860).take ((cMsg "else").length + 1) = cMsg "else" ++ [0] := by
  decide +kernel
omit G HG in
theorem while_img : (postText.drop 868).take ((cMsg "while").length + 1) = cMsg "while" ++ [0] := by
  decide +kernel
omit G HG in
theorem for_img : (postText.drop 876).take ((cMsg "for").length + 1) = cMsg "for" ++ [0] := by
  decide +kernel
omit G HG in
theorem unfor_img : (postText.drop 884).take ((cMsg "unterminated for").length + 1) =
    cMsg "unterminated for" ++ [0] := by
  decide +kernel
omit G HG in
theorem break_img : (postText.drop 908).take ((cMsg "break").length + 1) = cMsg "break" ++ [0] := by
  decide +kernel
omit G HG in
theorem brout_img : (postText.drop 916).take ((cMsg "break outside loop").length + 1) =
    cMsg "break outside loop" ++ [0] := by
  decide +kernel
omit G HG in
theorem continue_img : (postText.drop 940).take ((cMsg "continue").length + 1) =
    cMsg "continue" ++ [0] := by
  decide +kernel
omit G HG in
theorem coout_img : (postText.drop 956).take ((cMsg "continue outside loop").length + 1) =
    cMsg "continue outside loop" ++ [0] := by
  decide +kernel

/-! ## The frame -/

/-- The stack below `statement_inner`'s frame. -/
abbrev stLo (x : Nat → BitVec 64) (n : Nat) (tb : BitVec 8) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 52)

/-- The registers inside `statement_inner`: the callee-saved ones are `x`'s, except the frame
pointer `s0 = c` and the scratch `s1`. -/
def SR (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ v 2 = x 2 - 416 ∧ v 8 = x 10

omit G HG in
theorem SR.mono {x v w : Nat → BitVec 64} {L : List Nat} (h : SR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j = 1 ∨ j = 9 ∨ j ∈ callerSaved) : SR x w := by
  obtain ⟨hA, h2, h8⟩ := h
  have k : ∀ j, ¬ (j = 1 ∨ j = 9 ∨ j ∈ callerSaved) → j ∉ L := fun j hj hm => hj (hL j hm)
  exact ⟨hA.trans (hc.mono fun j hj => by
      rcases hL j hj with h | h | h <;> simp [h]),
    (hc 2 (k 2 (by decide))).trans h2, (hc 8 (k 8 (by decide))).trans h8⟩

omit G HG in
theorem SR.cs {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w callerSaved) : SR x w :=
  h.mono hc fun j hj => Or.inr (Or.inr hj)

omit G HG in
theorem SR.cs1 {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w (1 :: callerSaved)) :
    SR x w :=
  h.mono hc fun j hj => by
    simp only [List.mem_cons] at hj; rcases hj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

omit G HG in
theorem SR.cs19 {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w (1 :: 9 :: callerSaved)) :
    SR x w :=
  h.mono hc fun j hj => by
    simp only [List.mem_cons] at hj; rcases hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

omit G HG in
theorem SR.r0 {x v : Nat → BitVec 64} (h : SR x v) (hx0 : x 0 = 0) : v 0 = 0 := by
  rw [h.1 0 (by decide)]; exact hx0

omit G HG in
theorem SR.r3 {x v : Nat → BitVec 64} (h : SR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr := by
  rw [h.1 3 (by decide)]; exact hgp

/-- `statement_inner`'s resources besides the parser state and the loop chain. -/
abbrev stB (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ slots (x 2 - 416) 49 ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗
    cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)

omit HG in
theorem st_split {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8}
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) ⊢
      stLo x n tb ∗ slots (x 2 - 416) 49 ∗ (∃ a, sv (x 2 - 24) a) ∗ (∃ a, sv (x 2 - 16) a) ∗
        (∃ a, sv (x 2 - 8) a) := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  have h3 := ppW_ge n
  iintro H
  ihave ⟨Hlo, H⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 416)
    (k := stW n tb) 52 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H49, H⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 24) 49 3 (by bv_omega)).1 $$ H
  iframe Hlo H49
  simp only [slots]
  rw [show x 2 - 24 + 8 = x 2 - 16 by bv_omega, show x 2 - 16 + 8 = x 2 - 8 by bv_omega]
  ihave ⟨A, B, C, -⟩ := H
  iframe

omit HG in
theorem st_join {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8}
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    stLo x n tb ∗ slots (x 2 - 416) 49 ∗ (∃ a, sv (x 2 - 24) a) ∗ (∃ a, sv (x 2 - 16) a) ∗
        (∃ a, sv (x 2 - 8) a) ⊢ slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  have h3 := ppW_ge n
  iintro ⟨Hlo, H49, A, B, C⟩
  iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 416)
    (k := stW n tb) 52 (by omega) (by bv_omega)).2
  iframe Hlo
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 24) 49 3 (by bv_omega)).2
  iframe H49
  simp only [slots]
  rw [show x 2 - 24 + 8 = x 2 - 16 by bv_omega, show x 2 - 16 + 8 = x 2 - 8 by bv_omega]
  iframe

omit HG in
theorem st_carve {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8} (k : Nat) (hk : k ≤ stW n tb - 52)
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    stLo x n tb ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 52 - k) ∗
      slots (x 2 - 416 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := stW_ge n tb
  have h2 := stW_le n tb
  exact slots_split_top k hk (by bv_omega)

/-! ## The exits -/

section st
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003630`: the epilogue. -/
theorem st_ret {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x110#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %g %e' %ls' %L' %⟨hC, hF, hok⟩ [Hlo H49 S9 S8 S1] HW HG HV HP HN HTl HLp HX
  iapply st_join hsl
  iframe Hlo H49
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003688`: restore the frame and tail-call `accept(c, ";")`. -/
theorem st_tail {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR x v) (h10 : v 10 = x 10) (h11 : v 11 = &";"#64) (hF : FKeep f g)
    (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x168#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  have w2 : w 2 = x 2 := by rw [hC 2 (by decide)]
  have w10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact h10
  ihave #HQ : cstrQ (w 11) .discard pm (cMsg ";") $$ []
  · rw [show w 11 = &_etext#64 + BitVec.ofNat 64 820 by rw [← hw]; sl_simp; rw [h11]]
    unfold cstrQ; isplitl; · ipureintro; decide
    iapply roImg_str (pm := pm) 820 _ semi_img (by omega); iexact HI
  ihave Hs := st_join hsl $$ [Hlo H49 S9 S8 S1]
  · iframe Hlo H49; iframe
  ihave ⟨Hs, H202⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 1616)
    (k := stW n tb) 202 (by omega) (by bv_omega)).1 $$ Hs
  ihave ⟨HT, HP⟩ := (show pSt (x 10) src bs s e' ls' ⊢ cTk (x 10) src bs ∗
    iprop(ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e' ∗
      (∃ cs, ⌜e'.nconsts = cs.length⌝ ∗ csAt s cs) ∗ lcAt s ls' e'.nlocals) from .rfl) $$ HP
  iapply accept_spec (x := w) (f := g) (p := pm) (s := cMsg ";")
    (by rw [hC 0 (by decide)]; exact hx0) (by rw [hC 3 (by decide)]; exact hgp) (by rw [w2]; exact hsp)
    (by rw [w2]; omega) (by rw [w10]; exact hal) hbs hpm $$ HC HΦ Hb HQ
    [K Hs HG HN HTl HLp HX HP] [H202] HW HV [HT]
  · iintro %x' %g' %⟨hc', hg'⟩ H202 HW HV HT
    rw [show w 1 = x 1 by rw [← hw]; sl_simp]
    iapply K $$ %x' %g' %e' %ls' %L' %⟨hC.trans hc', hF.trans hg', hok⟩ [Hs H202] HW HG HV
      [HT HP] HN HTl HLp HX
    · rw [w2]
      iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 1616)
        (k := stW n tb) 202 (by omega) (by bv_omega)).2; iframe
    · rw [w10]; unfold pSt; iframe
  · rw [w2]; iexact H202
  · rw [w10]; iexact HT

/-! ## Calls from the body -/

section calls
variable {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
  (hy10 : y 10 = x 10)
include hy2 hy0 hy3 hy10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `accept(c, s)` with `s` in the read-only image. -/
theorem st_acc (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ 18560) (h0 : 0 ∉ str)
    (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).1 $$ Hlo
  iapply accept_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `expect(c, s)` with `s` in the read-only image. -/
theorem st_exp (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ 18560) (h0 : 0 ∉ str)
    (hsl32 : str.length < 2 ^ 32) (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm
    (by rw [h11]; bv_omega) hsl32 ⟨hsrc1, hsrc2⟩ $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `parse_prec(c, 1)`. -/
theorem st_pp {e1 : Em} {opn : List (Nat × Nat)} {ls : List Loc} (hI : e1.Inv opn)
    (h11 : y 11 = 1#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      (∀ w g' e2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ ExprOk e1 e2 opn 1⌝ -∗ stLo x n tb -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls -∗ nestAt (x 10) n -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HG HV HP HN K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).1 $$ Hlo
  iapply pp_wrap_spec (x := y) (f := g) (prec := 1) (opn := opn)
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal, hals, hbs,
      hsrc1, hsrc2⟩ (by rw [h11]) (by omega) hn hI $$ HC HΦ Hb [Hs] HW HG HV [HP] [HN] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  iintro %w %g' %e2 %hc Hs HW HG HV HP HN
  iapply K $$ %w %g' %e2 %hc [Hlo Hs] HW HG HV [HP] [HN]
  · iapply (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).2; iframe Hlo
    rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `var_declaration(c, is_var)`. -/
theorem st_vd {e1 : Em} {opn : List (Nat × Nat)} {ls : List Loc} (hI : e1.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗
      (∀ w g' e2 ls', ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ StOk e1 e2 opn⌝ -∗ stLo x n tb -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗ nestAt (x 10) n -∗
        tlAt s tb -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&var_declaration#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HG HV HP HN HTl K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).1 $$ Hlo
  iapply vd_spec (x := y) (f := g) (opn := opn) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hbs ⟨hsrc1, hsrc2⟩ hn hI $$ HC HΦ Hb [Hs] HW HG HV [HP] [HN] HTl
    [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  iintro %w %g' %e2 %ls' %⟨hc, hg, hok, -⟩ Hs HW HG HV HP HN HTl
  iapply K $$ %w %g' %e2 %ls' %⟨hc, hg, hok⟩ [Hlo Hs] HW HG HV [HP] [HN] HTl
  · iapply (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).2; iframe Hlo
    rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_pop(c)`. -/
theorem st_pop {e1 : Em} {opn : List (Nat × Nat)} (hI : e1.Inv opn) (hs1 : 1 ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1.emitPop -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_pop#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).1 $$ Hlo
  iapply emit_pop_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hI hs1 $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc Hs HW HV Hfs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op_effect(c, op, pops, pushes)`. -/
theorem st_eoe {e1 : Em} {op po pu : Nat} (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 po) (h13 : y 13 = BitVec.ofNat 64 pu) (hop : op < 256)
    (hpo : po ≤ e1.sp) (hpu : pu ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.emitOpEffect op po pu) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %- %w %hc Hs HW HV Hfs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_const(c, val)`. -/
theorem st_ec {e1 : Em} {cs : List (BitVec 64)} {val : BitVec 64} (h11 : y 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ stLo x n tb -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ csAt s cs -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) -∗
        emAt s ({ e1 with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_const#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hv HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 196 (by omega) hsl).1 $$ Hlo
  iapply emit_const_spec (x := y) (f := g) (cs := cs) (val := val) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hals h11 $$ HC HΦ Hv HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 196) = x 2 - 416 - 1568 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %- Hs HW HV Hfs Hcs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] Hcs HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 196) = x 2 - 416 - 1568 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_jump(c, op)`. -/
theorem st_ej {e1 : Em} {op : Nat} (h11 : y 11 = BitVec.ofNat 64 op) (hop : op < 256)
    (hpo : cPops op ≤ e1.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved ∧ w 10 = BitVec.ofNat 64 (e1.len + 1) ∧
          e1.sp - cPops op + cPushes op ≤ 30000⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e1.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).1 $$ Hlo
  iapply emit_jump_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 192) = x 2 - 416 - 1536 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %h10 %hsp Hs HW HV Hfs HE
  iapply K $$ %w %⟨hc, h10, hsp⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 192) = x 2 - 416 - 1536 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_jump_back(c, t)`. -/
theorem st_ejb {e1 : Em} {tg : Nat} (h11 : y 11 = BitVec.ofNat 64 tg) (ht : tg < e1.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved ∧ e1.sp ≤ 30000⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.jumpBack tg) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump_back#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 194 (by omega) hsl).1 $$ Hlo
  iapply emit_jump_back_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 ht $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 194) = x 2 - 416 - 1552 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %hsp Hs HW HV Hfs HE
  iapply K $$ %w %⟨hc, hsp⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 194 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 194) = x 2 - 416 - 1552 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

end calls

end st

end JuicySteak.Sep
