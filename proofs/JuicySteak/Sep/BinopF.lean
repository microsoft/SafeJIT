/-
`rt_binop` (`400093ec`): its frame and exits.
-/
import JuicySteak.Sep.Binop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

section tac
open Lean Meta Elab Tactic

/-- `sl_fregs g hg`: name the float register file of the goal's WP. -/
elab "sl_fregs " y:ident hy:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
    | throwError "sl_fregs: no WP in the goal"
  let r ← whnfR run.appArg!
  unless r.isAppOfArity ``ARegs.mk 3 do throwError "sl_fregs: registers not explicit"
  let fs ← Term.exprToSyntax (r.getArg! 2)
  evalTactic (← `(tactic| generalize $hy:ident : $fs = $y:ident))

/-- `sl_ret hz`: normalize the goal's pc, which mentions the register file `z` named by `hz`. -/
elab "sl_ret " hz:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
    | throwError "sl_ret: no WP in the goal"
  let r ← whnfR run.appArg!
  unless r.isAppOfArity ``ARegs.mk 3 do throwError "sl_ret: registers not explicit"
  let pc ← Term.exprToSyntax (r.getArg! 0)
  evalTactic (← `(tactic| (generalize hpc_ : $pc = pc_; rw [← $hz:ident] at hpc_; sl_simp at hpc_; subst hpc_)))
end tac

omit G in
theorem FAgS.fkeep {f g : Nat → BitVec 64} (h : FAgS f g) : FKeep f g := fun r hr => h r (by omega) (by omega) (by omega)

omit G in
theorem FAg4.fkeep {f g : Nat → BitVec 64} (h : FAg4 f g) : FKeep f g := fun r hr => h r (by omega) (by omega) (by omega) (by omega)

omit G in
theorem FKeep.trans {f g h : Nat → BitVec 64} (a : FKeep f g) (b : FKeep g h) : FKeep f h := fun r hr =>
  (b r hr).trans (a r hr)

theorem rtCtx_mk {pm : Perm} : rtCtx pm ⊢ mkRo rwPerm := by
  unfold rtCtx; iintro ⟨-, -, -, -, ⟨H, -⟩, -⟩; iexact H

theorem isNum_valOk {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; iintro; ileft; ipureintro; exact h

/-- `rt_binop`'s stack: its 10-word frame above `to_int32`'s (the deepest callee). -/
def boW (nj : Nat) : Nat := t32W nj + 10

theorem boW_ge (nj : Nat) : 222 ≤ boW nj := by
  have := tsW_ge nj; unfold boW t32W tnW; omega

/-- The booleans `true` and `false`. -/
def isBoolV (r : BitVec 64) : Prop := r = 0xFFFA000000000001#64 ∨ r = 0xFFFA000000000000#64

/-- The continuation of `rt_binop`: a valid value in `a0`, of which `P` holds. -/
abbrev boK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop := fun _ => True) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗ ⌜P (x' 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

theorem boK_mono {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {P Q : BitVec 64 → Prop}
    (h : ∀ r, Q r → P r) : boK x f nj Φ P ⊢ boK x f nj Φ Q := by
  iintro K %x' %f' %hc #Hv %hq
  iapply K $$ %x' %f' %hc Hv %(h _ hq)

/-- The unused words `0(sp)` and `16(sp)`. -/
abbrev boU (x : Nat → BitVec 64) : IP := iprop(word8 (x 2 - 80) ∗ word8 (x 2 - 64))

/-- The slots of `s5`, `s4`, `s3`, `s2`. -/
abbrev boS (x : Nat → BitVec 64) : IP :=
  iprop(word8 (x 2 - 56) ∗ word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32))

/-- `rt_binop`'s frame: `fs0`'s slot, the `s2`-`s5` slots, and the saved `s1`, `s0`, `ra`. -/
abbrev boF (x : Nat → BitVec 64) : IP :=
  iprop(boU x ∗ word8 (x 2 - 72) ∗ boS x ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The state inside `rt_binop`'s frame. -/
abbrev boM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop := fun _ => True) : IP :=
  iprop(boF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ∗ rtWorld ∗ joinSt nj ∗
    boK x f nj Φ P)

/-- Read the type word of a live object inside `rt_binop`'s frame. -/
theorem boM_ty {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {P : BitVec 64 → Prop} {p : Addr} {k : Kind} :
    ⊢ boM x f nj Φ P -∗ objAt p k -∗
      ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ boM x f nj Φ P) := by
  iintro ⟨HF, Hl, HW, HJ, K⟩ #Ho
  icases rtWorld_ty $$ HW Ho with ⟨%dq, Ht, Hret⟩
  iexists dq; iframe Ht
  iintro Ht
  ihave HW := Hret $$ Ht
  isplitl [HF]; · iexact HF
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K

/-- Registers inside `rt_binop`'s frame. -/
def BO (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ y 2 = x 2 - 80

theorem bo_open (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * boW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) ⊢
      iprop(boU x ∗ word8 (x 2 - 72) ∗ boS x ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8)) ∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) := by
  have := boW_ge nj
  iintro Hl
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ∗ slots (x 2 - 80) 10 from
    (slots_split (t32W nj) 10 (by unfold boW at hsl ⊢; bv_omega)).1) $$ Hl
  iframe Hl
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, -⟩ := slots_succ.1 $$ Hs
  isplitl [H0 H2]
  · isplitl [H0]; · iexact H0
    iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H3 H4 H5 H6]
  · isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
    isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
    isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
    iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H8
  iexists _; iapply ptsN_mv (by bv_omega) $$ H9

theorem bo_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * boW nj ≤ (x 2).toNat) {a b c : BitVec 64} :
    iprop(boU x ∗ word8 (x 2 - 72) ∗ boS x ∗ sv (x 2 - 24) a ∗ sv (x 2 - 16) b ∗ sv (x 2 - 8) c) ∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) := by
  have := boW_ge nj
  iintro ⟨⟨⟨H0, H2⟩, H1, ⟨H3, H4, H5, H6⟩, H7, H8, H9⟩, Hl⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ∗ slots (x 2 - 80) 10 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) from
    (slots_split (t32W nj) 10 (by unfold boW at hsl ⊢; bv_omega)).2)
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · icases H1 with ⟨%w, H1⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · icases H2 with ⟨%w, H2⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · icases H3 with ⟨%w, H3⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · icases H4 with ⟨%w, H4⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · icases H5 with ⟨%w, H5⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H5
  iapply slots_succ.2; isplitl [H6]; · icases H6 with ⟨%w, H6⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  iapply slots_succ.2; isplitl [H8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H8
  iapply slots_succ.2; isplitl [H9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H9
  simp only [slots]; iempintro

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `400094c0`: the epilogue, returning `a0`. -/
theorem bo_ret {y g : Nat → BitVec 64} {P : BitVec 64 → Prop} (hy : BO x y) (hg : FKeep f g) (hP : P (y 10)) :
    ⊢ □ textCode -∗ □ valOk (y 10) -∗ boM x f nj Φ P -∗ WP (AExpr.run ⟨&rt_binop+0xd4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #Hv ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H9
  sl_step Hc with H8
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨by subst hz; restore_clob hyA, hg⟩
  · rw [show z 10 = y 10 by subst hz; sl_simp]; iexact Hv
  · ipureintro; rw [show z 10 = y 10 by subst hz; sl_simp]; exact hP
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

set_option maxHeartbeats 8000000 in
/-- `400094f0`: close the frame and tail-call `mk_number(fa0)`. -/
theorem bo_num {y g : Nat → BitVec 64} (hy : BO x y) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ boM x f nj Φ -∗ WP (AExpr.run ⟨&rt_binop+0x104#64, y, g⟩) {{ Φ }} := by
  iintro #HC ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers x z callerSaved := by subst hz; restore_clob hyA
  iapply mk_number_spec (x := z) (f := g) (pm := rwPerm) (by rw [hzA 0 (by decide)]; exact hx0) rfl $$ Hc HM
  iintro %x' %f' %⟨hc, hf, hn⟩
  rw [show z 1 = x 1 by subst hz; sl_simp]
  iapply K $$ %x' %f' [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨hzA.trans hc, hg.trans hf⟩
  · iapply isNum_valOk hn
  · ipureintro; trivial
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

set_option maxHeartbeats 8000000 in
/-- `40009568`: box the `int32` in `a0` and return. -/
theorem bo_int {y g : Nat → BitVec 64} (hy : BO x y) (hg : FKeep f g) :
    ⊢ □ textCode -∗ boM x f nj Φ -∗ WP (AExpr.run ⟨&rt_binop+0x17c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H9
  sl_step Hc with H8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨by subst hz; restore_clob hyA, hg⟩
  · iapply isNum_valOk; subst hz; sl_simp; rw [(hyA 0 (by decide)).trans hx0]; unfold IsNum; right; bv_decide
  · ipureintro; trivial
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

end bo

end JuicySteak.Sep
