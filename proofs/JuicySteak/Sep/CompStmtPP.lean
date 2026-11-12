/-
`parse_prec(c, prec)` (`40002b9c`): `enter`, `parse_prec_inner`, `leave`.
-/
import JuicySteak.Sep.CompPPIEntry

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
theorem nest_slt {n : Nat} (h : n < 1000) : (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = false := by
  have k : ∀ b : BitVec 32, b < 1000#32 → (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 1#64))) = false := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega)

/-- The continuation of `parse_prec` with `wd` words of stack. -/
abbrev ppwK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n wd : Nat) : IP :=
  iprop(∀ x' f' e', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn 1⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `parse_prec(c, prec)` (`40002b9c`) at nesting `n ≤ 1000`: it parses an expression at
nesting `n + 1` and emits code for it, or fails with "nesting too deep"; it needs `wd` words of
stack, `ppW (n + 1)` for `parse_prec_inner` and its own frame. -/
theorem pp_wrap_gen {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {ls : List Loc} {n prec wd : Nat} (hwd : ppW (n + 1) + 2 ≤ wd)
    (hE : pEnv x src bs s wd) (h11 : x 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn : n ≤ 1000)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppwK x f Φ fa src bs s e opn ls n wd -∗
      WP (AExpr.run ⟨&parse_prec#64, x, f⟩) {{ Φ }} := by
  have PI := ppi_spec (G := G) (HG := HG)
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := ppW_ge (n + 1)
  iintro #HC #HΦ #Hb HS HW HG HV HP HN K
  unfold PPI at PI
  ihave #HPI := PI
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, HF⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd)) (b := x 2 - 16)
    (k := wd) 2 (by omega) (by bv_omega)).1 $$ HS
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩⟩ := (slots_two _).1 $$ HF
  sl_step Hc with HN
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · -- nesting too deep
    have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [nest_slt (by omega)] at hb; exact absurd hb (by decide)
    subst hn'
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have w2 : w 2 = x 2 - 16 := by rw [← hw]; sl_simp; bv_omega
    ihave ⟨-, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := x 2 - 16 - 1440) (k := wd - 2) 180 (by omega) (by bv_omega)).1 $$ Hlo
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 500 _
      (by rw [← hw]; sl_simp; try exact hx0) (by rw [← hw]; sl_simp; exact hgp)
      (by rw [w2]; bv_omega) (by rw [w2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide) $$ HC HV [Hs] HW HΦ
    rw [w2]; iexact Hs
  · have hn1 : n < 1000 := by
      apply Classical.byContradiction; intro hc
      have : n = 1000 := by omega
      subst this; exact hb (by decide)
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers x y (1 :: 2 :: 8 :: callerSaved) := by
      rw [← hy]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: callerSaved))
    have y2 : y 2 = x 2 - 16 := by rw [← hy]; sl_simp; bv_omega
    have y10 : y 10 = x 10 := by rw [← hy]; sl_simp
    have hW := ppW_succ (n := n) (by omega)
    have hE : pEnv y src bs s (ppW (n + 1)) :=
      ⟨by rw [yA 0 (by decide)]; exact hx0, by rw [yA 3 (by decide)]; exact hgp,
        by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
    ihave ⟨Hlo, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := y 2 - BitVec.ofNat 64 (8 * ppW (n + 1))) (k := wd - 2) (ppW (n + 1)) (by omega)
      (by rw [y2]; bv_omega)).1 $$ Hlo
    iapply HPI $$ %y %f %Φ %pm %fa %fn %src %bs %s %e %opn %ls %(n + 1) %prec
      %⟨hE, by rw [← hy]; sl_simp; exact h11, hp, by omega, hI⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN] [K S0 S1 Hlo]
    · iexact Hs
    · rw [y10]; iexact HP
    · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
    simp only [ppiK]
    rw [show y 1 &&& 18446744073709551614#64 = &parse_prec+0x28#64 by rw [← hy]; sl_simp, y2, y10]
    iintro %x' %f' %e' %⟨hx', hf', hok⟩ Hs HW HG HV HP HN
    have xA : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) := cl_ext yA hx' (by decide)
    have x8 : x' 8 = x 10 := by rw [hx' 8 (by decide)]; rw [← hy]; sl_simp
    have x2 : x' 2 = x 2 - 16 := by rw [hx' 2 (by decide)]; exact y2
    sl_step Hc with HN
    all_goals try (rw [x8]; bv_omega)
    sl_step Hc
    all_goals try (rw [x2]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [x8]; bv_omega)
    sl_step Hc
    all_goals try (rw [x2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zA : Clobbers x z callerSaved := by
      intro j hj
      rw [← hz]
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 8 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 8)) with h | h | h | ⟨h1, h2, h8⟩
      · subst h; sl_simp
      · subst h; sl_simp; rw [x2]; bv_omega
      · subst h; sl_simp
      · have h15 : j ≠ 15 := fun h => hj (by subst h; decide)
        simp only [updX, h1, h2, h8, h15, false_and, if_false]
        exact xA j (by simp [List.mem_cons, h1, h2, h8, hj])
    ihave HN : nestAt (x 10) n $$ [HN]
    · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
    ihave Hlo := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd))
      (b := x 2 - 16 - BitVec.ofNat 64 (8 * ppW (n + 1))) (k := wd - 2) (ppW (n + 1)) (by omega)
      (by bv_omega)).2 $$ [Hlo Hs]
    · isplitl [Hlo]; iexact Hlo; iexact Hs
    ihave HF := (slots_two (x 2 - 16)).2 $$ [S0 S1]
    · isplitl [S0]; iexists _; iexact S0; iexists _; iexact S1
    ihave HS := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * wd)) (b := x 2 - 16)
      (k := wd) 2 (by omega) (by bv_omega)).2 $$ [Hlo HF]
    · isplitl [Hlo]; iexact Hlo; iexact HF
    iapply K $$ %z %f' %e' %⟨zA, hf', hok⟩ HS HW HG HV HP HN


/-- `parse_prec(c, prec)` with the stack of `parse_prec_inner` at nesting `n`. -/
theorem pp_wrap_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {ls : List Loc} {n prec : Nat}
    (hE : pEnv x src bs s (ppW n)) (h11 : x 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn : n ≤ 1000)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      WP (AExpr.run ⟨&parse_prec#64, x, f⟩) {{ Φ }} :=
  pp_wrap_gen (by have := ppW_succ hn; omega) hE h11 hp hn hI

end JuicySteak.Sep
