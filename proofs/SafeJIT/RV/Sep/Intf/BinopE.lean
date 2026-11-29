import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopF
import SafeJIT.RV.Sep.Intf.Eq
import SafeJIT.Sep.Model.BinopE

/-! The interface of `SafeJIT.Sep.BinopE`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

theorem eqR_eq {o : Nat} {r : BitVec 64} {a b : Int} {c : Bool} (ho : o = 23 ∨ o = 25)
    (hc : Bc.cmpZ o a b = some c) (h : r = if a = b then 1 else 0) :
    r + 0xFFFA000000000000#64 = Bc.boolV c := by
  have : c = decide (a = b) := by
    rcases ho with rfl | rfl <;> exact (Option.some.inj hc).symm
  subst h this; by_cases e : a = b <;> simp [e, Bc.boolV, Bc.vTrue, Bc.vFalse]
theorem eqR_ne {o : Nat} {r : BitVec 64} {a b : Int} {c : Bool} (ho : o = 24 ∨ o = 26)
    (hc : Bc.cmpZ o a b = some c) (h : r = if a = b then 1 else 0) :
    0xFFFA000000000001#64 - r = Bc.boolV c := by
  have : c = !decide (a = b) := by
    rcases ho with rfl | rfl <;> exact (Option.some.inj hc).symm
  subst h this; by_cases e : a = b <;> simp [e, Bc.boolV, Bc.vTrue, Bc.vFalse]

set_option hygiene false in
/-- At `400094c0` (possibly after one `j`): close via `bo_ret` with a boolean in `a0`. -/
macro "bo_bfin" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK
    (P := Q) (by subst hv hQ; sl_simp
                 refine ⟨by rcases hb1 with hb1 | hb1 <;> simp only [hb1, hx10] <;> unfold isBoolV <;> decide, ?_⟩
                 intro o ho hF m n ha hb c hc
                 rcases ho with ⟨hp, ho⟩ | ⟨hp, ho⟩ | ⟨hp, ho⟩ | ⟨hp, ho⟩ | ⟨hp, ho⟩ <;>
                   first | exact absurd hp (by decide) | (have ho := (by omega : o = 23 ∨ o = 25); exact eqR_eq ho hc (he1 hF m n ha hb)) | (have ho := (by omega : o = 24 ∨ o = 26); exact eqR_ne ho hc (he1 hF m n ha hb))) $$ Hc []
  · iapply special_valOk; subst hv; sl_simp
    rcases hb1 with hb1 | hb1 <;> simp only [hb1, hx10] <;> unfold IsSpecial ptrMask <;> decide
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))
set_option hygiene false in
/-- `loose_eq(a, b)` at `jal`, then return the (possibly negated) boolean. -/
macro "bo_leq" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hcA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hcA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hc2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz11 : z 11 = x 12 := by subst hz; sl_simp; exact h12
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hcA
  iapply loose_eq_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW at hsl; unfold leW; unfold t32W at hsl; bv_omega) hnj
    $$ HC HΦ [] [] [Hl] HW HJ [HU H1 HS H7 H8 H9 K]
  · rw [hz10]; iexact Ha
  · rw [hz11]; iexact Hb
  · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * boW nj)) (k := t32W nj)
      (by rw [hz2]; unfold boW leW at *; unfold t32W at *; bv_omega) (by unfold leW t32W; rfl) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, hb1, he1⟩ Hl HW HJ
  rw [hz10, hz11] at he1
  sl_ret hz
  ihave Hl := slots_mvk (a := z 2 - BitVec.ofNat 64 (8 * leW nj)) (k := leW nj)
    (b := x 2 - BitVec.ofNat 64 (8 * boW nj)) (k' := t32W nj)
    (by rw [hz2]; unfold boW leW at *; unfold t32W at *; bv_omega) (by unfold leW t32W; rfl) $$ Hl
  clear hcA hc2 hgK
  have hcA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hc2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hgK : FKeep f f1 := hg.trans hf1.fkeep
  have hx10 : x1 0 = 0 := (hcA 0 (by decide)).trans hx0))
set_option hygiene false in
/-- `strict_eq(a, b)` at `jal`, then return the (possibly negated) boolean. -/
macro "bo_seq" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hcA 0 (by decide)).trans hx0
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hc2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz11 : z 11 = x 12 := by subst hz; sl_simp; exact h12
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hcA
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj - 2) ∗ slots (z 2 - 16) 2 from by
      refine (slots_split_top 2 (by unfold t32W; omega) ?_).1
      rw [hz2]; exact addr_split96 _ _ (by unfold t32W; omega) hsl) $$ Hl
  have := boW_ge nj
  iapply strict_eq_spec (x := z) (pm := pm) hz0 (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega)
    $$ HC [] [] Hs HW [HU H1 HS H7 H8 H9 K Hl HJ]
  · rw [hz10]; iexact Ha
  · rw [hz11]; iexact Hb
  iintro %x1 %f1 %⟨hc1, hf1, hb1, he1⟩ Hs HW
  rw [hz10, hz11] at he1
  sl_ret hz
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj - 2) ∗ slots (z 2 - 16) 2 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) from by
      refine (slots_split_top 2 (by unfold t32W; omega) ?_).2
      rw [hz2]; exact addr_split96 _ _ (by unfold t32W; omega) hsl) $$ [Hl Hs]
  · iframe
  clear hcA hc2 hgK
  have hcA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hc2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hgK : FKeep f f1 := hg.trans hf1.fkeep
  have hx10 : x1 0 = 0 := (hcA 0 (by decide)).trans hx0))
section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `==`, `!=`, `===`, `!==`. -/
spec_theorem bo_eq {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11) (h12 : y 12 = x 12)
    (hpc : pc = &rt_binop+0xc0#64 ∨ pc = &rt_binop+0x37c#64 ∨ pc = &rt_binop+0x398#64 ∨ pc = &rt_binop+0x2e8#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (fun r => isBoolV r ∧ ∀ o, CmpO pc o → Bc.CmpRes o (x 11) (x 12) r) -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
