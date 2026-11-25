import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopT
import SafeJIT.Sep.Model.UnOp

/-! The interface of `SafeJIT.Sep.UnOp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The continuation of `rt_unop`: a valid value in `a0`, of which `P` holds. -/
abbrev uoK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop := fun _ => True) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗ ⌜P (x' 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- The result `r` of the numeric unary operator `o` on the int32 `a` is the int32 `unArith`
(given the floating-point facts). -/
def unQ (o : Nat) (a r : BitVec 64) : Prop :=
  Bc.FpExact → Bc.IsInt a → ∀ v, Bc.unArith o (Bc.lo32 a).toInt = some v → Bc.IsI32 v →
    r = Bc.mkInt (BitVec.ofInt 32 v)
/-- `rt_unop`'s result predicate: `!` returns the boolean negating the truthiness, `~` of an
int32 its complement, and `-`, `+`, `++`, `--` of an int32 the int32 `unArith` (`unQ`). -/
def uoQ (o a r : BitVec 64) : Prop :=
  (o.toNat = 28 → isBoolV r ∧ Bc.NotRes a r) ∧ (o.toNat = 29 → Bc.IsInt a → r = Bc.mkInt (~~~ Bc.lo32 a)) ∧
  unQ o.toNat a r
theorem uo_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * uoW nj ≤ (x 2).toNat) {c : BitVec 64} :
    (word8 (x 2 - 16) ∗ sv (x 2 - 8) c) ∗ slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) 2 (b := x 2 - 16)
    (by unfold uoW at hsl ⊢; bv_omega)
  rw [show t32W nj + 2 = uoW nj from rfl] at e
  iintro ⟨⟨H0, H1⟩, Hl⟩
  iapply e.2
  iframe Hl
  iapply slots_succ.2; iframe H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  simp only [slots]; iempintro
omit HG in
/-- Split `rt_unop`'s callee area into 4 low words and `to_number`'s stack. -/
theorem uo_lo (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * uoW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) 4 ∗
      slots (x 2 - 16 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) := by
  have := tsW_ge nj
  rw [show t32W nj = 4 + tnW nj by unfold t32W; omega]
  exact slots_split 4 (tnW nj) (by unfold uoW t32W tnW at hsl ⊢; bv_omega)
omit G HG in
theorem FKeep.updk {f g : Nat → BitVec 64} (h : FKeep f g) (k : Nat) (hk : k = 10 ∨ k = 14 ∨ k = 15)
    (v : BitVec 64) : FKeep f (updF g k v) := by
  intro r hr; simp only [updF]; rw [if_neg (by omega)]; exact h r hr
section uo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * uoW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- `jal to_number` on `a0`, continuing after the call with registers `x1`. -/
macro "uo_tn" : tactic => `(tactic| (
  ihave ⟨Hlo, Hl⟩ := (uo_lo x nj hsl).1 $$ Hl
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hyA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold uoW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hlo K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, hn1⟩ Hl HW HJ
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
  ihave Hl := (uo_lo x nj hsl).2 $$ [Hlo Hl]
  · iframe Hlo; iapply slots_mv (by rw [hz2]) $$ Hl))
set_option hygiene false in
/-- At `40009a70`: `~a0`, boxed as an `int32`, and return. -/
macro "uo_bn_fin" hxA:ident hf:term:max hp:tacticSeq : tactic => `(tactic| (
  sl_step Hc with H1
  iterate 8 sl_step Hc
  sl_regs v hv
  iapply K $$ %v %_ [] [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨by subst hv; restore_clob $hxA, $hf⟩
  · iapply isNum_valOk
    subst hv; sl_simp; unfold IsNum; right; bv_decide
  · ipureintro; ($hp)
  iapply uo_close x nj hsl
  iframe Hl H0
  iapply ptsN_mv (by bv_omega) $$ H1))
end uo

set_option hygiene false in
/-- Assemble `uoM` from the frame pieces. -/
local macro "uo_asm" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K))
/-- `rt_unop(op, a)`: for a valid value `a`, return a valid value (or exit). -/
spec_theorem rt_unop_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * uoW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) -∗ rtWorld -∗ joinSt nj -∗
      uoK x f nj Φ (uoQ (x 10) (x 11)) -∗
      WP (AExpr.run ⟨&rt_unop#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
