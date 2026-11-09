import JuicySteak.Jit.Dispatch
import JuicySteak.Jit.Size
namespace JuicySteak.Jit

def stratBV (o b : BitVec 8) : BitVec 64 :=
  if b = 0 then 5
  else if o = 39#8 ∨ o = 40#8 ∨ o = 41#8 then (if b = 8#8 then 4 else 0)
  else if o = 34#8 ∨ o = 35#8 ∨ o = 28#8 then (if b = 4#8 then 3 else if b = 1#8 then 1 else 0)
  else if b = 1#8 then 1
  else if b &&& 252#8 = 0#8 ∧ (o = 8#8 ∨ o = 9#8 ∨ o = 10#8 ∨ o = 11#8 ∨ o = 19#8 ∨ o = 20#8 ∨ o = 21#8 ∨
    o = 22#8 ∨ o = 23#8 ∨ o = 24#8 ∨ o = 25#8 ∨ o = 26#8 ∨ o = 27#8 ∨ o = 31#8 ∨ o = 32#8 ∨ o = 30#8) then 2
  else 0

theorem toNat8_eq {o : BitVec 8} {n : Nat} (h : n < 256) : o.toNat = n ↔ o = BitVec.ofNat 8 n := by
  constructor
  · intro e; apply BitVec.eq_of_toNat_eq; simp; omega
  · rintro rfl; simp; omega

theorem strategy_bv (i : JIn) (pc : Nat) (o b : BitVec 8) (ho : i.fc.byte pc = o.toNat)
    (hb : fbAt i pc = b.toNat) : BitVec.ofNat 64 (strategy i pc) = stratBV o b := by
  have hand : b.toNat &&& 252 = (b &&& 252#8).toNat := by simp
  unfold strategy stratBV doubleOk
  simp only [ho, hb, hand, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE,
    Sep.Op.JMP_IF_TRUE, Op.NOT, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE,
    Op.SEQ, Sep.Op.SNE, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.TONUM, FB_ARRAY, FB_BOOL, FB_INT, S_NO_FEEDBACK,
    S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE, toNat8_eq (show (0:Nat) < 256 by decide)]
  simp (disch := decide) only [toNat8_eq, apply_ite (BitVec.ofNat 64)]
  simp only [decide_eq_true_eq]
  rfl

theorem shr_mod8 (c : BitVec 64) (o : BitVec 8) : c >>> (o.toNat % 64) = c >>> (o.setWidth 64 &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : o.toNat < 2^64)]
  exact (Nat.and_two_pow_sub_one_eq_mod o.toNat 6).symm

section
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : JuicyGS]

set_option hygiene false in
macro "sclose" : tactic => `(tactic| (
  iapply K $$ Ho Hb
  ipureintro
  refine ⟨by simp only [callerSaved]; clobbers, ?_⟩
  simp only [updX] at *
  simp at *
  try simp only [shr_mod8] at *
  unfold stratBV; bv_decide))

set_option maxHeartbeats 8000000 in
theorem strategy_bin {x f : Nat → BitVec 64} {Φ : Byte → IP} {pc : Nat} {o b : BitVec 8} {dq1 dq2 : DFrac}
    (hx0 : x 0 = 0) (h12 : x 12 = BitVec.ofNat 64 pc) :
    ⊢ textCode -∗ (x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ((x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
        ∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = stratBV o b⌝ -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40005524#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Ho Hb K
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h12])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h1
  · sl_step Hc
    sl_step Hc
    sclose
  sl_step Hc with Ho
  all_goals try (simp only [updX]; simp; rw [h12])
  repeat' (first | sl_cases | sl_step Hc)
  all_goals sclose

/-- `strategy` against the model: the result register holds `strategy i pc`. -/
theorem strategy_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {i : JIn} {pc : Nat} {o b : BitVec 8}
    {dq1 dq2 : DFrac} (hx0 : x 0 = 0) (h12 : x 12 = BitVec.ofNat 64 pc)
    (ho : i.fc.byte pc = o.toNat) (hb : fbAt i pc = b.toNat) :
    ⊢ textCode -∗ (x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ((x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
        ∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 (strategy i pc)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40005524#64, x, f⟩) {{ Φ }} := by
  rw [strategy_bv i pc o b ho hb]; exact strategy_bin hx0 h12
end

end JuicySteak.Jit
