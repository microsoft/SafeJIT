import SafeJIT.RV.Jit.Intf.StrategyBin
import SafeJIT.RV.Jit.Intf.Dispatch
import SafeJIT.RV.Jit.Size
namespace SafeJIT.Jit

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

section
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
theorem strategy_bin {x f : Nat → BitVec 64} {Φ : Byte → IP} {pc : Nat} {o b : BitVec 8} {dq1 dq2 : DFrac}
    (hx0 : x 0 = 0) (h12 : x 12 = BitVec.ofNat 64 pc) :
    ⊢ textCode -∗ (x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ((x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
        ∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = stratBV o b⌝ -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strategy#64, x, f⟩) {{ Φ }} := by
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

spec_holds strategy_spec := by
  rw [strategy_bv i pc o b ho hb]; exact strategy_bin hx0 h12

end

end SafeJIT.Jit
