import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Dispatch
import SafeJIT.RV.Jit.Size

/-! The interface of `SafeJIT.Jit.StrategyBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit

def stratBV (o b : BitVec 8) : BitVec 64 :=
  if b = 0 then 5
  else if o = 39#8 ∨ o = 40#8 ∨ o = 41#8 then (if b = 8#8 then 4 else 0)
  else if o = 34#8 ∨ o = 35#8 ∨ o = 28#8 then (if b = 4#8 then 3 else if b = 1#8 then 1 else 0)
  else if b = 1#8 then 1
  else if b &&& 252#8 = 0#8 ∧ (o = 8#8 ∨ o = 9#8 ∨ o = 10#8 ∨ o = 11#8 ∨ o = 19#8 ∨ o = 20#8 ∨ o = 21#8 ∨
    o = 22#8 ∨ o = 23#8 ∨ o = 24#8 ∨ o = 25#8 ∨ o = 26#8 ∨ o = 27#8 ∨ o = 31#8 ∨ o = 32#8 ∨ o = 30#8) then 2
  else 0
theorem shr_mod8 (c : BitVec 64) (o : BitVec 8) : c >>> (o.toNat % 64) = c >>> (o.setWidth 64 &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : o.toNat < 2^64)]
  exact (Nat.and_two_pow_sub_one_eq_mod o.toNat 6).symm
section
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

set_option hygiene false in
macro "sclose" : tactic => `(tactic| (
  iapply K $$ Ho Hb
  ipureintro
  refine ⟨by simp only [callerSaved]; clobbers, ?_⟩
  simp only [updX] at *
  simp at *
  try simp only [shr_mod8] at *
  unfold stratBV; bv_decide))
/-- `strategy` against the model: the result register holds `strategy i pc`. -/
spec_theorem strategy_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {i : JIn} {pc : Nat} {o b : BitVec 8}
    {dq1 dq2 : DFrac} (hx0 : x 0 = 0) (h12 : x 12 = BitVec.ofNat 64 pc)
    (ho : i.fc.byte pc = o.toNat) (hb : fbAt i pc = b.toNat) :
    ⊢ textCode -∗ (x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ((x 10 + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, o⟩ -∗ (x 11 + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
        ∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 (strategy i pc)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&strategy#64, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
