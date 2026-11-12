import JuicySteakX86.BridgeGrp3Base
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! Helpers for `BridgeCc` (condition-code results). -/

theorem extract1_shift {w : Nat} (x : BitVec w) (c : BitVec 4) :
    x.extractLsb' c.toNat 1 = (x >>> c).setWidth 1 := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.ushiftRight_eq']

/-- Register `i`, read at index type `gpr_idx` (see `gpr8`). -/
def gprAt (f : Regs) (i : Nat) : BitVec 64 :=
  @getElem! (RegisterType GPR) gpr_idx (BitVec 64) _ _ _ (f GPR) i

theorem blend_ext {w : Nat} (x : BitVec 1) (a b : BitVec w) :
    (a &&& ~~~x.signExtend w ||| b &&& x.signExtend w) = if x = 1#1 then b else a := by
  split
  · subst_vars; ext i hi; simp [BitVec.getElem_signExtend]
  · have : x = 0#1 := by bv_decide
    subst this; ext i hi; simp [BitVec.getElem_signExtend]

theorem bit_ext (x : BitVec 1) : ((x.setWidth 8).setWidth 64 : BitVec 64) = if x = 1#1 then 1 else 0 := by
  split <;> bv_decide

end JuicySteak.X86
