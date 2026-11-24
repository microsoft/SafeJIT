import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.PatchBin

/-! The interface of `SafeJIT.Jit.DeoptBin`: the definitions and lemmas other modules use
(see `SafeJIT.Holds`). -/

/-! The `guards` of `struct J`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `guards`/`nguards`/`nguards_total` of the `struct J` at `j`. -/
def jGuards (j : Addr) (gs : List Nat) (tot : Nat) : IP := iprop(∃ vs : List W,
  ⌜gs.length ≤ 64 ∧ vs.length = 64 ∧ vs.take gs.length = gs.map (BitVec.ofNat 32)⌝ ∗
  bytesAt (j + 56#64) rwPerm (codeBytes vs) ∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) ∗
  ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot))


omit G in
theorem deopt_word {rs2 rs1 f3 : Nat} (h2 : rs2 < 32) (h1 : rs1 < 32) (h3 : f3 < 8) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs2) <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 f3) <<< 12#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs1) <<< 15#5) ||| 99#64))) =
      encB 0 rs2 rs1 f3 := by
  unfold encB
  rw [ofNat32_of_lt h2, ofNat32_of_lt h1, ofNat32_of_lt (show f3 < 32 by omega)]
  have : BitVec.ofNat 64 rs2 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 rs1 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 f3 < 8#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rs2 = A at *
  generalize BitVec.ofNat 64 rs1 = B at *
  generalize BitVec.ofNat 64 f3 = C at *
  bv_decide

omit G in
theorem take_set_succ {α} (vs : List α) (n : Nat) (w : α) (hn : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self (by omega)]
  simp [List.take_set]
  exact List.set_eq_of_length_le (by simp; omega)

end SafeJIT.Jit
