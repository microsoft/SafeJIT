import SafeJIT.Holds
import SafeJIT.Jit.Intf.PatchBin

/-! The interface of `SafeJIT.Jit.DeoptBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! Binary spec of `deopt_if`: emit a guard branch and record it in `guards`. -/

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
theorem take_set_succ {α} (vs : List α) (n : Nat) (w : α) (hn : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self (by omega)]
  simp [List.take_set]
  exact List.set_eq_of_length_le (by simp; omega)
/-- The continuation of `deopt_if(j, f3, rs1, rs2)`, which emits `w`. -/
abbrev deoptK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (w : W) (fb : Bool) (gs : List Nat) (tot : Nat)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗
    (if gs.length = 64 then jBuf (x 10) ws ∗ jFailed (x 10) true ∗ jGuards (x 10) gs tot
     else jBuf (x 10) (ws ++ [w]) ∗ jFailed (x 10) fb ∗ jGuards (x 10) (gs ++ [ws.length]) (tot + 1)) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `deopt_if(j, f3, rs1, rs2)` (`40005d98`). -/
spec_theorem deopt_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {fb : Bool}
    {gs : List Nat} {tot f3 rs1 rs2 : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 f3) (h12 : x 12 = BitVec.ofNat 64 rs1)
    (h13 : x 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32)
    (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ jFailed (x 10) fb -∗ jGuards (x 10) gs tot -∗
      deoptK x f os ws (encB 0 rs2 rs1 f3) fb gs tot Φ -∗ WP (AExpr.run ⟨&deopt_if#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
