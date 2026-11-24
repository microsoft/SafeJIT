import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Put

/-! The interface of `SafeJIT.Jit.JtpBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `fix` array as a list of words. -/
def fixWords (F : List (Nat × Nat)) : List W := F.flatMap fun e => [BitVec.ofNat 32 e.1, BitVec.ofNat 32 e.2]
theorem fixWords_length (F : List (Nat × Nat)) : (fixWords F).length = 2 * F.length := by
  induction F with
  | nil => rfl
  | cons e F ih => simp [fixWords] at *; omega
variable [G : EngineGS]

/-- `fix`/`nfix`/`cap_fix` of the `struct J` at `j`. -/
def jFix (j : Addr) (F : List (Nat × Nat)) : IP := iprop(∃ (p : Addr) (cap : Nat) (rest : List Byte),
  ⌜F.length ≤ cap ∧ cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 28 ∧
    (codeBytes (fixWords F) ++ rest).length = 8 * cap⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ oldBlk p (codeBytes (fixWords F) ++ rest))
end SafeJIT.Jit
