import SafeJIT.Holds
import SafeJIT.Jit.Intf.Put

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
/-- The continuation of `jump_to_pc(j, t)`. -/
abbrev jtpK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (F : List (Nat × Nat)) (t : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [encJ 0 ZERO]) -∗ jFix (x 10) (F ++ [(ws.length, t)]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `jump_to_pc(j, t)`: record a fixup `(len, t)` and emit a placeholder `j 0`. -/
spec_theorem jtp_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {F : List (Nat × Nat)} {t : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (hl : ws.length + 1 < 2 ^ 28) (hF : F.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ jFix (x 10) F -∗
      jtpK x f os ws F t Φ -∗ WP (AExpr.run ⟨&jump_to_pc#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
