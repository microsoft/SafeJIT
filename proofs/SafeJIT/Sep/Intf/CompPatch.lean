import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompTokIs

/-! The interface of `SafeJIT.Sep.CompPatch`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The bytes of a list of `int`s. -/
def intsBytes (ps : List (BitVec 32)) : List Byte := ps.flatMap (bytesOf 4)
omit G HG in
theorem intsBytes_length (ps : List (BitVec 32)) : (intsBytes ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [intsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at ih ⊢; rw [ih]
    simp; omega
/-- A patch list `int *v, n, cap` at `a` (`v` at `a`, `n` at `a + 8`, `cap` at `a + 12`). -/
def plAt (a : Addr) (ps : List (BitVec 32)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜ps.length ≤ cap ∧ cap < 2 ^ 30⌝ ∗
    ptsN a (.own 1) rwPerm 8 p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (4 * cap) (intsBytes ps))
/-- `add_patch(&v, &n, &cap, at)`. -/
spec_theorem add_patch_spec (x f : Nat → BitVec 64) {pm : Perm} {ps : List (BitVec 32)} (Φ : Byte → IP)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) (h11 : x 11 = x 10 + 8#64) (h12 : x 12 = x 10 + 12#64)
    (hn : ps.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗ plAt (x 10) ps -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
        plAt (x 10) (ps ++ [(x 13).setWidth 32]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&add_patch#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
