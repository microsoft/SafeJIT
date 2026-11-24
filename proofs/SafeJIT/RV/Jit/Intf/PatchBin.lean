import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.LiBin

/-! The interface of `SafeJIT.Jit.PatchBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! Binary spec of `patch_to`: rewrite the offset of an emitted branch or jump in place. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `j->failed` of the `struct J` at `j`. -/
def jFailed (j : Addr) (fb : Bool) : IP :=
  ptsN (j + 344#64) (.own 1) rwPerm 1 (if fb then (1 : BitVec (8 * 1)) else 0)
theorem code_upd (ws : List W) (rest : List Byte) (b : Addr) (i : Nat) (hi : i < ws.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws.set i w) ++ rest)) := by
  have e : ∀ w, codeBytes (ws.set i w) ++ rest =
      codeBytes (ws.take i) ++ (bytesOf 4 w ++ (codeBytes (ws.drop (i + 1)) ++ rest)) := by
    intro w; rw [List.set_eq_take_append_cons_drop, if_pos hi]; simp [codeBytes, List.append_assoc]
  have e0 : codeBytes ws ++ rest =
      codeBytes (ws.take i) ++ (bytesOf 4 ws[i] ++ (codeBytes (ws.drop (i + 1)) ++ rest)) := by
    have := e ws[i]; rw [List.set_getElem_self] at this; exact this
  have hl : (codeBytes (ws.take i)).length = 4 * i := by rw [codeBytes_length]; simp; omega
  rw [e0]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w Hw
  rw [e w]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [hl, ← ptsN_eq_bytes]
  iframe Hw
  simp only [bytesOf_length]; iexact H3
spec_theorem patch_bin {x f : Nat → BitVec 64} {Φ : Byte → IP} {ws : List W} {fb : Bool} {at_ t : Nat}
    (hx0 : x 0 = 0) (hat : at_ < ws.length) (ht : t < 2 ^ 28) (hj : (x 10).toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 at_) (h12 : x 12 = BitVec.ofNat 64 t) :
    ⊢ textCode -∗ jBuf (x 10) ws -∗ jFailed (x 10) fb -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        jBuf (x 10) (ws.set at_ (patchW (ws.getD at_ 0) (poff at_ t))) -∗
        jFailed (x 10) (fb || !patchOk (ws.getD at_ 0) (poff at_ t)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_to#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
