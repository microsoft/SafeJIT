import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.GetElem
import SafeJIT.RV.Sep.Object
import SafeJIT.Sep.Model.PropGet

/-! The interface of `SafeJIT.Sep.PropGet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `rt_get_prop` (`4000aafc`): `v.name` through an inline cache. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- A C string in memory is shorter than the user address space. -/
theorem wp_cstr_len {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} :
    ⊢ bytesQ a dq p (s ++ [0]) -∗ (⌜s.length < 2 ^ 47⌝ -∗ bytesQ a dq p (s ++ [0]) -∗
      WP (AExpr.run r) {{ Φ }}) -∗ WP (AExpr.run r) {{ Φ }} := by
  iintro Hb K
  by_cases hl : s.length < 2 ^ 47
  · iapply K $$ %hl Hb
  · have hi : 2 ^ 47 - a.toNat < (s ++ [0]).length := by simp; omega
    ihave ⟨-, Hc, -⟩ := (bytesQ_get _ _ a hi).1 $$ Hb
    iapply wp_cell_user $$ Hc
    iintro %hu -
    exfalso
    obtain ⟨hu, -⟩ := hu
    have ha := a.isLt
    simp only [Sys.userTop, BitVec.toNat_add, BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (a := 2 ^ 47 - a.toNat) (by omega), Nat.mod_eq_of_lt (by omega)] at hu
    omega
section heap
variable [HG : HeapGS]

set_option hygiene false in
/-- Close an `rt_get_prop` exit returning `undefined`. -/
macro "gp_undef " k:ident : tactic => `(tactic| (
  sl_regs y hy
  have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
  iapply $k:ident $$ %y %hcz [] Hi Hs HW
  subst hy; sl_simp
  unfold valOk
  iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide))
/-- `rt_get_prop(v, ic)` (`4000aafc`): property `n` of `v` through the inline cache `ic`; `undefined`
if `v` is not an object or lacks it; throws on `null` and `undefined`. -/
spec_theorem rt_get_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ propName n -∗ icCell (x 11) n -∗ slots (x 2 - 1392) 174 -∗
      rtWorld -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ icCell (x 11) n -∗ slots (x 2 - 1392) 174 -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_prop#64, x, f⟩) {{ Φ }}

end heap

end SafeJIT.Sep
