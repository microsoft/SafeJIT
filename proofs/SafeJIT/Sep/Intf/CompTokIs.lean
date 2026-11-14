import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompTok

/-! The interface of `SafeJIT.Sep.CompTokIs`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

omit HG in
theorem ti_unframe (s : Addr) : slots (s - 32) 4 ⊢
    (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, -⟩
  iframe
omit HG in
theorem ti_frame (s : Addr) (b c d e : BitVec 64) :
    sv (s - 32) b ∗ sv (s - 24) c ∗ sv (s - 16) d ∗ sv (s - 8) e ⊢ slots (s - 32) 4 := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3⟩
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  iempintro
/-- `tok_is(t, s)`: only reads the token, its source and `s`; the answer is unconstrained. -/
spec_theorem tok_is_spec (x f : Nat → BitVec 64) {src : Addr} {bs : List Byte} {t : Tok} {p : Perm}
    {s : List Byte} (hp : p.r = true) (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 32 ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&tok_is#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
