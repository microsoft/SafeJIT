import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompLexP

/-! The interface of `SafeJIT.Sep.CompLexS`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The source byte at `j` (`0` past the end). -/
abbrev lb (bs : List Byte) (j : Nat) : Byte := (bs ++ [0]).getD j 0
omit G HG in
theorem byte_sw {b c : Byte} : b.setWidth 64 = c.setWidth 64 ↔ b = c := by
  constructor <;> intro h <;> bv_decide
/-- The copy loop's constants: `a6 = '\\'`, `a0 = '\n'`, `a7 = 'r'`, `t4 = 't'`, `t3 = '0'`, `t1 = 'n'`. -/
def SK (y : Nat → BitVec 64) : Prop :=
  y 16 = 92#64 ∧ y 10 = 10#64 ∧ y 17 = 114#64 ∧ y 29 = 116#64 ∧ y 28 = 48#64 ∧ y 6 = 110#64
omit G HG in
theorem SK.upd {y : Nat → BitVec 64} (h : SK y) {r : Nat} (h1 : r ≠ 16) (h2 : r ≠ 10) (h3 : r ≠ 17)
    (h4 : r ≠ 29) (h5 : r ≠ 28) (h6 : r ≠ 6) (v : BitVec 64) : SK (updX y r v) := by
  obtain ⟨a, b, c, d, e, g⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [updX] <;> split <;> first | omega | assumption
macro "skr" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine SK.upd ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _))
section lexs
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)

include hx0 hgp hsp hsl hal hal11 hbs in
/-- `400006ec`: a string literal opening with the quote at `src + o`. -/
spec_theorem lex_str {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} (hy : LxR x y) (hg : FAgS f g)
    (h18 : y 18 = src + BitVec.ofNat 64 o) (h19 : y 19 = ln.signExtend 64)
    (ho : o < bs.length) (hq : lb bs o ≠ 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x190#64, y, g⟩) {{ Φ }}

end lexs

end SafeJIT.Sep
