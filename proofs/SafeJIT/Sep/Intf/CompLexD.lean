import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompLexS

/-! The interface of `SafeJIT.Sep.CompLexD`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- A `Token`'s six words, contents unknown. -/
abbrev tokW (a : Addr) : IP :=
  iprop(∃ v0 v1 v2 v3 v4 v5 : BitVec 64, ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 v1 ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 v2 ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 v3 ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 v4 ∗ ptsN (a + 40#64) (.own 1) rwPerm 8 v5)
/-- The constants `lex`'s blank/comment loop keeps in `a7, t1, a2, a6, a3`. -/
def LxC (y : Nat → BitVec 64) : Prop :=
  y 17 = 32#64 ∧ y 6 = 4#64 ∧ y 12 = 10#64 ∧ y 16 = 47#64 ∧ y 13 = 42#64
omit G HG in
theorem LxC.upd {y : Nat → BitVec 64} (h : LxC y) {r : Nat} (hr : r ∉ [17, 6, 12, 16, 13])
    (v : BitVec 64) : LxC (updX y r v) := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [updX] <;> split <;> first | omega | assumption
/-- Prove `LxC (updX (updX y ..) ..)` from `LxC y` for writes to other registers. -/
macro "lxc" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxC.upd ?_ (by decide) _))
section lexd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hal11 hbs

/-- `4000055c`: `lex(t, l)` — lex the next token of `src + o` into `t`. -/
spec_theorem lex_spec {o : Nat} {ln : BitVec 32} :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lexK x f Φ fa src bs -∗
      slots (x 2 - 1536) 192 -∗ tokW (x 10) -∗ cpVarsF fa -∗ rtWorld -∗ lxAt (x 11) src bs o ln -∗
      WP (AExpr.run ⟨&lex#64, x, f⟩) {{ Φ }}

end lexd

end SafeJIT.Sep
