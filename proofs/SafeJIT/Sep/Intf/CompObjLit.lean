import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPPLoop
import SafeJIT.Sep.Intf.CompTokIs

/-! The interface of `SafeJIT.Sep.CompObjLit`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

omit G HG in
theorem nest_slt {n : Nat} (h : n < 1000) : (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = false := by
  have k : ∀ b : BitVec 32, b < 1000#32 → (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 1#64))) = false := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega)
/-- The continuation of `parse_prec` with `wd` words of stack. -/
abbrev ppwK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n wd : Nat) : IP :=
  iprop(∀ x' f' e', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn 1⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `parse_prec(c, prec)` (`40002b9c`) at nesting `n ≤ 1000`: it parses an expression at
nesting `n + 1` and emits code for it, or fails with "nesting too deep"; it needs `wd` words of
stack, `ppW (n + 1)` for `parse_prec_inner` and its own frame. -/
spec_theorem pp_wrap_gen {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {ls : List Loc} {n prec wd : Nat} (hwd : ppW (n + 1) + 2 ≤ wd)
    (hE : pEnv x src bs s wd) (h11 : x 11 = BitVec.ofNat 64 prec) (hp : prec ≤ 13) (hn : n ≤ 1000)
    (hI : e.Inv opn) :
    ⊢ □ PPI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppwK x f Φ fa src bs s e opn ls n wd -∗
      WP (AExpr.run ⟨&parse_prec#64, x, f⟩) {{ Φ }}

/-! ## `object_literal` -/

section ol
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW (n + 1) + 10) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `object_literal(c)` (`40002ed4`) at nesting `n ≤ 1000`, after the `{`: it parses the
properties `k: v, ...` and the closing `}`, emitting `NEW_OBJECT` and `DUP; v; SET_PROP k; POP`
for each property; it needs `ppW (n + 1) + 10` words of stack. -/
spec_theorem object_literal_spec (hinv : e.Inv opn) :
    ⊢ □ PPI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (ppW (n + 1) + 10))) (ppW (n + 1) + 10) -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗
      ppwK x f Φ fa src bs s e opn ls n (ppW (n + 1) + 10) -∗
      WP (AExpr.run ⟨&object_literal#64, x, f⟩) {{ Φ }}

end ol

end SafeJIT.Sep
