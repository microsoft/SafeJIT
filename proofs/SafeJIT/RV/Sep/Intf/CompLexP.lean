import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompLex
import SafeJIT.RV.Sep.LexTbl
import SafeJIT.Sep.Model.CompLexP

/-! The interface of `SafeJIT.Sep.CompLexP`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The registers the punctuator loop may change: also `s5`–`s7`. -/
def lxClobP : List Nat := 21 :: 22 :: 23 :: lxClob
def LxQ (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y lxClobP ∧ y 2 = x 2 - 96 ∧ y 8 = x 11 ∧ y 9 = x 10
omit G HG in
theorem LxQ.upd {x y : Nat → BitVec 64} (h : LxQ x y) {r : Nat} (hr : r ∈ lxClobP) (r2 : r ≠ 2)
    (r8 : r ≠ 8) (r9 : r ≠ 9) (v : BitVec 64) : LxQ x (updX y r v) := by
  obtain ⟨hc, h2, h8, h9⟩ := h
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · have : j ≠ r := fun e => hj (e ▸ hr)
    simp only [updX, this, _root_.false_and, if_false]; exact hc j hj
  all_goals simp only [updX]; split <;> first | omega | assumption
macro "lxq" h:term : tactic => `(tactic| repeat' (first | exact $h |
  refine LxQ.upd ?_ (by decide) (by decide) (by decide) (by decide) _))
section lexp
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hal11 : (x 11).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)

include hx0 hgp hsp hsl hal hal11 hbs in
/-- `40000884`: a punctuator at `src + o`. -/
spec_theorem lex_punct {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32}
    (hy : LxR x y) (hg : FAgS f g) (h18 : y 18 = src + BitVec.ofNat 64 o)
    (h19 : y 19 = ln.signExtend 64) (ho : o ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ lxP x f Φ fa src bs -∗
      lxAt (x 11) src bs o ln -∗ WP (AExpr.run ⟨&lex+0x328#64, y, g⟩) {{ Φ }}

end lexp

end SafeJIT.Sep
