import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPPIW
import SafeJIT.Sep.CompPPIE
import SafeJIT.Sep.Intf.CompPPIAdv

/-! The interface of `SafeJIT.Sep.CompPPIOp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

omit G HG in
theorem pil_cl {x f v v' g : Nat → BitVec 64} {e e' : Em} {opn : List (Nat × Nat)} {L : List Nat}
    (h : PIL x f v g e e' opn) (hc : Clobbers v v' L)
    (hL : ∀ j ∈ L, j ∈ piL ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 23 ∧ j ≠ 24 ∧ j ≠ 25) :
    PIL x f v' g e e' opn := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := h
  refine ⟨pir_cl R hc fun j hj => ⟨(hL j hj).1, (hL j hj).2.1, (hL j hj).2.2.1⟩, hF, ?_, ?_, ?_, ?_, ?_, hok⟩
  · rw [hc 21 fun h' => (hL 21 h').2.2.2.2.1 rfl]; exact h21
  · rw [hc 23 fun h' => (hL 23 h').2.2.2.2.2.1 rfl]; exact h23
  · rw [hc 20 fun h' => (hL 20 h').2.2.2.1 rfl]; exact h20
  · rw [hc 25 fun h' => (hL 25 h').2.2.2.2.2.2.2 rfl]; exact h25
  · rw [hc 24 fun h' => (hL 24 h').2.2.2.2.2.2.1 rfl]; exact h24
omit G HG in
@[simp] theorem eoe_nc (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem eoe_nl (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem eoe_ni (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nics = e.nics := rfl
omit G HG in
theorem add1 {p : Nat} (h : p < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 1#64)) = BitVec.ofNat 64 (p + 1) := by
  have k : ∀ b : BitVec 64, b < 0x10000#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) =
      b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp
section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `40002344`: binary operator `i` binds tightly enough: consume it and dispatch on its kind. -/
spec_theorem pi_2344 {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (hi : i < 22)
    (hL : PIL x f v g e e' opn) (h9 : v 9 = BitVec.ofNat 64 (bprec i))
    (h19 : v 19 = &puncts#64 + BitVec.ofNat 64 (16 * i)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x230#64, v, g⟩) {{ Φ }}

end pi

end SafeJIT.Sep
