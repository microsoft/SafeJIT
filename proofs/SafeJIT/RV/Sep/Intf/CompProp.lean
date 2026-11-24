import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompConst

/-! The interface of `SafeJIT.Sep.CompProp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The registers `emit_prop` keeps (all callee-saved ones but `ra`, `sp`, `s0`–`s4`). -/
def EpP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ∉ [1, 2, 8, 9, 18, 19, 20] → v k = x k
omit G HG in
theorem epP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : EpP x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19, 20] ∨ j ∈ callerSaved) : EpP x (updX v j w) := by
  intro k hk hl
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · exact hl hj
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk hl
macro "ep_tac" : tactic => `(tactic| ((repeat (refine epP_upd ?_ (by decide))); first | assumption | exact fun _ _ _ => rfl))
/-- `EpP` while `s5` is in use. -/
def EpQ (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ∉ [1, 2, 8, 9, 18, 19, 20, 21] → v k = x k
omit G HG in
theorem epQ_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : EpQ x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19, 20, 21] ∨ j ∈ callerSaved) : EpQ x (updX v j w) := by
  intro k hk hl
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · exact hl hj
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk hl
omit G HG in
theorem epQ_of {x v : Nat → BitVec 64} (h : EpP x v) : EpQ x v :=
  fun k hk hl => h k hk (by simp at hl ⊢; omega)
macro "eq_tac" : tactic => `(tactic| ((repeat (refine epQ_upd ?_ (by decide))); first | assumption | exact epQ_of ‹_›))
/-- The continuation of `emit_prop(c, op, nm)` on the emitter `e`. -/
abbrev epropK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (op : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗
    slots (x 2 - 1584) 198 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
    icTab s (e.nics + 1) -∗
    emAt s ({ e with nics := e.nics + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b e.nics)) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_prop(c, op, nm)` (`40000e54`): `op` with a fresh inline cache for the property `nm`; a syntax
error if the function already has `65535` of them. -/
spec_theorem emit_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {nm op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (h12 : x 12 = BitVec.ofNat 64 nm) (hop : op < 256)
    (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName nm -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ icTab s e.nics -∗ epropK x f fa s e op Φ -∗
      WP (AExpr.run ⟨&emit_prop#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
