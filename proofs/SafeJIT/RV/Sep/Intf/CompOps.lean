import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompOps

/-! The interface of `SafeJIT.Sep.CompOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- A jump to `emit_op_effect` after setting up caller-saved argument registers. -/
spec_theorem eo_jump {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : Clobbers x v callerSaved)
    (h10 : v 10 = x 10) (h11 : v 11 = BitVec.ofNat 64 op) (h12 : v 12 = BitVec.ofNat 64 pops)
    (h13 : v 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - pops + pushes ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op pops pushes) Φ) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, v, f⟩) {{ Φ }}

omit G HG in
theorem cs_upd {x y : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : Clobbers x y callerSaved) (hj : j ∈ callerSaved) : Clobbers x (updX y j w) callerSaved := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, _root_.false_and, if_false]; exact h i hi
macro "cs_clob" h:term : tactic =>
  `(tactic| repeat' (first | exact $h | refine cs_upd ?_ (by decide)))
macro "cp_tac" : tactic => `(tactic| ((simp only [cPops, cPushes]; repeat' split) <;> omega))
/-- `emit_op(c, op)` (`40000cb0`). -/
spec_theorem emit_op_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op (cPops op) (cPushes op)) Φ) -∗
      WP (AExpr.run ⟨&emit_op#64, x, f⟩) {{ Φ }}

/-! ## Bytes, jumps -/

/-- `emit_byte(fs, b)` on the whole emitter state. -/
spec_theorem emit_byte_em {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {e : Em} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1472 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ emAt (x 10) e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ cpVarsF fa -∗
        emAt (x 10) (e.emitByte ((x 11).setWidth 8)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte#64, x, f⟩) {{ Φ }}

/-- `emit_jump(c, op)` (`40000d74`): a jump with a placeholder operand; returns the operand's
position. -/
spec_theorem emit_jump_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1536) 192 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = BitVec.ofNat 64 (e.len + 1)⌝ -∗
        ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗
        slots (x 2 - 1536) 192 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump#64, x, f⟩) {{ Φ }}

/-- `patch_jump(c, at)` (`40000438`). -/
spec_theorem patch_jump_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {a : Nat}
    (hx0 : x 0 = 0) (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 a) (ha : a + 1 < e.len) :
    ⊢ □ cCtx pm fa fn -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.patch a) -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_jump#64, x, f⟩) {{ Φ }}

/-- `emit_jump_back(c, t)` (`40000dbc`): a jump to `t`, which becomes a jump target. -/
spec_theorem emit_jump_back_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {tg : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1552 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 tg) (ht : tg < e.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1552) 194 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp ≤ 30000⌝ -∗
        slots (x 2 - 1552) 194 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.jumpBack tg) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_jump_back#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
