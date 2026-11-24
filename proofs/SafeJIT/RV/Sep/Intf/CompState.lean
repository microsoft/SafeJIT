import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.Sep.CompEm
import SafeJIT.Sep.Model.CompState

/-! The interface of `SafeJIT.Sep.CompState`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## Growable buffers -/

/-! ## `int16_t` arrays -/

omit HG in
theorem rtCtx_code {pm : Perm} : rtCtx pm ⊢ textCode := by
  unfold rtCtx; iintro ⟨-, H, -⟩; iexact H
/-- `xrealloc(p, n)` (`4000832c`) on a growable buffer, `0 < n`. -/
spec_theorem xrealloc_gbuf {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {p : Addr} {cap n : Nat}
    {bs : List Byte} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (h10 : x 10 = p)
    (h11 : x 11 = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ gbuf p cap bs -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ gbuf (x' 10) n bs -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&xrealloc#64, x, f⟩) {{ Φ }}

/-! ## Machine arithmetic -/

/-! ## The code buffers of a `FnState` -/

/-- The continuation of `emit_byte(s, b)` for its callers. -/
abbrev emitK (x f : Nat → BitVec 64) (fa s : Addr) (code : List Byte) (depth : List (BitVec 16))
    (tgt : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ cpVarsF fa -∗
    bufAt s (code ++ [(x 11).setWidth 8]) (depth ++ [-1]) (tgt ++ [0]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_byte(s, b)` (`40000b08`): append `b` to the code (with an unknown depth and no jump
target), growing the buffers if full; a syntax error once the function has `0xffff` bytes. -/
spec_theorem emit_byte_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {code tgt : List Byte} {depth : List (BitVec 16)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1472 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗
      bufAt (x 10) code depth tgt -∗ emitK x f fa (x 10) code depth tgt Φ -∗
      WP (AExpr.run ⟨&emit_byte#64, x, f⟩) {{ Φ }}

/-! ## The emitter state -/

/-- The continuation of `emit_op_effect(c, op, pops, pushes)`. -/
abbrev eoK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_op_effect(c, op, pops, pushes)` (`40000bec`): emit `op`, recording the depth before it
and the pending jump target; a syntax error if the depth after it exceeds `30000`. -/
spec_theorem emit_op_effect_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (h12 : x 12 = BitVec.ofNat 64 pops)
    (h13 : x 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - pops + pushes ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op pops pushes) Φ) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
