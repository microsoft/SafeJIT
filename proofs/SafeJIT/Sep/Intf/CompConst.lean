import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPop

/-! The interface of `SafeJIT.Sep.CompConst`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The constant table of the `FnState` at `s`: `consts`, `nconsts` and `cap_consts`. -/
def csAt0 (s : Addr) (cs : List (BitVec 64)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜cs.length ≤ cap ∧ cap < 2 ^ 17 ∧ cs.length ≤ 65535⌝ ∗
    ptsN (s + 64#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
    ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (wordsBytes cs) ∗
    □ ([∗list] c ∈ cs, valOk c))
/-- The bytes of a fresh inline cache for the property `n` (`IC` is `{shape, next, name, slot}`). -/
def icBytes (n : Nat) : List Byte := List.replicate 16 0 ++ bytesOf 4 (BitVec.ofNat 32 n) ++ List.replicate 4 0
/-- The bytes of the inline caches for the properties `ns`. -/
def icsBytes (ns : List Nat) : List Byte := ns.flatMap icBytes
/-- The `FnState`'s inline caches `ics`, `nics` and `cap_ics`. -/
def icTab (s : Addr) (n : Nat) : IP :=
  iprop(∃ (p : Addr) (cap : Nat) (ns : List Nat), ⌜ns.length = n ∧ ns.length ≤ cap ∧ ns.length < 2 ^ 16 ∧ cap < 2 ^ 17⌝ ∗
    ptsN (s + 24696#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
    ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (24 * cap) (icsBytes ns) ∗
    □ [∗list] n ∈ ns, propName n)
/-- The constant table and the inline caches of a `FnState`. -/
def csAt (s : Addr) (cs : List (BitVec 64)) (n : Nat) : IP := iprop(csAt0 s cs ∗ icTab s n)
/-- `add_const(c, v)`: the table after adding `v`. The index of `v` is `cs.idxOf v`. -/
def addC (cs : List (BitVec 64)) (v : BitVec 64) : List (BitVec 64) := if v ∈ cs then cs else cs ++ [v]
omit G HG in
/-- The index `emit_const` emits is in range of the new table. -/
theorem addC_idx (cs : List (BitVec 64)) (v : BitVec 64) :
    cs.idxOf v < (addC cs v).length ∧ cs.length ≤ (addC cs v).length ∧ (addC cs v).length ≤ cs.length + 1 := by
  unfold addC
  by_cases h : v ∈ cs
  · simp only [h, if_true]; exact ⟨List.idxOf_lt_length_iff.2 h, by omega, by omega⟩
  · simp only [h, if_false, List.length_append, List.length_singleton, List.idxOf_eq_length h]; omega
/-- The continuation of `emit_const`. -/
abbrev ecK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (cs : List (BitVec 64)) (val : BitVec 64)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp + 1 ≤ 30000⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
    cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) e.nics -∗
    emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_const(c, val)` (`40000f68`), framing the inline caches. -/
spec_theorem emit_const_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (h11 : x 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ csAt s cs e.nics -∗ ecK x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
