import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompConst`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit J in
/-- The constant table of the `FnState` at `s`: `consts`, `nconsts` and `cap_consts`. -/
def csAt0 (s : Addr) (cs : List (BitVec 64)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜cs.length ≤ cap ∧ cap < 2 ^ 17 ∧ cs.length ≤ 65535⌝ ∗
    ptsN (s + 64#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
    ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (wordsBytes cs) ∗
    □ ([∗list] c ∈ cs, valOk c))
omit LY J in
/-- The bytes of a fresh inline cache for the property `n` (`IC` is `{shape, next, name, slot}`). -/
def icBytes (n : Nat) : List Byte := List.replicate 16 0 ++ bytesOf 4 (BitVec.ofNat 32 n) ++ List.replicate 4 0
omit LY J in
/-- The bytes of the inline caches for the properties `ns`. -/
def icsBytes (ns : List Nat) : List Byte := ns.flatMap icBytes
omit J in
/-- The `FnState`'s inline caches `ics`, `nics` and `cap_ics`. -/
def icTab (s : Addr) (n : Nat) : IP :=
  iprop(∃ (p : Addr) (cap : Nat) (ns : List Nat), ⌜ns.length = n ∧ ns.length ≤ cap ∧ ns.length < 2 ^ 16 ∧ cap < 2 ^ 17⌝ ∗
    ptsN (s + 24696#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
    ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (24 * cap) (icsBytes ns) ∗
    □ [∗list] n ∈ ns, propName n)
omit J in
/-- The constant table and the inline caches of a `FnState`. -/
def csAt (s : Addr) (cs : List (BitVec 64)) (n : Nat) : IP := iprop(csAt0 s cs ∗ icTab s n)
omit LY J in
/-- `add_const(c, v)`: the table after adding `v`. The index of `v` is `cs.idxOf v`. -/
def addC (cs : List (BitVec 64)) (v : BitVec 64) : List (BitVec 64) := if v ∈ cs then cs else cs ++ [v]
omit LY J in
omit G HG in
/-- The index `emit_const` emits is in range of the new table. -/
theorem addC_idx (cs : List (BitVec 64)) (v : BitVec 64) :
    cs.idxOf v < (addC cs v).length ∧ cs.length ≤ (addC cs v).length ∧ (addC cs v).length ≤ cs.length + 1 := by
  unfold addC
  by_cases h : v ∈ cs
  · simp only [h, if_true]; exact ⟨List.idxOf_lt_length_iff.2 h, by omega, by omega⟩
  · simp only [h, if_false, List.length_append, List.length_singleton, List.idxOf_eq_length h]; omega

end SafeJIT.Sep
