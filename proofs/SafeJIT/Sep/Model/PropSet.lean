import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.PropGet
import SafeJIT.Sep.Model.SetElem
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.PropSet`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
omit G in
theorem nodup_len_le {N : Nat} {ns : List Nat} (hd : ns.Nodup) (h : ∀ m ∈ ns, m < N) : ns.length ≤ N := by
  have := (List.subperm_of_subset hd (l₂ := List.range N) (fun m hm => List.mem_range.2 (h m hm))).length_le
  simpa using this
omit LY J in
theorem ptsN8_ne {a b : Addr} {w v : BitVec (8 * 8)} {dq : DFrac} {p p' : Perm} :
    ⊢ ptsN a (.own 1) p 8 w -∗ ptsN b dq p' 8 v -∗ ⌜a ≠ b⌝ := by
  simp only [ptsN, ptsC]
  iintro ⟨H1, -⟩ ⟨H2, -⟩
  iapply ghost_map_elem_ne $$ H1 H2
omit LY J in
/-- Append a word to the slots of an object. -/
theorem obj_push (vs : List (BitVec 64)) (rest : List Byte) (d : Addr) (hr : 8 ≤ rest.length) :
    bytesAt d rwPerm (wordsBytes vs ++ rest) ⊢ word8 (d + BitVec.ofNat 64 (8 * vs.length)) ∗
      ∀ w, ptsN (d + BitVec.ofNat 64 (8 * vs.length)) (.own 1) rwPerm 8 w -∗
        bytesAt d rwPerm (wordsBytes (vs ++ [w]) ++ rest.drop 8) := by
  iintro H
  ihave ⟨H1, -, H3, H4⟩ := arr_ext_open vs rest d vs.length (Nat.le_refl _) (by omega) $$ H
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  iframe H3
  iintro %w Hw
  have hc := arr_ext_close vs (rest.drop 8) d 0 w
  simp only [List.replicate, List.append_nil, Nat.add_zero] at hc
  iapply hc
  iframe H1
  isplitr
  · simp [wordsBytes]; iempintro
  isplitl [Hw]; · iexact Hw
  iexact H4
section
variable [HG : HeapGS]
omit J in
theorem objO_close {p sh d : Addr} {cap : Nat} {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      shapeAt sh ns -∗ ([∗list] v ∈ vs, valOk v) -∗ objBodyO p := by
  iintro Hcap Hsh Hdp Hm Hsa Hvs
  unfold objBodyO objRaw
  iexists sh, ns, vs
  isplitl [Hcap Hsh Hdp Hm]
  · iexists cap, d, rest
    isplitr; · ipureintro; exact hc
    isplitl [Hcap]; · iexact Hcap
    isplitl [Hsh]; · iexact Hsh
    isplitl [Hdp]; · iexact Hdp
    iexact Hm
  isplitl [Hsa]; · iexact Hsa
  iexact Hvs
end


end SafeJIT.Sep
