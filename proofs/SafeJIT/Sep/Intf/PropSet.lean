import SafeJIT.Holds
import SafeJIT.Sep.Intf.PropGet
import SafeJIT.Sep.Intf.SetElem

/-! The interface of `SafeJIT.Sep.PropSet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `rt_set_prop` (`4000ac08`): `v.name = x` through an inline cache, adding the property (a
shape transition) if needed. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem nodup_len_le {N : Nat} {ns : List Nat} (hd : ns.Nodup) (h : ∀ m ∈ ns, m < N) : ns.length ≤ N := by
  have := (List.subperm_of_subset hd (l₂ := List.range N) (fun m hm => List.mem_range.2 (h m hm))).length_le
  simpa using this
theorem ptsN8_ne {a b : Addr} {w v : BitVec (8 * 8)} {dq : DFrac} {p p' : Perm} :
    ⊢ ptsN a (.own 1) p 8 w -∗ ptsN b dq p' 8 v -∗ ⌜a ≠ b⌝ := by
  simp only [ptsN, ptsC]
  iintro ⟨H1, -⟩ ⟨H2, -⟩
  iapply ghost_map_elem_ne $$ H1 H2
section sp
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end sp

section heap
variable [HG : HeapGS]

end heap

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
section heap2
variable [HG : HeapGS]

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
section sp2
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hstk : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hstk

end sp2

set_option hygiene false in
/-- `Clobbers x z callerSaved` after `rt_set_prop`'s early returns. -/
macro "sp_rclob" : tactic => `(tactic| (
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  rcases (show j = 1 ∨ j = 2 ∨ j = 9 ∨ j = 19 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 9 ∧ j ≠ 19) by omega)
    with rfl | rfl | rfl | rfl | h
  · simp
  · simp <;> bv_omega
  · simp
  · simp
  · have : j ≠ 10 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
    simp [h, this]))
/-- `rt_set_prop(v, ic, w)` (`4000ac08`): set property `n` of `v` to `w` through the inline cache
`ic` (a no-op unless `v` is an object), returning `w`; throws on `null` and `undefined`. -/
spec_theorem rt_set_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 12) -∗ □ propName n -∗ icCell (x 11) n -∗
      slots (x 2 - 1424) 178 -∗ rtWorld -∗ shapesInv -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = x 12⌝ -∗ icCell (x 11) n -∗ slots (x 2 - 1424) 178 -∗
        rtWorld -∗ shapesInv -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_set_prop#64, x, f⟩) {{ Φ }}

end heap2

end SafeJIT.Sep
