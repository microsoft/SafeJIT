import SafeJIT.Holds
import SafeJIT.Sep.Intf.Natives

/-! The interface of `SafeJIT.Sep.Globals`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- `vm_nglobals`. -/
abbrev gCount : Addr := &vm_nglobals#64
/-- `vm_global_names`. -/
abbrev gNames : Addr := &vm_global_names#64
/-- `vm_globals`. -/
abbrev gVals : Addr := &vm_globals#64
/-- The property names: `nprops` is `N`, names below `N` are interned, and the rest of
`vm_prop_names` is free. -/
def propsInv : IP := iprop(∃ N : Nat, ⌜N ≤ 4096⌝ ∗ ptsN npropsA (.own 1) rwPerm 4 (BitVec.ofNat 32 N) ∗
  (□ ∀ i, ⌜i < N⌝ → propName i) ∗ anyBytes (propNamesA + BitVec.ofNat 64 (8 * N)) (8 * (4096 - N)))
/-- The globals: the names `ns` of the `ns.length ≤ 4096` globals defined so far, the
unused name slots `rest` (all `NULL`), and `4096` valid values. -/
def globalsAt (ns rest vals : List (BitVec 64)) : IP := iprop(
  ⌜ns.length + rest.length = 4096 ∧ vals.length = 4096⌝ ∗
  ptsN gCount (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
  bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ rest.map fun _ => 0)) ∗ bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ∗
  □ ([∗list] a ∈ ns, gName a) ∗ □ ([∗list] v ∈ vals, valOk v) ∗ propsInv ∗ shapesInv ∗ icLoans)
def globalsInv : IP := iprop(∃ ns rest vals, globalsAt ns rest vals)
/-- `global_index`'s stack: its 8-word frame above `js_error`'s 170. -/
def giW : Nat := 178
/-- The continuation of `global_index`: an index below `4096`. -/
abbrev giK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' (i : Nat), ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 i ∧ i < 4096⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ globalsInv -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
section gi
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * giW ≤ (x 2).toNat)

include hsl in
omit HG hx0 hgp hsp in
theorem gi_open : slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗ word8 (x 2 - 48) ∗
      word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro Hl
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) (170 + 8) from .rfl) $$ Hl
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * giW)) (b := x 2 - 64) 170 8
    (by unfold giW at hsl ⊢; bv_omega)).1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, H4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, H5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, H6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, H7⟩, -⟩ := slots_succ.1 $$ Hf
  iframe H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iexists _; iapply ptsN_mv (by bv_omega) $$ H7
include hsl in
omit HG hx0 hgp hsp in
theorem gi_close : slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
      word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
      word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW := by
  iintro ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * giW)) (170 + 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * giW)) (b := x 2 - 64) 170 8
    (by unfold giW at hsl ⊢; bv_omega)).2
  iframe Hl
  iapply slots_succ.2; iframe H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  iapply slots_succ.2; isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  simp only [slots]; iempintro
omit HG in
theorem gName_open {a : Addr} : gName a ⊢ ∃ (pn : Perm) (s : List Byte), ⌜pn.r = true⌝ ∗ cstrQ a .discard pn s :=
  .rfl
include hx0 hgp hsp hsl in
/-- `global_index(name)` (`4000454c`): the index of the global `name`, added if new. -/
spec_theorem global_index_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ globalsInv -∗
      rtWorld -∗ giK x f Φ -∗ WP (AExpr.run ⟨&global_index#64, x, f⟩) {{ Φ }}

end gi

/-! ## `install_natives` -/

/-- Write a valid value to global `i`. -/
theorem globalsInv_set (i : Nat) (hi : i < 4096) :
    globalsInv ⊢ ∃ w0, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w0 ∗
      ∀ w, □ valOk w -∗ ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ globalsInv := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have h' : i < vals.length := by omega
  have e := arr_set (dq := .own 1) (p := rwPerm) vals [] i gVals h'
  simp only [List.append_nil] at e
  ihave ⟨Hp, Hcl⟩ := e $$ Hv
  iexists _; iframe Hp
  iintro %w #Hw Hp
  ihave Hv := Hcl $$ Hp
  iexists ns, rest, vals.set i w
  isplitl []; · ipureintro; simp [hl.1, hl.2]
  iframe Hc Hn Hv HPo
  isplit
  · imodintro; iexact Hns
  · imodintro; iapply valOks_set vals i w h'; isplit
    · iexact Hvs
    · imodintro; iexact Hw
/-- `install_natives`'s stack: its 8-word frame above `global_index`'s. -/
def inW : Nat := 186
abbrev inK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗ globalsInv -∗
    rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
section inst
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * inW ≤ (x 2).toNat)

include hx0 hgp hsp hsl in
/-- `install_natives()` (`40009fa4`): bind each native's global to a fresh native-function object. -/
spec_theorem install_natives_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗ globalsInv -∗ rtWorld -∗
      inK x f Φ -∗ WP (AExpr.run ⟨&install_natives#64, x, f⟩) {{ Φ }}

end inst

end SafeJIT.Sep
