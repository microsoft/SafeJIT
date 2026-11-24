import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Interp
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpRun`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit J in
theorem vstk_add : ∀ (vs ws : List (BitVec 64)) (a : Addr),
    vstk a (vs ++ ws) ⊣⊢ vstk a vs ∗ vstk (a + BitVec.ofNat 64 (8 * vs.length)) ws
  | [], ws, a => by simp only [List.nil_append, vstk, List.length_nil, Nat.mul_zero, BitVec.add_zero]; exact emp_sep.symm
  | v :: vs, ws, a => by
    simp only [List.cons_append, vstk, List.length_cons]
    rw [show a + BitVec.ofNat 64 (8 * (vs.length + 1)) = a + 8 + BitVec.ofNat 64 (8 * vs.length) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (sep_congr .rfl (vstk_add vs ws (a + 8)))).trans
      ((sep_congr .rfl sep_assoc.symm).trans sep_assoc.symm)
omit J in
theorem vstk_split {a b : Addr} (vs ws : List (BitVec 64)) (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a (vs ++ ws) ⊣⊢ vstk a vs ∗ vstk b ws := hb ▸ vstk_add vs ws a
omit J in
/-- Values at `a` extend the lower roots `rs` at `B` right below `a`. -/
theorem vstk_roots {B a : Addr} (rs vs : List (BitVec 64)) (h : B.toNat + 8 * rs.length = a.toNat) :
    vstk B rs ∗ vstk a vs ⊣⊢ vstk B (rs ++ vs) :=
  (vstk_split rs vs (by
    have := a.isLt
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)).symm
omit J in
theorem vstk_one {a : Addr} {v : BitVec 64} : vstk a [v] ⊣⊢ ptsN a (.own 1) rwPerm 8 v ∗ □ valOk v := by
  simp only [vstk]; exact sep_congr .rfl sep_emp
omit J in
theorem vstk_slots : ∀ (vs : List (BitVec 64)) (a : Addr), vstk a vs ⊢ slots a vs.length
  | [], _ => .rfl
  | v :: vs, a => by
    simp only [vstk, slots, List.length_cons]
    iintro ⟨H, -, Hs⟩
    isplitl [H]; · iexists v; iexact H
    iapply vstk_slots vs (a + 8) $$ Hs
omit J in
theorem vstk_valOk : ∀ (vs : List (BitVec 64)) (a : Addr),
    vstk a vs ⊢ vstk a vs ∗ □ [∗list] v ∈ vs, valOk v
  | [], _ => by simp only [vstk, BigSepL.bigSepL_nil]; iintro H; iframe H; imodintro; iempintro
  | v :: vs, a => by
    simp only [vstk, BigSepL.bigSepL_cons]
    iintro ⟨H, #Hv, Hs⟩
    ihave ⟨Hs, #Hvs⟩ := vstk_valOk vs (a + 8) $$ Hs
    iframe H Hs
    isplitr; · iexact Hv
    isplitr; · iexact Hv
    iexact Hvs
omit J in
/-- Access to entry `i` of the VM stack. -/
theorem vstk_get : ∀ (vs : List (BitVec 64)) (i : Nat) (a : Addr) (h : i < vs.length),
    vstk a vs ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗ □ valOk vs[i] ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ vstk a (vs.set i w))
  | v :: vs, 0, a, _ => by
    simp only [vstk, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨H, #Hv, Hs⟩
    iframe H; isplitr; · iexact Hv
    iintro %w H #Hw
    iframe H Hs; iexact Hw
  | v :: vs, i + 1, a, h => by
    simp only [vstk, List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨H, #Hv, Hs⟩
    rw [show a + BitVec.ofNat 64 (8 * (i + 1)) = a + 8 + BitVec.ofNat 64 (8 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    ihave ⟨Hi, #Hvi, Hcl⟩ := vstk_get vs i (a + 8) (by simp at h; omega) $$ Hs
    iframe Hi; isplitr; · iexact Hvi
    iintro %w Hw #Hww
    iframe H; isplitr; · iexact Hv
    iapply Hcl $$ Hw Hww
omit LY J in
/-- The registers the interpreter loop may change: all but `tp` (and the indices past `x31`). -/
def loopRegs : List Nat :=
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31]
omit LY J in
omit G HG in
theorem mem_lr {j : Nat} (h1 : j < 32) (h2 : j ≠ 4) : j ∈ loopRegs := by
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega
omit LY J in
/-- Facts about the activation fixed by `vm_call`'s entry: the function is well-formed and
its frame (`nlocals + maxStack` words at `a`) fits below `vm_stack_end`. -/
structure Fix (fi : FnInfo) (a E : Addr) (m : Nat) : Prop where
  wf : fi.fc.CodeWF
  ncs : fi.consts.length = fi.fc.nconsts
  al : a.toNat % 8 = 0
  top : a.toNat + 8 * m = E.toNat
  E47 : E.toNat ≤ 2 ^ 47
  fits : fi.fc.nlocals + fi.fc.maxStack ≤ m
  tg : fi.fc.TgtWF fi.tgts
omit J in
theorem objAt_fn {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.fc.CodeWF ∧ fi.nparams ≤ fi.fc.nlocals ∧ fi.consts.length = fi.fc.nconsts ∧
      fi.tgts.length = fi.fc.len ∧ fi.constsP.toNat % 8 = 0 ∧ fi.depthP.toNat % 2 = 0 ∧
      fi.fc.WalkWF ∧ fi.fc.TgtWF fi.tgts⌝ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨%h, -⟩, -⟩
  ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
omit J in
/-- A byte of a live function's code. -/
theorem code_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    objAt p (.fn fi) ⊢ (fi.codeP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.fc.code.getD i 0⟩ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  iexact Hb
omit J in
theorem objAt_al {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ ⌜p.toNat % 16 = 0 ∧ p.toNat < 2 ^ 47⌝ := by
  unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.2⟩
omit J in
theorem vstk_push {a b : Addr} {vs : List (BitVec 64)} {v : BitVec 64}
    (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a vs ∗ ptsN b (.own 1) rwPerm 8 v ∗ □ valOk v ⊢ vstk a (vs ++ [v]) := by
  refine .trans ?_ (vstk_split vs [v] hb).2
  exact sep_mono .rfl vstk_one.2
omit J in
theorem vstk_pop {a b : Addr} {vs : List (BitVec 64)} {v : BitVec 64}
    (hb : b = a + BitVec.ofNat 64 (8 * vs.length)) :
    vstk a (vs ++ [v]) ⊢ vstk a vs ∗ ptsN b (.own 1) rwPerm 8 v ∗ □ valOk v :=
  (vstk_split vs [v] hb).1.trans (sep_mono .rfl vstk_one.1)
omit J in
/-- Read entry `i` of the VM stack. -/
theorem vstk_read {a : Addr} (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    vstk a vs ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] ∗ □ valOk vs[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 vs[i] -∗ vstk a vs) := by
  iintro H
  ihave ⟨Hp, #Hv, Hcl⟩ := vstk_get vs i a h $$ H
  iframe Hp; isplitr; · iexact Hv
  iintro Hp
  ihave H := Hcl $$ %vs[i] Hp Hv
  rw [List.set_getElem_self]
  iexact H
section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem pop1 {st : List (BitVec 64)} (h : 1 ≤ st.length) : ∃ s v, st = s ++ [v] := by
  rcases List.eq_nil_or_concat st with rfl | ⟨s, v, rfl⟩
  · simp at h
  · exact ⟨s, v, by simp⟩
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
theorem slots_give1 {b c : Addr} {n : Nat} {w : BitVec 64} (hc : c = b + 8) :
    ptsN b (.own 1) rwPerm 8 w ∗ slots c n ⊢ slots b (n + 1) := by
  subst hc; iintro ⟨H, Hs⟩; iapply slots_succ.2; iframe Hs; iexists w; iexact H
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem depth_pc {fc : FnCode} {pc k : Nat} (h : fc.depthAt pc = k) : pc < fc.len := by
  unfold FnCode.depthAt at h; split at h <;> omega
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem wf_at {fc : FnCode} {pc k : Nat} (hw : fc.CodeWF) (h : fc.depthAt pc = k) : fc.InstWF pc k := by
  have := hw.2.2.2.2.2 pc (by omega)
  rwa [h] at this
end


end SafeJIT.Sep
