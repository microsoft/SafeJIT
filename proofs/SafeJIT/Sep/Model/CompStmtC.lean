import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompStmtB
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompStmtC`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
omit G HG in
theorem filter_key {a d : Nat} {opn : List (Nat × Nat)} (h : (((a, d) :: opn).map Prod.fst).Nodup) :
    ((a, d) :: opn).filter (·.1 ≠ a) = opn := by
  simp only [List.map_cons, List.nodup_cons] at h
  rw [List.filter_cons_of_neg (by simp)]
  apply List.filter_eq_self.2
  intro p hp
  simp only [ne_eq, decide_eq_true_eq]
  intro hpa
  exact h.1 (hpa ▸ List.mem_map_of_mem (f := Prod.fst) hp)
omit LY J in
omit G HG in
/-- Patching the newest open jump. -/
theorem Em.patch_inv' {e : Em} {a d : Nat} {opn : List (Nat × Nat)} (hI : e.Inv ((a, d) :: opn))
    (hd : d = e.sp) : (e.patch a).Inv opn ∧ e.Ext (e.patch a) := by
  subst hd
  have := e.patch_inv hI (List.mem_cons_self ..)
  rwa [filter_key hI.2.2.2.2.2.2.2.2.2.2.2.1] at this
omit LY J in
omit G HG in
@[simp] theorem Em.patch_sp (e : Em) (a : Nat) : (e.patch a).sp = e.sp := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.patch_nc (e : Em) (a : Nat) : (e.patch a).nconsts = e.nconsts := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.patch_nl (e : Em) (a : Nat) : (e.patch a).nlocals = e.nlocals := rfl
omit LY J in
omit G HG in
@[simp] theorem Em.patch_ni (e : Em) (a : Nat) : (e.patch a).nics = e.nics := rfl
omit LY J in
omit G HG in
theorem ChCt.ext {e e' : Em} {L L' : List Lp} (h : ChCt e L) (hX : e.Ext e') (hs : e'.sp = e.sp)
    (hL : L'.map Lp.hd = L.map Lp.hd) : ChCt e' L' := by
  intro l' hl' t ht
  have hm : l'.hd ∈ L.map Lp.hd := hL ▸ List.mem_map_of_mem hl'
  obtain ⟨l, hl, he⟩ := List.mem_map.1 hm
  have hct : l.ct = l'.ct := congrArg Prod.snd he
  rw [hs]; exact hX.2.1 _ _ (h l hl t (hct ▸ ht))

end SafeJIT.Sep
