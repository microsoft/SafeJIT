/-
Start-up, RV64 part of `Sep/BootMem`: the initial cells satisfy `MemOK`, and
their `bootCell` resources are byte ranges.
-/
import SafeJIT.Sep.BootMem
import SafeJIT.RV.Sep.Res

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem memOK_ofList {L : List (Addr × Cell)} {μ : Mem}
    (h : ∀ x c, (x, c) ∈ L → μ x = some c ∧ UserAddr x) : MemOK (PartialMap.ofList L) μ :=
  ⟨fun _ _ hg => (h _ _ (get?_ofList_mem hg)).1, fun _ _ hg => (h _ _ (get?_ofList_mem hg)).2⟩

variable [G : EngineGS]

/-- The initial resources of writable cells: owned bytes. -/
theorem cellsOf_bootW {p : Perm} (hw : p.w = true) : ∀ (a : Addr) (bs : List Byte),
    ([∗list] kv ∈ cellsOf a p bs, bootCell kv.1 kv.2) ⊢ bytesAt a p bs
  | _, [] => .rfl
  | a, b :: bs => by
    simp only [cellsOf, bytesQ]
    refine BigSepL.bigSepL_cons.1.trans (sep_mono ?_ (cellsOf_bootW hw (a + 1) bs))
    dsimp only [bootCell]; rw [if_pos hw]

/-- The initial resources of read-only cells: persistent bytes, coherent with the
instruction cache. -/
theorem cellsOf_bootR {p : Perm} (hw : p.w = false) : ∀ (a : Addr) (bs : List Byte),
    ([∗list] kv ∈ cellsOf a p bs, bootCell kv.1 kv.2) ⊢ bytesQ a .discard p bs ∗ cleanN a bs.length
  | _, [] => BigSepL.bigSepL_nil.1.trans sep_emp.2
  | a, b :: bs => by
    simp only [cellsOf, bytesQ, List.length_cons, cleanN]
    refine BigSepL.bigSepL_cons.1.trans ?_
    have h0 : bootCell (G := G) a ⟨p, b⟩ ⊢ a ↦ₘ{.discard} ⟨p, b⟩ ∗ cleanAt a := by
      unfold bootCell; rw [if_neg (by simp [hw])]
    iintro ⟨H0, Hr⟩
    ihave ⟨#H0, #Ht⟩ := h0 $$ H0
    ihave ⟨#Hb, #Hc⟩ := cellsOf_bootR hw (a + 1) bs $$ Hr
    iframe H0 Ht Hb Hc

end SafeJIT.Sep
