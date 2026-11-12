import JuicySteak.Sep.PropSet
import JuicySteak.Sep.InterpRun

/-! The property operations of the interpreter (`run_prop_op`, `40004d74`), and the loans of
inline caches out of their functions' bodies they rely on. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ### Lending inline caches -/

/-- The inline caches of a live function. -/
theorem rtWorld_ics {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnIcs fi ∗ (fnIcs fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hi
  iintro Hi
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iapply rtWorld_open.2
  iexists os; iframe

/-- The address of the `k`-th inline cache of `fi`. -/
abbrev icAddr (fi : FnInfo) (k : Nat) : Addr := fi.icsP + BitVec.ofNat 64 (24 * k)

/-- Lend the `k`-th inline cache of a live function out of its body. -/
theorem ic_lend {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icLoans ==∗
      rtWorld ∗ icCell (icAddr fi k) fi.ics[k] ∗ icLoan (icAddr fi k) := by
  iintro #Ho HW Ha
  unfold icLoans; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := rtWorld_ics $$ Ho HW
  unfold fnIcs
  ihave ⟨Hs, Hacc⟩ := (BigSepL.bigSepL_lookup_acc (List.getElem?_eq_getElem hk)).1 $$ Hi
  unfold icSlot
  icases Hs with (Hc | Hl)
  · imod ghost_map_insert (icAddr fi k) ([] : List Nat) (hm _) $$ Ha with ⟨Ha, Hf⟩
    ihave Hi := Hacc $$ %fi.ics[k] [Hf]
    · iright; unfold icLent; iexact Hf
    rw [List.set_getElem_self hk]
    ihave HW := Hcl $$ Hi
    imodintro; iframe HW Hc
    unfold icLoan; iexists _; iframe Ha
    ipureintro; intro b hb
    rw [get?_insert_ne (Ne.symm hb)]; exact hm b
  · unfold icLent
    ihave %h := ghost_map_lookup $$ Ha Hl
    rw [hm] at h; cases h

/-- Return the `k`-th inline cache of a live function to its body. -/
theorem ic_return {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icCell (icAddr fi k) fi.ics[k] -∗ icLoan (icAddr fi k) ==∗
      rtWorld ∗ icLoans := by
  iintro #Ho HW Hc Ha
  unfold icLoan; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := rtWorld_ics $$ Ho HW
  unfold fnIcs
  ihave ⟨Hs, Hacc⟩ := (BigSepL.bigSepL_lookup_acc (List.getElem?_eq_getElem hk)).1 $$ Hi
  unfold icSlot
  icases Hs with (Hc' | Hl)
  · unfold icCell
    icases Hc with ⟨%_, %_, %_, H1, -⟩
    icases Hc' with ⟨%_, %_, %_, H2, -⟩
    ihave %h := ptsN8_ne $$ H1 H2
    exact absurd rfl h
  · unfold icLent
    imod ghost_map_delete $$ Ha Hl with Ha
    ihave Hi := Hacc $$ %fi.ics[k] [Hc]
    · ileft; iexact Hc
    rw [List.set_getElem_self hk]
    ihave HW := Hcl $$ Hi
    imodintro; iframe HW
    unfold icLoans; iexists _; iframe Ha
    ipureintro; intro b
    by_cases hb : b = icAddr fi k
    · exact get?_delete_eq hb.symm
    · rw [get?_delete_ne (Ne.symm hb)]; exact hm b hb

end JuicySteak.Sep
