/-
The interpreter's property operations (`vm_call_body.cold`, `0x40100d`, calling `run_prop_op`,
`0x405200`): the loans of inline caches out of their functions' bodies, and the frame's
resources around the calls of `run_prop_op`.
-/
import SafeJIT.X86.Sep.InterpOps
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.PropGet
import SafeJIT.X86.Sep.Intf.PropSet
import SafeJIT.X86.Sep.Intf.NewObject
import SafeJIT.Sep.Model.InterpProp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-- The address of the `k`-th inline cache of `fi`. -/
abbrev vbIcAddr (fi : FnInfo) (k : Nat) : Addr := fi.icsP + BitVec.ofNat 64 (24 * k)

section
variable [HG : HeapGS]

/-- The code pointer of a live function. -/
theorem vb_objAt_code {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, -⟩, -⟩
  iexact H32

/-- The shapes and the inline-cache loans out of the globals. -/
theorem vb_globalsInv_ic :
    globalsInv ⊢ shapesInv ∗ icLoans ∗ (shapesInv -∗ icLoans -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  iframe H7 H8
  iintro H7 H8
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption

/-- The inline caches of a live function. -/
theorem vb_rtWorld_ics {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnIcs fi ∗ (fnIcs fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hi
  iintro Hi
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iexists os; iframe

/-- Lend the `k`-th inline cache of a live function out of its body. -/
theorem vb_ic_lend {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icLoans ==∗
      rtWorld ∗ icCell (vbIcAddr fi k) fi.ics[k] ∗ icLoan (vbIcAddr fi k) := by
  iintro #Ho HW Ha
  unfold icLoans; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := vb_rtWorld_ics $$ Ho HW
  unfold fnIcs
  ihave ⟨Hs, Hacc⟩ := (BigSepL.bigSepL_lookup_acc (List.getElem?_eq_getElem hk)).1 $$ Hi
  unfold icSlot
  icases Hs with (Hc | Hl)
  · imod ghost_map_insert (vbIcAddr fi k) ([] : List Nat) (hm _) $$ Ha with ⟨Ha, Hf⟩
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
theorem vb_ic_return {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icCell (vbIcAddr fi k) fi.ics[k] -∗ icLoan (vbIcAddr fi k) ==∗
      rtWorld ∗ icLoans := by
  iintro #Ho HW Hc Ha
  unfold icLoan; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := vb_rtWorld_ics $$ Ho HW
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
    by_cases hb : b = vbIcAddr fi k
    · exact get?_delete_eq hb.symm
    · rw [get?_delete_ne (Ne.symm hb)]; exact hm b hb

theorem vb_ic_mul {k : Nat} (h : k < 2 ^ 16) (b : Addr) :
    BitVec.setWidth 64 (BitVec.ofNat 16 k) * 24#64 + b = b + BitVec.ofNat 64 (24 * k) := by
  have e : BitVec.setWidth 64 (BitVec.ofNat 16 k) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]; bv_omega

theorem vb_off0 (X : Addr) : X - 160 + 8#64 = X - 152 := by bv_omega
theorem vb_off1 (X : Addr) : X - 152 + 8#64 = X - 144 := by bv_omega
theorem vb_off2 (X : Addr) : X - 152 + 8#64 + 8#64 = X - 136 := by bv_omega
theorem vb_off3 (X : Addr) : X - 152 + 8#64 + 8#64 + 8#64 = X - 128 := by bv_omega
theorem vb_off4 (X : Addr) : X - 152 + 8#64 + 8#64 + 8#64 + 8#64 = X - 120 := by bv_omega

/-- A written slot. -/
theorem vb_slot_of_bytes {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ slots a 1 := by
  iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H

/-- A slot holding a return address. -/
theorem vb_slot_of_qword {a : Addr} {w : BitVec 64} : bytesQ a (.own 1) rwPerm (qword w) ⊢ slots a 1 := by
  rw [← bytesOf_qword]; exact vb_slot_of_bytes

/-- The frame's resources around a call of `run_prop_op` whose callee uses `k` words of stack:
the callee's stack, its return slot `S-160`, `run_prop_op`'s three pushes and return slot
`S-128`, the world and the globals. -/
theorem vbFr_rpo {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {k : Nat} (hk : k + 20 ≤ vcW A.nj A.d) :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢
      slots (A.S - 160 - BitVec.ofNat 64 (8 * k)) k ∗ slots (A.S - 160) 1 ∗ slots (A.S - 152) 1 ∗
      slots (A.S - 144) 1 ∗ slots (A.S - 136) 1 ∗ slots (A.S - 128) 1 ∗ rtWorld (HG := HG) ∗
      globalsInv (HG := HG) ∗
      (slots (A.S - 160 - BitVec.ofNat 64 (8 * k)) k -∗ slots (A.S - 160) 1 -∗ slots (A.S - 152) 1 -∗
        slots (A.S - 144) 1 -∗ slots (A.S - 136) 1 -∗ slots (A.S - 128) 1 -∗ rtWorld (HG := HG) -∗
        globalsInv (HG := HG) -∗ vbFr (HG := HG) HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  iintro Hfr
  unfold vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 20 - k) + (k + (1 + (1 + (1 + (1 + 1))))))
    rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 160 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 20 - k) _ (by bv_omega)).1 $$ Hst
  ihave ⟨Hk, Hst⟩ := (slots_split (a := A.S - 160 - BitVec.ofNat 64 (8 * k)) (b := A.S - 160) k _
    (by bv_omega)).1 $$ Hst
  ihave ⟨H1, Hst⟩ := (slots_split (a := A.S - 160) (b := A.S - 152) 1 _ (by bv_omega)).1 $$ Hst
  ihave ⟨H2, Hst⟩ := (slots_split (a := A.S - 152) (b := A.S - 144) 1 _ (by bv_omega)).1 $$ Hst
  ihave ⟨H3, Hst⟩ := (slots_split (a := A.S - 144) (b := A.S - 136) 1 _ (by bv_omega)).1 $$ Hst
  ihave ⟨H4, H5⟩ := (slots_split (a := A.S - 136) (b := A.S - 128) 1 _ (by bv_omega)).1 $$ Hst
  iframe Hk H1 H2 H3 H4 H5 HW HGl
  iintro Hk H1 H2 H3 H4 H5 HW HGl
  ihave Hst := slots_cat (a := A.S - 136) (b := A.S - 128) 1 1 (by bv_omega) $$ H4 H5
  ihave Hst := slots_cat (a := A.S - 144) (b := A.S - 136) 1 _ (by bv_omega) $$ H3 Hst
  ihave Hst := slots_cat (a := A.S - 152) (b := A.S - 144) 1 _ (by bv_omega) $$ H2 Hst
  ihave Hst := slots_cat (a := A.S - 160) (b := A.S - 152) 1 _ (by bv_omega) $$ H1 Hst
  ihave Hst := slots_cat (a := A.S - 160 - BitVec.ofNat 64 (8 * k)) (b := A.S - 160) k _
    (by bv_omega) $$ Hk Hst
  ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 160 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 20 - k) _ (by bv_omega) $$ Hlo Hst
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  try unfold vmWorld
  iframe
  isplitl []; · iexact Ho
  iexact Hcs

end

end SafeJIT.X86.Sep
