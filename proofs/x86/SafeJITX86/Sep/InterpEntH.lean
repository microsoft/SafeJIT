/-
The interpreter's prologue, part 8: a JS function's frame must fit on the VM stack and the call
depth must stay below 20000 (`0x405420`), else a `RangeError`.
-/
import SafeJITX86.Sep.InterpEntG
import SafeJITX86.Sep.InterpErr
import SafeJITX86.Sep.InterpAll

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

/-- A live function's `maxStack` field. -/
theorem vb_fn_ms {p : Addr} {fi : FnInfo} :
    objAt (HG := HG) p (.fn fi) ⊢ ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, Hn, -⟩, -⟩
  iexact Hn

/-- The frame's `args` slot and `call_depth`, out of `vbFrI`. -/
theorem vbFrI_open {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFrI (HG := HG) HG0 E Φ A p fi ⊢ ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ cdIs A.d ∗
      (ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a -∗ cdIs A.d -∗ vbFrI (HG := HG) HG0 E Φ A p fi) := by
  unfold vbFrI
  iintro ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, H58, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  iframe Ha HD
  iintro Ha HD
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

/-- The native stack `js_error` needs below the frame. -/
theorem vbFrI_err {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) :
    vbFrI (HG := HG) HG0 E Φ A p fi ⊢ slots (A.S - 0x78 - 1576) 197 := by
  have hw : 15 + 197 ≤ vcW A.nj A.d := by unfold vcW vcR jcW; omega
  unfold vbFrI
  iintro ⟨-, -, -, -, -, -, -, -, Hst, -⟩
  ihave ⟨-, H⟩ := (slots_split_top (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 0x78 - 1576) (k := vcW A.nj A.d - 15) 197 (by omega) (by
      obtain ⟨k, hk⟩ : ∃ k, vcW A.nj A.d = 212 + k := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [hk, show 212 + k - 15 - 197 = k by omega, show 8 * (212 + k) = 1696 + 8 * k by omega,
        BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (8 * k) = y
      bv_omega)).1 $$ Hst
  iexact H

end

omit G J in
theorem vb_usub (x y : BitVec 64) : BitVec.ofBool (x.usubOverflow y) = 0#1 ↔ y.toNat ≤ x.toNat := by
  simp only [BitVec.usubOverflow]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

omit G J in
theorem vb_jg20000 {d : Nat} (hd : d ≤ 20000) :
    (BitVec.ofBool (BitVec.ofNat 32 d - 0x4e1f#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 d - 0x4e1f#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 d).ssubOverflow 0x4e1f#32)) ↔ 20000 ≤ d := by
  have e : 20000 ≤ d ↔ 0x4e20#32 ≤ BitVec.ofNat 32 d := by rw [BitVec.le_def]; simp; omega
  have h : BitVec.ofNat 32 d ≤ 0x4e20#32 := by rw [BitVec.le_def]; simp; omega
  rw [e]
  generalize BitVec.ofNat 32 d = x at *
  bv_decide

variable [SafeJIT.Holds jit_has_entry_spec.Stmt] [SafeJIT.Holds jit_enter_spec.Stmt]
  [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
  [SafeJIT.Holds rt_unop_spec.Stmt] [SafeJIT.Holds rt_truthy_spec.Stmt]
  [SafeJIT.Holds rt_get_length_spec.Stmt] [SafeJIT.Holds rt_get_prop_spec.Stmt]
  [SafeJIT.Holds rt_set_prop_spec.Stmt] [SafeJIT.Holds rt_new_array_spec.Stmt]
  [SafeJIT.Holds rt_new_object_spec.Stmt] [SafeJIT.Holds rt_get_elem_spec.Stmt]
  [SafeJIT.Holds rt_set_elem_spec.Stmt] [SafeJIT.Holds gc_spec.Stmt]
  [SafeJIT.Holds type_name_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 64000000 in
/-- `0x405420`: the callee is a JS function: check the VM stack and the call depth, then run it. -/
theorem vb_pfn {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hx : fi.fc.nlocals + fi.fc.maxStack ≤ A.m → A.d < 20000 → VbFx A p fi)
    (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) (hal : A.S.toNat % 16 = 8) (hd : A.d ≤ 20000)
    (ha8 : A.a.toNat % 8 = 0) (htop : A.a.toNat + 8 * A.m = A.Ee.toNat)
    {f : Regs} {vs : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h15 : (f .GPR)[15]! = p)
    (h10 : (f .GPR)[10]! = p) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length)
    (hrip : f .RIP = 0x405420#64) (hv : vs.length < 2 ^ 31) (hm : vs.length + n = A.m) :
    ⊢ vbCx Φ A -∗ slots (A.S - 0x48) 3 -∗
      vstk (HG := HG1) A.a vs -∗ slots (A.a + BitVec.ofNat 64 (8 * vs.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrI (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX H48 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFrI_fn (HG := HG1) $$ Hfr
  ihave %hw := objAt_fn (HG := HG1) $$ Ho
  ihave #Hnl := vb_fn_nl (HG := HG1) $$ Ho
  ihave #Hms := vb_fn_ms (HG := HG1) $$ Ho
  have hnl := hw.1.2.2.1
  have hms := hw.1.2.2.2.1
  ihave ⟨Ha, HD, Hfc⟩ := vbFrI_open (HG := HG1) $$ Hfr
  ihave ⟨%hro, #HEe, -⟩ := (show vmRo A.Ee A.ob ⊢ iprop(⌜A.ob.length = 16 ∧ A.ob.getD 12 0 = 0 ∧
      A.Ee.toNat % 8 = 0 ∧ A.Ee.toNat ≤ 2 ^ 47 ∧ A.ob.getD 13 0 = 0⌝ ∗
      ptsN &vm_stack_end#64 .discard rwPerm 8 A.Ee ∗ True) by
    unfold vmRo; iintro ⟨%h, H, -⟩; iframe H; ipureintro; exact h) $$ HRo
  unfold cdIs
  rw [ptsN_eq_bytes 4 (p + 20#64), ptsN_eq_bytes 4 (p + 24#64), ptsN_eq_bytes 8 (A.S - 0x78),
    ptsN_eq_bytes 8 &vm_stack_end#64, ptsN_eq_bytes 4 cdA]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals vc_side (try rw [h10])
  all_goals vc_side (try pside)
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h10]))
  all_goals vc_side (try pside)
  simp only [vb_sx32_ofNat (show fi.fc.nlocals < 2 ^ 31 by omega),
    vb_sx32_ofNat (show fi.fc.maxStack < 2 ^ 31 by omega)] at hgpr
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have eA : A.a + (BitVec.ofNat 64 fi.fc.maxStack + BitVec.ofNat 64 fi.fc.nlocals) <<< 3#2 =
      A.a + BitVec.ofNat 64 (8 * (fi.fc.nlocals + fi.fc.maxStack)) := by
    rw [← BitVec.ofNat_add, vb_shl3, ← vb_ofNat_mul8, Nat.add_comm fi.fc.maxStack]
  xstep Hc with HEe (v := A.Ee)
  all_goals vc_side (try pside)
  rw [eA] at hcf hgpr
  clear hzf hsf hpf hof
  xstep Hc
  have hW : 4096 ≤ vcW A.nj A.d := by unfold vcW vcR jcW; omega
  have hxn : (A.a + BitVec.ofNat 64 (8 * (fi.fc.nlocals + fi.fc.maxStack))).toNat =
      A.a.toNat + 8 * (fi.fc.nlocals + fi.fc.maxStack) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (a := 8 * _) (by omega)]
    omega
  have r4 : (f .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  split at hrip
  · rename_i hge
    rw [vb_usub, hxn] at hge
    ihave Hfr := Hfc $$ Ha HD
    ihave Hs := vbFrI_err (HG := HG1) hsl $$ Hfr
    iapply vb_ovf hcfg hrip r4 (by bv_omega) (by bv_omega) $$ HC Hs HW HΦ
  · rename_i hlt
    rw [vb_usub, hxn] at hlt
    clear hcf
    xstep Hc with HD (v := BitVec.ofNat 32 A.d)
    all_goals vc_side (try pside)
    have e7 : gpr32 f 7 = BitVec.ofNat 32 A.d := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    simp only [e7] at hzf hsf hof
    clear hcf hpf
    xstep Hc
    have r4' : (f .GPR)[4]! = A.S - 0x78 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    split at hrip
    · ihave Hfr := Hfc $$ Ha HD
      ihave Hs := vbFrI_err (HG := HG1) hsl $$ Hfr
      iapply vb_ovf hcfg hrip r4' (by bv_omega) (by bv_omega) $$ HC Hs HW HΦ
    · rename_i hgt
      rw [vb_jg20000 hd] at hgt
      have hfx := hx (by omega) (by omega)
      ihave #IH := vb_loop (HG0 := HG0) (E := E) hfx $$ HX
      ihave Hfr := Hfc $$ Ha HD
      have r7 : (f .GPR)[7]! = BitVec.ofNat 64 A.d := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      have r11 : (f .GPR)[11]! = BitVec.ofNat 64 fi.fc.nlocals := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have r2 : (f .GPR)[2]! = BitVec.ofNat 64 fi.fc.nlocals := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have r6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h6]
      have r10 : (f .GPR)[10]! = p := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h10]
      have r15 : (f .GPR)[15]! = p := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]
      iapply vb_pargs hfx hcfg r4' r7 r11 r15 r10 r2 r6 hrip hv hm $$ HX IH H48 Hv Hsl HW Hfr

end SafeJIT.X86.Sep
