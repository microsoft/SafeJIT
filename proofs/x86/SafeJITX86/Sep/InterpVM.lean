/-
`vm_call_body` (`0x4053c0`) meets `VCB`: the prologue checks that the callee is a function
(else a `TypeError`), tail-calls a native, or sets up the frame of a JS function and runs the
interpreter loop (`SafeJITX86.Sep.InterpEntH`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Sep.InterpEntH
import SafeJITX86.Sep.Intf.InterpVM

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

/-- A live function's constants are valid. -/
theorem vb_rtWorld_consts {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ rtWorld ∗ □ [∗list] v ∈ fi.consts, valOk v := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, #Hjo, Hn, #Hcs⟩
  isplitl [Hcl Hfb Hc Hl Hd Hj Hn]
  · iapply Hcl
    iexists fb, calls, loops, deopts, j, nj
    iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs
  iexact Hcs

/-- A native's function pointer. -/
theorem vb_nat_fp {p : Addr} :
    objAt p .nat ⊢ ∃ fp : Addr, ⌜fp ∈ nativeFns⌝ ∗ ptsN (p + 16#64) .discard rwPerm 8 fp := by
  unfold objAt; simp only [objRo, objRest]; iintro ⟨-, -, -, -, H⟩; iexact H

/-- The native stack after the prologue's pushes: the `args` slot at `S - 0x78`, the frame's
other slots, the saved registers, and the rest. -/
def vbStk (A : VbAct) : IP := iprop(
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x70) 3 ∗ slots (A.S - 0x58) 2 ∗
  slots (A.S - 0x48) 3 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15))

theorem vbStk_close {A : VbAct} (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) :
    vbStk A ⊢ slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d) := by
  have hF : 15 ≤ vcW A.nj A.d := by unfold vcW vcR jcW; omega
  unfold vbStk vbSaved
  iintro ⟨Ha, H70, H58, H48, ⟨S3, S5, S12, S13, S14, S15⟩, Hst⟩
  ihave S3 := slots_of_ptsN $$ S3
  ihave S5 := slots_of_ptsN $$ S5
  ihave S12 := slots_of_ptsN $$ S12
  ihave S13 := slots_of_ptsN $$ S13
  ihave S14 := slots_of_ptsN $$ S14
  ihave S15 := slots_of_ptsN $$ S15
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Fr := slots_cat (vcW A.nj A.d - 15) 1 (by bv_omega) $$ Hst Ha
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1) 3 (by bv_omega) $$ Fr H70
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3) 2 (by bv_omega) $$ Fr H58
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2) 3 (by bv_omega) $$ Fr H48
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3) 1 (by bv_omega) $$ Fr S3
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1) 1 (by bv_omega) $$ Fr S5
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1 + 1) 1 (by bv_omega) $$ Fr S12
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S13
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S14
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S15
  rw [show vcW A.nj A.d - 15 + 1 + 3 + 2 + 3 + 1 + 1 + 1 + 1 + 1 + 1 = vcW A.nj A.d by omega]
  iexact Fr

theorem vb_ofBytes {a : Addr} {w : BitVec 64} :
    bytesAt a rwPerm (bytesOf 8 w) ⊢ ptsN a (.own 1) rwPerm 8 w := by
  rw [ptsN_eq_bytes]

/-- The stack the error paths need. -/
theorem vbStk_err {A : VbAct} (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) :
    vbStk A ⊢ slots (A.S - 0x78 - 1576) 197 := by
  have hw : 15 + 197 ≤ vcW A.nj A.d := by unfold vcW vcR jcW; omega
  unfold vbStk
  iintro ⟨-, -, -, -, -, Hst⟩
  ihave ⟨-, H⟩ := (slots_split_top (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 0x78 - 1576) (k := vcW A.nj A.d - 15) 197 (by omega) (by
      obtain ⟨k, hk⟩ : ∃ k, vcW A.nj A.d = 212 + k := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [hk, show 212 + k - 15 - 197 = k by omega, show 8 * (212 + k) = 1696 + 8 * k by omega,
        BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (8 * k) = y
      bv_omega)).1 $$ Hst
  iexact H

end

variable [SafeJIT.Holds nativeFns_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x405408`: the callee is a native: restore the callee-saved registers and tail-call it
with `args` and `argc`. -/
theorem vb_nat [HG : HeapGS] {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {f : Regs}
    {vs : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405408#64) (h4 : (f .GPR)[4]! = A.S - 0x78)
    (h10 : (f .GPR)[10]! = p) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length)
    (hal : A.S.toNat % 16 = 8) (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) (hnj : A.nj ≤ 1000)
    (hvl : vs.length < 2 ^ 31) (ha8 : A.a.toNat % 8 = 0) (hm : vs.length + n = A.m)
    (hpr' : A.pm'.r = true) :
    ⊢ □ rtCtx A.pm -∗ □ Φ 1 -∗ □ objAt p .nat -∗ vbStk A -∗ vstk A.B A.rs -∗ vstk A.a vs -∗
      slots (A.a + BitVec.ofNat 64 (8 * vs.length)) n -∗ vmWorld A.nj A.d -∗
      bytesQ A.S A.dq A.pm' (qword A.ra) -∗
      retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ A.S A.a A.nj A.d A.m A.B A.rs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Ho Hs Hrs Hv Hsl ⟨HW, HGl, HJ, HD⟩ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨%fp, %hfp, #HF⟩ := vb_nat_fp $$ Ho
  unfold vbStk vbSaved
  icases Hs with ⟨Ha, H70, H58, H48, ⟨S3, S5, S12, S13, S14, S15⟩, Hst⟩
  rw [ptsN_eq_bytes 8 (p + 16#64), ptsN_eq_bytes 8 (A.S - 0x78), ptsN_eq_bytes 8 (A.S - 0x30),
    ptsN_eq_bytes 8 (A.S - 0x28), ptsN_eq_bytes 8 (A.S - 0x20), ptsN_eq_bytes 8 (A.S - 0x18),
    ptsN_eq_bytes 8 (A.S - 0x10), ptsN_eq_bytes 8 (A.S - 8)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with HF (v := fp)
  all_goals vc_side (try rw [h10])
  all_goals vc_side (try pside)
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try mside)
  xstep Hc
  xstep Hc with S3 (v := A.Gr[3]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 : BitVec 64) = A.S - 0x30 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc with S5 (v := A.Gr[5]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 + 8 : BitVec 64) = A.S - 0x28 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc with S12 (v := A.Gr[12]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 + 8 + 8 : BitVec 64) = A.S - 0x20 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc with S13 (v := A.Gr[13]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 + 8 + 8 + 8 : BitVec 64) = A.S - 0x18 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc with S14 (v := A.Gr[14]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 0x10 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc with S15 (v := A.Gr[15]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try (rw [show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 8 by bv_omega]))
  all_goals vc_side (try mside)
  xstep Hc
  have g4 : (f .GPR)[4]! = A.S := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  have g7 : (f .GPR)[7]! = A.a := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h6]
  have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = A.Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  simp only [← ptsN_eq_bytes] at *
  ihave Hs := vbStk_close hsl $$ [Ha H70 H58 H48 S3 S5 S12 S13 S14 S15 Hst]
  · unfold vbStk vbSaved; iframe
  have hw : natWx A.nj ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have e := slots_split_top (natWx A.nj) hw (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - BitVec.ofNat 64 (8 * natWx A.nj)) (by
      generalize vcW A.nj A.d = V at hsl hw; generalize natWx A.nj = W at hw; bv_omega)
  ihave ⟨Hlo, Hn⟩ := e.1 $$ Hs
  ihave ⟨Hv, #Hvs⟩ := vstk_valOk vs _ $$ Hv
  ihave Hb := vstk_bytes vs _ $$ Hv
  have M := nativeFns_spec hfp (E := E) (Φ := Φ) (ra := A.ra) (dq' := A.dq) (pm' := A.pm') (f := f)
    (nj := A.nj) (pm := A.pm) (ps := rwPerm) (dq := .own 1) (vs := vs) hcfg hrip hpr'
    (by rw [g4]; exact hal) (by rw [g4]; unfold vcW vcR at hsl; omega) hnj hvl g6
    (by rw [g7]; exact ha8) rfl
  rw [g4, g7] at M
  iapply M $$ HC HΦ Hvs Hb Hn HW HJ Hra
  iintro %f' %hx ⟨#Hr, Hb, Hl, HW, HJ⟩ Hra
  ihave Hb := bytes_slots vs.length _ _ (wordsBytes_length vs) $$ Hb
  ihave Hm := (slots_split (a := A.a) (b := A.a + BitVec.ofNat 64 (8 * vs.length)) vs.length n rfl).2
    $$ [Hb Hsl]
  · iframe
  ihave Hs := e.2 $$ [Hlo Hl]
  · iframe
  ihave Hm := slots_mvk rfl hm $$ Hm
  iapply K $$ %f' %(hx.mono (fun i hi => by rw [gk i hi])) [Hr Hrs Hm Hs HW HGl HJ HD] Hra
  unfold vcQ vmWorld
  iexists HG
  isplitr
  · iapply epT_refl
  iframe
  iexact Hr

variable [SafeJIT.Holds jit_has_entry_spec.Stmt] [SafeJIT.Holds jit_enter_spec.Stmt]
  [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
  [SafeJIT.Holds rt_unop_spec.Stmt] [SafeJIT.Holds rt_truthy_spec.Stmt]
  [SafeJIT.Holds rt_get_length_spec.Stmt] [SafeJIT.Holds rt_get_prop_spec.Stmt]
  [SafeJIT.Holds rt_set_prop_spec.Stmt] [SafeJIT.Holds rt_new_array_spec.Stmt]
  [SafeJIT.Holds rt_new_object_spec.Stmt] [SafeJIT.Holds rt_get_elem_spec.Stmt]
  [SafeJIT.Holds rt_set_elem_spec.Stmt] [SafeJIT.Holds gc_spec.Stmt]
  [SafeJIT.Holds type_name_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x4053e5`: dispatch on the callee's kind: a JS function, a native, or a `TypeError`. -/
theorem vb_kdisp [HG : HeapGS] {E : CoPset} {Φ : Byte → IP} {A : VbAct} {f : Regs} {v : BitVec 64}
    {vs : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4053e5#64) (h4 : (f .GPR)[4]! = A.S - 0x78)
    (h7 : (f .GPR)[7]! = v) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 vs.length)
    (hv : v >>> 48 = 0xFFFC#64)
    (hal : A.S.toNat % 16 = 8) (hsl : 8 * vcW A.nj A.d ≤ A.S.toNat) (hnj : A.nj ≤ 1000)
    (hd : A.d ≤ 20000) (hvl : vs.length < 2 ^ 31) (ha8 : A.a.toNat % 8 = 0)
    (htop : A.a.toNat + 8 * A.m = A.Ee.toNat) (hbal : A.B.toNat % 8 = 0)
    (hblo : A.B.toNat + 8 * A.rs.length = A.a.toNat) (hbsz : A.rs.length + A.m = 0x100000)
    (hm : vs.length + n = A.m) (hpr' : A.pm'.r = true) :
    ⊢ vbCx Φ A -∗ □ valOk v -∗ vbStk A -∗ vstk A.B A.rs -∗ vstk A.a vs -∗
      slots (A.a + BitVec.ofNat 64 (8 * vs.length)) n -∗ vmWorld A.nj A.d -∗
      bytesQ A.S A.dq A.pm' (qword A.ra) -∗
      retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ A.S A.a A.nj A.d A.m A.B A.rs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #Hva Hs Hrs Hv Hsl HWd Hra K
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  ihave Hv' := valOk_open v $$ Hva
  icases Hv' with (%hn | %hs' | ⟨%k, %-, #Hob⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs'; bv_decide
  icases HWd with ⟨HW, HGl, HJ, HD⟩
  ihave ⟨%dqT, Hty, HretT⟩ := rtWorld_ty $$ HW Hob
  rw [ptsN_eq_bytes 4 (v &&& ptrMask)]
  generalize hG : f .GPR = Gr at *
  have eq : 281474976710655#64 &&& Gr[7]! = v &&& ptrMask := by
    rw [h7]; unfold ptrMask; bv_decide
  xstep Hc
  have e2 : gpr32 f 2 = (BitVec.ofNat 64 vs.length).setWidth 32 := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h2]
  xstep Hc
  xstep Hc
  xstep Hc with Hty (v := k.code)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, eq]))
  all_goals vc_side (try pside)
  rw [← ptsN_eq_bytes 4 (v &&& ptrMask)]
  ihave HW := HretT $$ Hty
  xstep Hc
  have e0 : gpr32 f 0 = k.code := by
    unfold gpr32
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g4 : (f .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have g7 : (f .GPR)[7]! = v := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7]
  have g10 : (f .GPR)[10]! = v &&& ptrMask := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, eq]
  have g15 : (f .GPR)[15]! = v &&& ptrMask := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, eq]
  have g6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2, vb_zx32 hvl]
  clear hgpr
  have e0F : (f .GPR)[0]!.setWidth 32 = k.code := e0
  generalize hF : f .GPR = F at *
  have hw : 300 ≤ vcW A.nj A.d := by unfold vcW vcR jcW; omega
  have s0 : (A.S - 0x78).toNat % 16 = 0 := by bv_omega
  have s1 : 1576 + 8 ≤ (A.S - 0x78).toNat := by bv_omega
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hk
    rw [e0] at hk
    have q4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr, g4]
    have q10 : (f .GPR)[10]! = v &&& ptrMask := by rw [hgpr, g10]
    have q15 : (f .GPR)[15]! = v &&& ptrMask := by rw [hgpr, g15]
    have q6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length := by rw [hgpr, g6]
    rcases k with cs | - | fi | - | -
    all_goals try (exfalso; revert hk; simp [Kind.code]; done)
    ihave %hfn := objAt_fn $$ Hob
    ihave %hpa := objAt_al $$ Hob
    ihave ⟨HW, #Hcs⟩ := vb_rtWorld_consts $$ Hob HW
    ihave %hpm := (show rtCtx A.pm ⊢ ⌜A.pm.r = true⌝ by
      iintro H; ihave ⟨%h, -⟩ := (show rtCtx A.pm ⊢ iprop(⌜A.pm.r = true⌝ ∗ textCode ∗ roImg A.pm) from .rfl) $$ H
      ipureintro; exact h) $$ HC
    ihave %hro := (show vmRo A.Ee A.ob ⊢ ⌜A.ob.length = 16 ∧ A.ob.getD 12 0 = 0 ∧ A.Ee.toNat % 8 = 0 ∧
        A.Ee.toNat ≤ 2 ^ 47 ∧ A.ob.getD 13 0 = 0⌝ by
      unfold vmRo; iintro ⟨%h, -⟩; ipureintro; exact h) $$ HRo
    have hx : fi.fc.nlocals + fi.fc.maxStack ≤ A.m → A.d < 20000 → VbFx A (v &&& ptrMask) fi :=
      fun hfit hd' => ⟨⟨hfn.1, hfn.2.2.1, ha8, htop, hro.2.2.2.1, hfit, hfn.2.2.2.2.2.2.2⟩,
        hal, hsl, hnj, hd', hbal, hblo, hbsz, hpr', hpm, hpa.1, hpa.2, ⟨hro.1, hro.2.1, hro.2.2.2.2⟩⟩
    unfold vbStk
    icases Hs with ⟨Ha, H70, H58, H48, Hsv, Hst⟩
    iapply vb_pfn (HG0 := HG) (HG1 := HG) (E := E) hx hsl hal hd ha8 htop hcfg q4 q15 q10 q6 hrip hvl hm
      $$ HX H48 Hv Hsl HW [Ha H70 H58 Hsv Hst HGl HJ HD Hra K Hrs]
    unfold vbFrI
    isplitl []
    · iapply epT_refl
    iframe
    isplitr
    · imodintro; iexact Hob
    imodintro; iexact Hcs
  rename_i hk2
  have e0' : gpr32 f 0 = k.code := by unfold gpr32; rw [hgpr]; exact e0F
  xstep Hc
  xstep Hc
  split at hrip
  · have T := vb_tyerr (pm := A.pm) (E := E) (Φ := Φ) hcfg hrip ?_ s0 s1
    · iapply T $$ HC [] [Hs] HW HΦ
      · rw [hgpr, g7]; iexact Hva
      · iapply vbStk_err hsl $$ Hs
    rw [hgpr, g4]
  rename_i hk
  rw [e0'] at hk
  rw [e0] at hk2
  have q4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr, g4]
  have q10 : (f .GPR)[10]! = v &&& ptrMask := by rw [hgpr, g10]
  have q6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length := by rw [hgpr, g6]
  rcases k with cs | - | fi | - | -
  all_goals try (exfalso; revert hk hk2; simp [Kind.code]; done)
  iapply vb_nat hcfg hrip q4 q10 q6 hal hsl hnj hvl ha8 hm hpr'
    $$ HC HΦ Hob Hs Hrs Hv Hsl [HW HGl HJ HD] Hra K
  simp only [vmWorld]; iframe

set_option maxHeartbeats 32000000 in
spec_holds vm_call_body_spec := by
  iintro #IH
  unfold VCB VCAt
  imodintro
  iintro %HG %E %Φ %ra %dq' %pm' %f %nj %d %n %pm %Ee %ob %vs %rs %B %⟨hpre, hrip, hpr'⟩
    #HC #HΦ #HRo #Hv Hrs Hvs Hn Hst HWd Hra K
  obtain ⟨hcfg, hal, hsl, hnj, hd, hargc, hvl, haal, htop, hbal, hblo, hbsz⟩ := hpre
  replace hrip : f .RIP = 0x4053c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  have hW : 15 + 197 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  ihave ⟨Hlo, Htop⟩ := (slots_split_top (a := Gr[4]! - BitVec.ofNat 64 (8 * vcW nj d))
    (b := Gr[4]! - 0x78) 15 (by omega) (by
      obtain ⟨k, hk⟩ : ∃ k, vcW nj d = 212 + k := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
      rw [hk, show 212 + k - 15 = 197 + k by omega, show 8 * (212 + k) = 1696 + 8 * k by omega,
        show 8 * (197 + k) = 1576 + 8 * k by omega, BitVec.ofNat_add, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (8 * k) = y
      bv_omega)).1 $$ Hst
  ihave ⟨Ha, Htop⟩ := (slots_split (b := Gr[4]! - 0x70) 1 14 (by bv_omega)).1 $$ Htop
  ihave ⟨H70, Htop⟩ := (slots_split (b := Gr[4]! - 0x58) 3 11 (by bv_omega)).1 $$ Htop
  ihave ⟨H58, Htop⟩ := (slots_split (b := Gr[4]! - 0x48) 2 9 (by bv_omega)).1 $$ Htop
  ihave ⟨H48, Htop⟩ := (slots_split (b := Gr[4]! - 0x30) 3 6 (by bv_omega)).1 $$ Htop
  ihave ⟨⟨%w3, S3⟩, Htop⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%w5, S5⟩, Htop⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%w12, S12⟩, Htop⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%w13, S13⟩, Htop⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%w14, S14⟩, Htop⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%w15, S15⟩, -⟩ := slots_succ.1 $$ Htop
  ihave ⟨⟨%wa, Ha⟩, -⟩ := slots_succ.1 $$ Ha
  ihave S5 := ptsN_mv (b := Gr[4]! - 0x28) (by bv_omega) $$ S5
  ihave S12 := ptsN_mv (b := Gr[4]! - 0x20) (by bv_omega) $$ S12
  ihave S13 := ptsN_mv (b := Gr[4]! - 0x18) (by bv_omega) $$ S13
  ihave S14 := ptsN_mv (b := Gr[4]! - 0x10) (by bv_omega) $$ S14
  ihave S15 := ptsN_mv (b := Gr[4]! - 8) (by bv_omega) $$ S15
  rw [ptsN_eq_bytes 8 (Gr[4]! - 0x30), ptsN_eq_bytes 8 (Gr[4]! - 0x28), ptsN_eq_bytes 8 (Gr[4]! - 0x20),
    ptsN_eq_bytes 8 (Gr[4]! - 0x18), ptsN_eq_bytes 8 (Gr[4]! - 0x10), ptsN_eq_bytes 8 (Gr[4]! - 8),
    ptsN_eq_bytes 8 (Gr[4]! - 0x78)]
  xstep Hc with S15 writes (bytesOf 8 Gr[15]!)
  all_goals vc_side (try mside)
  xstep Hc
  have e14 : (f .GPR)[14]! = Gr[14]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with S14 writes (bytesOf 8 Gr[14]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 : BitVec 64) = Gr[4]! - 16 by bv_omega])
  all_goals vc_side (try mside)
  xstep Hc
  have e13 : (f .GPR)[13]! = Gr[13]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with S13 writes (bytesOf 8 Gr[13]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 - 8 : BitVec 64) = Gr[4]! - 24 by bv_omega])
  all_goals vc_side (try mside)
  have e12 : (f .GPR)[12]! = Gr[12]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 - 8 - 8 : BitVec 64) = Gr[4]! - 32 by bv_omega])
  all_goals vc_side (try mside)
  have e5 : (f .GPR)[5]! = Gr[5]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 - 8 - 8 - 8 : BitVec 64) = Gr[4]! - 40 by bv_omega])
  all_goals vc_side (try mside)
  have e3 : (f .GPR)[3]! = Gr[3]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 : BitVec 64) = Gr[4]! - 48 by bv_omega])
  all_goals vc_side (try mside)
  xstep Hc
  have e6 : (f .GPR)[6]! = Gr[6]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  xstep Hc with Ha writes (bytesOf 8 Gr[6]!)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega))
  all_goals vc_side (try rw [show (Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 - 72#64 : BitVec 64) = Gr[4]! - 120 by bv_omega])
  all_goals vc_side (try mside)
  have q4 : (f .GPR)[4]! = Gr[4]! - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have q7 : (f .GPR)[7]! = Gr[7]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 vs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact hargc
  have q0 : (f .GPR)[0]! = Gr[7]! >>> 48 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    generalize Gr[7]! = x; bv_decide
  ihave Ha := vb_ofBytes $$ Ha
  ihave S15 := vb_ofBytes $$ S15
  ihave S14 := vb_ofBytes $$ S14
  ihave S13 := vb_ofBytes $$ S13
  ihave S12 := vb_ofBytes $$ S12
  ihave S5 := vb_ofBytes $$ S5
  ihave S3 := vb_ofBytes $$ S3
  have h300 : 300 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  let A : VbAct := ⟨Gr, ra, dq', pm', pm, Ee, ob, nj, d, vs.length + n, B, rs⟩
  ihave Hs : vbStk A $$ [Ha H70 H58 H48 S3 S5 S12 S13 S14 S15 Hlo]
  · unfold vbStk vbSaved; iframe
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = Gr[4]! - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have r7 : (f .GPR)[7]! = Gr[7]! := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have r2 : (f .GPR)[2]! = BitVec.ofNat 64 vs.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact hargc
  split at hrip
  · icases HWd with ⟨HW, -, -, -⟩
    iapply vb_tyerr (pm := pm) hcfg hrip r4 (by bv_omega) (by bv_omega) $$ HC [] [Hs] HW HΦ
    · rw [r7]; iexact Hv
    · iapply vbStk_err (A := A) hsl $$ Hs
  rename_i hk
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hk
  have hv : Gr[7]! >>> 48 = 0xFFFC#64 := by revert hk; generalize Gr[7]! = x; bv_decide
  iapply vb_kdisp (A := A) (vs := vs) (n := n) hcfg hrip r4 r7 r2 hv hal hsl hnj hd hvl haal htop
    hbal hblo (show rs.length + (vs.length + n) = 0x100000 by omega) rfl hpr'
    $$ [] Hv Hs Hrs Hvs Hn HWd Hra K
  unfold vbCx
  isplitr; · imodintro; iexact HC
  isplitr; · imodintro; iexact HΦ
  isplitr; · imodintro; iexact HRo
  first | (imodintro; iexact IH) | (imodintro; inext; iexact IH)

end SafeJIT.X86.Sep
