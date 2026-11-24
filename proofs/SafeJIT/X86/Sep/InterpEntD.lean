/-
The interpreter's prologue, part 4: initializing the frame (`0x4054b0`).
-/
import SafeJIT.X86.Sep.InterpEntC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

/-- The frame before its initialization: `vbFrP` with the frame's `fn`/`stack` words
(`S - 0x58`, 2 slots) not yet written and `call_depth` not yet incremented. -/
def vbFrI (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x70) 3 ∗ slots (A.S - 0x58) 2 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗
  globalsInv (HG := HG) ∗ joinSt A.nj ∗ cdIs A.d ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

end

set_option maxHeartbeats 64000000 in
/-- `0x4054b0`: initialize the frame (`fn`, `stack`, `pc = sp = 0`, `ret = undefined`),
increment `call_depth` and the function's call count, and tier up once it is hot. -/
theorem vb_pinit {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {ls : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = BitVec.ofNat 64 A.d)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length) (h15 : (f .GPR)[15]! = p)
    (hrip : f .RIP = 0x4054b0#64) (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ slots (A.S - 0x48) 3 -∗
      vstk (HG := HG1) A.a ls -∗ slots (A.a + BitVec.ofNat 64 (8 * ls.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrI (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hdl := hfx.d
  iintro #HX #IH H48 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨%o4, #O4⟩ := vb_ro_w4 4 (by decide) $$ HRo
  unfold vbFrI
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, H58, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, #Hjo, Hn, #Hcs'⟩
  ihave ⟨⟨%w1, Hp⟩, H50⟩ := slots_succ.1 $$ H58
  ihave ⟨⟨%w2, H50⟩, -⟩ := slots_succ.1 $$ H50
  ihave H50 := ptsN_mv (b := A.S - 0x50) (by bv_omega) $$ H50
  ihave ⟨⟨%w3, Hx⟩, H40⟩ := slots_succ.1 $$ H48
  ihave ⟨⟨%w4, H40⟩, H38⟩ := slots_succ.1 $$ H40
  ihave H40 := ptsN_mv (b := A.S - 0x40) (by bv_omega) $$ H40
  ihave H38 := slots_mv (b := A.S - 0x38) (by bv_omega) $$ H38
  unfold cdIs
  rw [ptsN_eq_bytes 8 (A.S - 0x78), ptsN_eq_bytes 8 (A.S - 0x58), ptsN_eq_bytes 8 (A.S - 0x50),
    ptsN_eq_bytes 8 (A.S - 0x48), ptsN_eq_bytes 8 (A.S - 0x40), ptsN_eq_bytes 4 cdA,
    ptsN_eq_bytes 8 (p + 104#64) j, ptsN_eq_bytes 4 (p + 88#64) calls,
    ptsN_eq_bytes 4 (&opt#64 + BitVec.ofNat 64 4)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try rw [h4, show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  have e7' : gpr32 f 7 = BitVec.ofNat 32 A.d := by
    show (f .GPR)[7]!.setWidth 32 = _
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc with Hp writes (bytesOf 8 p)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4, h15]))
  all_goals vc_side (try rw [show A.S - 120 + 32#64 = A.S - 0x58 by bv_omega])
  all_goals vc_side (try pside)
  have e7 : gpr32 f 7 = BitVec.ofNat 32 (A.d + 1) := by
    show (f .GPR)[7]!.setWidth 32 = _
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e7']
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with HD writes (bytesOf 4 (BitVec.ofNat 32 (A.d + 1)))
  all_goals vc_side (try rw [e7])
  all_goals vc_side (try pside)
  xstep Hc with Hj (v := j)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h15]))
  all_goals vc_side (try pside)
  xstep Hc with H50 writes (bytesOf 8 A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 40#64 = A.S - 0x50 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  obtain ⟨u, hu⟩ : ∃ u : BitVec 64, u = 0xfffa000000000003#64 := ⟨_, rfl⟩
  have r0 : (f .GPR)[0]! = u := by
    rw [hgpr, hu]; simp (disch := decide) only [vector_set!_getElem!_self]
  have r4 : (f .GPR)[4]! = A.S - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  xstep Hc with H40 writes (bytesOf 8 u)
  all_goals vc_side (try rw [h4, show A.S - 120 + 56#64 = A.S - 0x40 by bv_omega])
  all_goals vc_side (try rw [show A.S - 120 + 56#64 = A.S - 0x40 by bv_omega])
  all_goals vc_side (try rw [← hu])
  all_goals vc_side (try pside)
  xstep Hc with Hca (v := calls)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h15]))
  all_goals vc_side (try pside)
  xstep Hc with Hx writes (bytesOf 8 0#64)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 48#64 = A.S - 0x48 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with O4 (v := o4)
  all_goals vc_side (try pside)
  have e2 : gpr32 f 2 = calls + 1 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc with Hca writes (bytesOf 4 (calls + 1))
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h15]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  have q4 : (f .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have q7 : (f .GPR)[7]! = j := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h11]
  have q15 : (f .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 0x78), ← ptsN_eq_bytes 8 (A.S - 0x58), ← ptsN_eq_bytes 8 (A.S - 0x50),
    ← ptsN_eq_bytes 8 (A.S - 0x48), ← ptsN_eq_bytes 8 (A.S - 0x40), ← ptsN_eq_bytes 4 cdA,
    ← ptsN_eq_bytes 8 (p + 104#64) j, ← ptsN_eq_bytes 4 (p + 88#64)]
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hn]
  · iexists fb, calls + 1, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
    isplitl []; · iexact Hjo
    iexact Hcs'
  ihave ⟨Hx, Hy⟩ := (ptsN_8_split 0#64).1 $$ Hx
  ihave Hx := (show ptsN (A.S - 0x48) (.own 1) rwPerm 4 ((0#64).extractLsb' 0 32) ⊢
    ptsN (A.S - 0x48) (.own 1) rwPerm 4 0#32 from .rfl) $$ Hx
  ihave Hy := (show ptsN (A.S - 0x48 + 4) (.own 1) rwPerm 4 ((0#64).extractLsb' 32 32) ⊢
    ptsN (A.S - 0x44) (.own 1) rwPerm 4 0#32 from ptsN_mv (by bv_omega)) $$ Hy
  ihave H40 := slots_of_ptsN $$ H40
  ihave H40 := slots_cat (a := A.S - 0x40) (b := A.S - 0x38) 1 1 (by bv_omega) $$ H40 H38
  ihave Hfr : vbFrP (HG := HG1) HG0 E Φ A p fi $$ [Ht0 Hrs Ha H70 Hp H50 Hsv Hst HGl HJ HD Hra K]
  · unfold vbFrP cdIs
    iframe
    isplitl []; · iexact Ho
    iexact Hcs
  split at hrip <;> rename_i hb
  · iapply vb_ptier hfx hcfg q4 q7 q11 q15 hrip hls hm $$ HX IH Hjo Hx Hy H40 Hv Hsl HW Hfr
  · iapply vb_p4fa hfx hcfg q4 q7 q11 q15 hrip hls hm $$ HX IH Hjo Hx Hy H40 Hv Hsl HW Hfr

end SafeJIT.X86.Sep
