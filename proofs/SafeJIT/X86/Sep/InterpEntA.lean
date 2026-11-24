/-
The interpreter's prologue, part 1: the frame before the loop starts (`vbFrP`), the return of
JIT code entered at `pc = 0` (`0x405518`), the start of the loop (`0x405559`) and the resumption
after a deoptimization (`0x405530`, `0x40553a`).
-/
import SafeJIT.X86.Sep.InterpJmpB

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

/-- The frame in the prologue: `vbFr` without the world, the frame's `pc`/`sp`/`ret` words
(`S - 0x48`, 3 slots), and with the feedback pointer's slot (`S - 0x70`) not yet written. -/
def vbFrP (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x70) 3 ∗ ptsN (A.S - 0x58) (.own 1) rwPerm 8 p ∗
  ptsN (A.S - 0x50) (.own 1) rwPerm 8 A.a ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗
  globalsInv (HG := HG) ∗ joinSt A.nj ∗ cdIs (A.d + 1) ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

/-- The feedback pointer of a live function. -/
theorem vb_objAt_fb {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, H80, -⟩, -⟩
  iexact H80

/-- The code pointer of a live function. -/
theorem vb_objAt_cp {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, -⟩, -⟩
  iexact H32

end

set_option maxHeartbeats 8000000 in
/-- `0x405518`: return RAX from `vm_call_body` (JIT code entered at `pc = 0` returned). -/
theorem vb_ret0 {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x405518#64)
    (h4 : (f .GPR)[4]! = A.S - 120) :
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ valOk (HG := HG1) (f .GPR)[0]! -∗ slots A.a A.m -∗
      slots (A.S - 0x48) 3 -∗ rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hR : (f .GPR)[0]! = r
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Hv Hm H48 HW Hfr
  unfold vbFrP vbSaved
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, Hp, H50, ⟨S3, S5, S12, S13, S14, S15⟩, Hst,
    HGl, HJ, HD, Hra, K⟩
  unfold cdIs
  rw [ptsN_eq_bytes 4 cdA, ptsN_eq_bytes 8 (A.S - 0x30), ptsN_eq_bytes 8 (A.S - 0x28),
    ptsN_eq_bytes 8 (A.S - 0x20), ptsN_eq_bytes 8 (A.S - 0x18), ptsN_eq_bytes 8 (A.S - 0x10),
    ptsN_eq_bytes 8 (A.S - 8)]
  have hsub : BitVec.ofNat 32 (A.d + 1) - 1#32 = BitVec.ofNat 32 A.d := by
    have := hfx.d; bv_omega
  xstep Hc with HD writes (bytesOf 4 (BitVec.ofNat 32 A.d)) (v := BitVec.ofNat 32 (A.d + 1))
  all_goals vc_side (try rw [show (4444960#64 : Addr) = cdA from rfl])
  all_goals vc_side (try rw [hsub])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with S3 (v := A.Gr[3]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 : BitVec 64) = A.S - 0x30 by bv_omega])
  all_goals try mside
  xstep Hc with S5 (v := A.Gr[5]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 : BitVec 64) = A.S - 0x28 by bv_omega])
  all_goals try mside
  xstep Hc with S12 (v := A.Gr[12]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 : BitVec 64) = A.S - 0x20 by bv_omega])
  all_goals try mside
  xstep Hc with S13 (v := A.Gr[13]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 : BitVec 64) = A.S - 0x18 by bv_omega])
  all_goals try mside
  xstep Hc with S14 (v := A.Gr[14]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 0x10 by bv_omega])
  all_goals try mside
  xstep Hc with S15 (v := A.Gr[15]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := A.ra)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = A.S by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hfx.pr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet A.Gr A.S A.ra f := by
    refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    · rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h0 : (f .GPR)[0]! = r := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hR]
  simp only [← ptsN_eq_bytes] at *
  ihave S3 := slots_of_ptsN $$ S3
  ihave S5 := slots_of_ptsN $$ S5
  ihave S12 := slots_of_ptsN $$ S12
  ihave S13 := slots_of_ptsN $$ S13
  ihave S14 := slots_of_ptsN $$ S14
  ihave S15 := slots_of_ptsN $$ S15
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hp := slots_of_ptsN $$ Hp
  ihave H50 := slots_of_ptsN $$ H50
  have hW := hfx.sl
  have hF : 15 ≤ vcW A.nj A.d := by unfold vcW vcF; omega
  have hal := hfx.al
  ihave Fr := slots_cat (vcW A.nj A.d - 15) 1 (by bv_omega) $$ Hst Ha
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1) 3 (by bv_omega) $$ Fr Hf
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3) 1 (by bv_omega) $$ Fr Hp
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1) 1 (by bv_omega) $$ Fr H50
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1) 3 (by bv_omega) $$ Fr H48
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3) 1 (by bv_omega) $$ Fr S3
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1) 1 (by bv_omega) $$ Fr S5
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1 + 1) 1 (by bv_omega) $$ Fr S12
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S13
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S14
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S15
  rw [show vcW A.nj A.d - 15 + 1 + 3 + 1 + 1 + 3 + 1 + 1 + 1 + 1 + 1 + 1 = vcW A.nj A.d by omega]
  iapply K $$ %f %hret [Hv Hm Ht Hrs Fr HW HGl HJ HD] Hra
  unfold vcQ vmWorld cdIs
  iexists HG1
  rw [h0]
  iframe
  iexact Hv

set_option maxHeartbeats 8000000 in
/-- `0x405559`: start the loop at `pc` with `sl = nlocals + sp` values on the VM stack (R11):
store the feedback pointer in the frame, load the code pointer and the stack top. -/
theorem vb_pgo {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 (ls.length + st.length))
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = p)
    (hrip : f .RIP = 0x405559#64)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      slots (A.S - 0x48) 3 -∗ rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hfit := hfx.fx.fits
  have hbsz := hfx.bsz
  iintro #HX #IH Hv Hsl H48 HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave #Hfb := vb_objAt_fb $$ Ho
  ihave #Hcp := vb_objAt_cp $$ Ho
  ihave ⟨⟨%w, H70⟩, H68⟩ := slots_succ.1 $$ H70
  rw [ptsN_eq_bytes 8 (p + 80#64), ptsN_eq_bytes 8 (p + 32#64), ptsN_eq_bytes 8 (A.S - 0x70) w,
    ptsN_eq_bytes 8 (A.S - 0x78)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hfb (v := fi.fbP)
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try pside)
  xstep Hc with Hcp (v := fi.codeP)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]))
  all_goals vc_side (try pside)
  xstep Hc with H70 writes (bytesOf 8 fi.fbP)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 0x78 + 8#64 = A.S - 0x70 by bv_omega])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self]))
  all_goals vc_side (try pside)
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  have hR : VbRS A p fi f pc (ls.length + st.length) ∧ f .RIP = 0x405570#64 := by
    refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, hrip⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h4, h11, h13, h15]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 0x70), ← ptsN_eq_bytes 8 (A.S - 0x78)]
  ihave H68 := slots_mv (b := A.S - 0x68) (by bv_omega) $$ H68
  unfold vbLoop
  iapply IH $$ %HG1 %f %pc %ls %st %n %hR
  unfold vbResE vbRes vbFr
  iframe Hv Hsl
  isplitr; · ipureintro; exact ⟨hls, hd, hsm, hm⟩
  try unfold vmWorld
  iframe
  isplitl []; · iexact Ho
  iexact Hcs

set_option maxHeartbeats 16000000 in
/-- `0x40553a`: resume the loop at the frame's `pc` and `sp` (after a deoptimization, or when
`jit_compile` failed). -/
theorem vb_presume {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (hrip : f .RIP = 0x40553a#64)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
      ptsN (A.S - 0x44) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) -∗ slots (A.S - 0x40) 2 -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hs' := hs
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hlen := hfx.fx.wf.2.1
  have hnl := hfx.fx.wf.2.2.1
  have hms := hfx.fx.wf.2.2.2.1
  iintro #HX #IH Hpc Hsp H40 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave #Hnl := vb_fn_nl $$ Ho
  rw [ptsN_eq_bytes 4 (p + 20#64), ptsN_eq_bytes 4 (A.S - 0x48), ptsN_eq_bytes 4 (A.S - 0x44),
    ptsN_eq_bytes 8 (A.S - 0x78), ptsN_eq_bytes 8 (A.S - 0x58), ptsN_eq_bytes 8 (A.S - 0x50)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with H50 (v := A.a)
  all_goals vc_side (try rw [h4, show A.S - 120 + 40#64 = A.S - 0x50 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Hp (v := p)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 32#64 = A.S - 0x58 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 48#64 = A.S - 0x48 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Ha writes (bytesOf 8 A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h4]))
  all_goals vc_side (try rw [show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self]))
  all_goals vc_side (try pside)
  xstep Hc with Hsp (v := BitVec.ofNat 32 st.length)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 52#64 = A.S - 0x44 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  have q4 : (f .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have q11 : (f .GPR)[11]! = BitVec.ofNat 64 (ls.length + st.length) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [vb_sx32_ofNat (by omega), vb_sx32_ofNat (by omega), hls, BitVec.ofNat_add]
  have q13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have q15 : (f .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 4 (A.S - 0x48), ← ptsN_eq_bytes 4 (A.S - 0x44), ← ptsN_eq_bytes 8 (A.S - 0x78),
    ← ptsN_eq_bytes 8 (A.S - 0x58), ← ptsN_eq_bytes 8 (A.S - 0x50)]
  ihave H48 := (word8_split (A.S - 0x48)).2 $$ [Hpc Hsp]
  · isplitl [Hpc]; · iexists _; iexact Hpc
    iexists _; iapply ptsN_mv (by bv_omega) $$ Hsp
  ihave H40 := slots_mv (b := A.S - 0x48 + 8) (by bv_omega) $$ H40
  ihave H48 := (slots_succ (a := A.S - 0x48) (k := 2)).2 $$ [H48 H40]
  · iframe H40; iexact H48
  iapply vb_pgo (HG1 := HG1) hfx hcfg q4 q11 q13 q15 hrip hs' $$ HX IH Hv Hsl H48 HW
  unfold vbFrP
  iframe
  isplitl []; · iexact Ho
  iexact Hcs

variable [SafeJIT.Holds fprintf_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- `0x405530`: after a deoptimization of JIT code entered at `pc = 0`, record it with
`handle_deopt` and resume the loop at the frame's `pc` and `sp`. -/
theorem vb_pdeopt {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (hrip : f .RIP = 0x405530#64)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
      ptsN (A.S - 0x44) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) -∗ slots (A.S - 0x40) 2 -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hsl := hfx.sl
  have hal := hfx.al
  have hpc := depth_pc hs.2.1
  have hlen := hfx.fx.wf.2.1
  have hW : 214 ≤ vcW A.nj A.d := by unfold vcW vcF vcR jcW; omega
  have hop : fi.fc.byte pc < 45 := (wf_at hfx.fx.wf hs.2.1).1
  iintro #HX #IH Hpc Hsp H40 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave #Hhd := vb_hd_code $$ Ht
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 214) + (198 + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 1712) (vcW A.nj A.d - 214) (198 + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨H136, Hr⟩ := (slots_split (a := A.S - 1712) (b := A.S - 128) 198 1 (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x40553a#64 := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = A.S - 128 := by rw [h4]; bv_omega
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hs8]))
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hs8]
  have h7c : (f .GPR)[7]! = A.S - 0x58 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    bv_omega
  have M := vb_hdeopt (E := E) (Φ := Φ) (ra := ra1) (pm := A.pm)
    (Ee := A.Ee) (ob := A.ob) (p := p) (fi := fi) (pc := pc) hcfg hrip h7c
    (by rw [h4c]; bv_omega) (by rw [h4c]; unfold vcW vcF vcR jcW at hsl; bv_omega) hpc (by omega) hop
  rw [h4c] at M
  iapply M $$ Hhd HRo HC Ho Hp [Hpc] [H136] HW Hr
  · iapply ptsN_mv (by bv_omega) $$ Hpc
  · iapply slots_mv (by bv_omega) $$ H136
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hp, Hpc, H136, HW⟩ Hr
  ihave Hpc := ptsN_mv (show A.S - 0x58 + 16#64 = A.S - 0x48 by bv_omega) $$ Hpc
  subst hra1
  have q4 : (f3 .GPR)[4]! = A.S - 0x78 := by rw [h43]; bv_omega
  try simp only [bytesAt]
  ihave Hst := slots_cat (a := A.S - 1712) (b := A.S - 128) 198 1 (by bv_omega) $$ [H136] [Hr]
  · iapply slots_mv (by bv_omega) $$ H136
  · rw [← bytesOf_qword]; ihave H := ptsN_of_bytes $$ Hr; iapply slots_of_ptsN $$ H
  ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 1712) (vcW A.nj A.d - 214) (198 + 1) (by bv_omega) $$ Hlo Hst
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := (vcW A.nj A.d - 214) + (198 + 1)) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  iapply vb_presume (HG1 := HG1) hfx hcfg3 q4 hrip3 hs $$ HX IH Hpc Hsp H40 Hv Hsl HW
  unfold vbFrP
  iframe
  isplitl []; · iexact Ho
  iexact Hcs

end SafeJIT.X86.Sep
