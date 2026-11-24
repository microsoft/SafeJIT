/-
The interpreter's `JMP` (`0x4059b0`), part 1: continuing the loop at the jump target
(`0x405ab8`), and resuming it after a deoptimization of on-stack-replaced JIT code (`0x405bd0`).
-/
import SafeJIT.X86.Sep.InterpDeopt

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

omit G J in
theorem vb_jmp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 33) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ fc.depthAt (fc.u16 (pc + 1)) = (k : Int) ∧ pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, -, -, -, -, -, -, -, h10, -, -⟩ := hw
  simp only [hop] at h2 h10 ⊢; simp at h2 h10 ⊢; omega

section
variable [HG : HeapGS]

/-- `vbFr` with the frame's `pc` and `sp` fields (`S - 0x48`, `S - 0x44`) taken out. -/
def vbFrH (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ ptsN (A.S - 0x70) (.own 1) rwPerm 8 fi.fbP ∗
  slots (A.S - 0x68) 2 ∗ ptsN (A.S - 0x58) (.own 1) rwPerm 8 p ∗
  ptsN (A.S - 0x50) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x40) 2 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗ vmWorld (HG := HG) A.nj (A.d + 1) ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

theorem vbFrH_close {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    {x y : BitVec 32} :
    ptsN (A.S - 0x48) (.own 1) rwPerm 4 x ∗ ptsN (A.S - 0x44) (.own 1) rwPerm 4 y ∗
      vbFrH (HG := HG) HG0 E Φ A p fi ⊢ vbFr (HG := HG) HG0 E Φ A p fi := by
  iintro ⟨Hx, Hy, Hfr⟩
  unfold vbFrH vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H40, Hsv, Hst, HW, Hra, K⟩
  ihave H48 := (word8_split (A.S - 0x48)).2 $$ [Hx Hy]
  · isplitl [Hx]; · iexists x; iexact Hx
    iexists y; iapply ptsN_mv (by bv_omega) $$ Hy
  ihave H40 := slots_mv (b := A.S - 0x48 + 8) (by bv_omega) $$ H40
  ihave H48 := (slots_succ (a := A.S - 0x48) (k := 2)).2 $$ [H48 H40]
  · iframe H40; iexact H48
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

/-- `vbFr` with the frame's `pc` and `sp` fields taken out. -/
theorem vbFrH_open {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ word4 (A.S - 0x48) ∗ word4 (A.S - 0x44) ∗
      vbFrH (HG := HG) HG0 E Φ A p fi := by
  iintro Hfr
  unfold vbFrH vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, HW, Hra, K⟩
  ihave ⟨H48, H40⟩ := (slots_succ (a := A.S - 0x48) (k := 2)).1 $$ H48
  ihave H40 := slots_mv (b := A.S - 0x40) (by bv_omega) $$ H40
  ihave ⟨Hx, Hy⟩ := (word8_split (A.S - 0x48)).1 $$ H48
  iframe Hx
  isplitl [Hy]
  · icases Hy with ⟨%y, Hy⟩; iexists y; iapply ptsN_mv (by bv_omega) $$ Hy
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

end

set_option maxHeartbeats 8000000 in
/-- `0x405ab8`: continue the loop at the jump target `t` (in RBX). -/
theorem vb_jgo {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    {f : Regs} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t)
    (ht : t < 2 ^ 16) (hrip : f .RIP = 0x405ab8#64) :
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ vbLoop HG0 E Φ A p fi -∗
      vbResE HG1 HG0 E Φ A p fi t ls st n -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #IH Hs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have hR : VbRS A p fi f t (ls.length + st.length) ∧ f .RIP = 0x405570#64 := by
    refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, hrip⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h4, h12, h13, h14, h15]
    simp only [gpr32, hG, h3]; apply BitVec.eq_of_toNat_eq; simp; omega
  unfold vbLoop
  iapply IH $$ %HG1 %f %t %ls %st %n %hR
  iexact Hs

section
variable [HG : HeapGS]

/-- A live function's `nlocals` field. -/
theorem vb_fn_nl {p : Addr} {fi : FnInfo} :
    objAt (HG := HG) p (.fn fi) ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, Hn, -⟩, -⟩
  iexact Hn

end

omit G J in
theorem vb_r12_addr (a : Addr) {u v : Nat} (hu : u < 2 ^ 31) (hv : v < 2 ^ 31) :
    a + (BitVec.signExtend 64 (BitVec.ofNat 32 u) + BitVec.signExtend 64 (BitVec.ofNat 32 v)) <<< 3#2 =
      a + BitVec.ofNat 64 (8 * (u + v)) := by
  rw [vb_sx32_ofNat hu, vb_sx32_ofNat hv]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x405bd0`: after a deoptimization, record it with `handle_deopt` and resume the loop at
the frame's `pc` and `sp`. -/
theorem vb_jdeopt {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h14 : (f .GPR)[14]! = fi.codeP)
    (h15 : (f .GPR)[15]! = p) (hrip : f .RIP = 0x405bd0#64)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
      ptsN (A.S - 0x44) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      vbFrH (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hlen := hfx.fx.wf.2.1
  have hfit := hfx.fx.fits
  have hbsz := hfx.bsz
  have hsl := hfx.sl
  have hal := hfx.al
  have hW : 214 ≤ vcW A.nj A.d := by unfold vcW vcF vcR jcW; omega
  have hop : fi.fc.byte pc < 45 := (wf_at hfx.fx.wf hd).1
  iintro #HX #IH Hpc Hsp Hv Hsl Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave #Hhd := vb_hd_code $$ Ht
  unfold vbFrH
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H40, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  ihave #Hnl := vb_fn_nl $$ Ho
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 214) + (198 + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 1712) (vcW A.nj A.d - 214) (198 + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨H136, Hr⟩ := (slots_split (a := A.S - 1712) (b := A.S - 128) 198 1 (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405bda#64 := ⟨_, rfl⟩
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
  have gk : ∀ i, i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h4 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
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
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' : i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gk i hi'.1 hi'.2]
  have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  have q14 := (k3 14 (by decide)).trans h14
  have q15 := (k3 15 (by decide)).trans h15
  clear hk3 k3 gk hgpr h4c h7c M
  generalize hF3 : f3 .GPR = F3 at *
  rw [ptsN_eq_bytes 4 (p + 20#64), ptsN_eq_bytes 4 (A.S - 0x48), ptsN_eq_bytes 4 (A.S - 0x44),
    ptsN_eq_bytes 8 (A.S - 0x78)]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals vc_side (try rw [q15])
  all_goals vc_side (try pside)
  xstep Hc with Hsp (v := BitVec.ofNat 32 st.length)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]))
  all_goals vc_side (try rw [show A.S - 120 + 52#64 = A.S - 0x44 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]))
  all_goals vc_side (try rw [show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]))
  all_goals vc_side (try rw [show A.S - 120 + 48#64 = A.S - 0x48 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have hR : VbRS A p fi f3 pc (ls.length + st.length) ∧ f3 .RIP = 0x405570#64 := by
    refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, hrip⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, q4, q14, q15]
    · rw [vb_r12_addr _ (by omega) (by omega), hls]
    · apply BitVec.eq_of_toNat_eq; simp; omega
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 4 (A.S - 0x48), ← ptsN_eq_bytes 4 (A.S - 0x44), ← ptsN_eq_bytes 8 (A.S - 0x78)]
  ihave Hst := slots_cat (a := A.S - 1712) (b := A.S - 128) 198 1 (by bv_omega) $$ [H136] [Hr]
  · iapply slots_mv (by bv_omega) $$ H136
  · rw [← bytesOf_qword]; ihave H := ptsN_of_bytes $$ Hr; iapply slots_of_ptsN $$ H
  ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 1712) (vcW A.nj A.d - 214) (198 + 1) (by bv_omega) $$ Hlo Hst
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := (vcW A.nj A.d - 214) + (198 + 1)) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  ihave Hfr := vbFrH_close (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) (A := A) (p := p) (fi := fi) $$ [Hpc Hsp Ht0 Hrs Ha Hf H68 Hp H50 H40 Hsv Hst HW HGl HJ HD Hra K]
  · iframe Hpc Hsp
    unfold vbFrH
    try unfold vmWorld
    iframe
    isplitl []
    · iexact Ho
    · iexact Hcs
  unfold vbLoop
  iapply IH $$ %HG1 %f3 %pc %ls %st %n %hR
  unfold vbResE vbRes
  iframe Hv Hsl Hfr
  ipureintro; exact ⟨hls, hd, hsm, hm⟩

end SafeJIT.X86.Sep
