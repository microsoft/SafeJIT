/-
The interpreter's prologue, part 2: entering the function's JIT code at `pc = 0`
(`0x405503`).
-/
import SafeJIT.X86.Sep.InterpEntA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 100000

private theorem vb_pstk_close {S : Addr} {W K : Nat} (hK : K + 20 = W) (hsl : 8 * W ≤ S.toNat) :
    slots (S - BitVec.ofNat 64 (8 * W)) 4 ∗ slots (S - 128 - BitVec.ofNat 64 (8 * K)) K ∗
      slots (S - 128) 1 ⊢ slots (S - BitVec.ofNat 64 (8 * W)) (W - 15) := by
  iintro ⟨H1, H2, H3⟩
  iapply slots_mvk (k := 4 + (K + 1)) rfl (by omega)
  iapply (slots_split (a := S - BitVec.ofNat 64 (8 * W)) (b := S - 128 - BitVec.ofNat 64 (8 * K))
    4 (K + 1) (by bv_omega)).2
  iframe H1
  iapply (slots_split (a := S - 128 - BitVec.ofNat 64 (8 * K)) (b := S - 128) K 1 (by bv_omega)).2
  iframe

private theorem vb_pslot {a b : Addr} (h : a = b) : slots a 1 ⊢ slots b 1 := by
  subst h; exact .rfl

set_option maxHeartbeats 32000000 in
/-- `0x405503`: enter the JIT code `j` (in RDI) of the function at `pc = 0`, and either return
its result or resume interpreting after a deoptimization. -/
theorem vb_penter {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = j)
    (hrip : f .RIP = 0x405503#64) (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitCode p fi j -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 0#32 -∗ ptsN (A.S - 0x44) (.own 1) rwPerm 4 0#32 -∗
      slots (A.S - 0x40) 2 -∗
      vstk (HG := HG1) A.a ls -∗ slots (A.a + BitVec.ofNat 64 (8 * ls.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hfit := hfx.fx.fits
  have hbsz := hfx.bsz
  have hsl := hfx.sl
  have hal := hfx.al
  have hdl := hfx.d
  have hd0 : fi.fc.depthAt 0 = (([] : List (BitVec 64)).length : Int) := hfx.fx.wf.1
  have hK : jeW + vcW A.nj (A.d + 1) + 20 = vcW A.nj A.d := by unfold vcW vcL vcF jeW; omega
  generalize hKd : jeW + vcW A.nj (A.d + 1) = K at hK
  iintro #HX #IH #Hjc Hx Hy H40 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #HV := vbCx_V $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := 4 + (K + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * K)) 4 (K + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨HK, Hr⟩ := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * K)) (b := A.S - 128) K 1
    (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x40550f#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [h4, show A.S - 120 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try rw [show A.S - 120 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h4]; bv_omega
  have q6 : (f .GPR)[6]! = A.S - 0x58 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_decide
  have hpre : JePre f A.nj A.d A.Ee fi A.a 0 ls [] n A.B A.rs := by
    have htop := hfx.fx.top
    have hblo := hfx.blo
    refine ⟨hcfg, ?_, ?_, hfx.nj, hdl, q2, hfx.fx.al, ?_, ?_, ?_, hfx.bal, hblo, ?_⟩
    · rw [q4]; bv_omega
    · rw [q4, hKd]; bv_omega
    · rw [q6]; bv_omega
    · simp only [List.length_nil, Nat.add_zero]; omega
    · simp only [List.length_nil, Nat.add_zero]; omega
    · omega
  have M := jit_enter_spec (HG := HG1) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (ob := A.ob) (p := p) (by rw [hrip]; try rfl) rfl hpre
  rw [q4, q6, q7, hKd] at M
  ihave ⟨⟨%r0, H40a⟩, H38⟩ := slots_succ.1 $$ H40
  simp only [bytesAt]
  rw [bytesOf_qword ra1]
  iapply M $$ HC HΦ HRo HV Ho Hjc [] [Hp H50 Hx Hy H40a Hv Hsl] Hrs HK [HW HGl HJ HD] Hr
  · ileft; ipureintro; rfl
  · unfold frameAt
    isplitr; · ipureintro; exact ⟨hls, hd0, Nat.zero_le _⟩
    iframe Hp
    isplitl [H50]; · iapply ptsN_mv (by bv_omega) $$ H50
    isplitl [Hx]; · iapply ptsN_mv (by bv_omega) $$ Hx
    isplitl [Hy]; · iapply ptsN_mv (by bv_omega) $$ Hy
    isplitl [H40a]
    · iapply slots_any 1; simp only [slots]; isplitl [H40a]; · iexists r0; iapply ptsN_mv (by bv_omega) $$ H40a
      iempintro
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    iframe
  · unfold vmWorld; iframe
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HQ Hr
  subst hra1
  have k4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 0x40550f#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  unfold jeQ
  rw [hKd]
  icases HQ with ⟨%HG', #T, HL, HK, Hw, R⟩
  ihave #T0 := epT_trans (HG := HG0) (HG' := HG1) (HG'' := HG') (R := A.rs) $$ Ht0 T
  ihave #Ho' := epT_fn (HG := HG1) (HG' := HG') $$ T Ho
  ihave #Hcs' := epT_consts (HG := HG1) (HG' := HG') $$ T Ho Hcs
  ihave Hst := vb_pstk_close hK hsl $$ [Hlo HK H128]
  · iframe
  ihave H38 := vb_pslot (b := A.S - 0x38) (by bv_omega) $$ H38
  icases Hw with ⟨HW, HGl, HJ, HD⟩
  icases R with (⟨%h0, F0, F8, F16, ⟨%r, F24, #Hr0⟩, Hs⟩ | ⟨%h1, %pc', %ls', %st', %n', %hh, Hfa⟩)
  · have g0 : gpr32 f3 0 = 0 := h0
    generalize hG3 : f3 .GPR = G3 at *
    xstep Hc
    xstep Hc
    simp (config := {decide := true}) only [g0, BitVec.and_self, ↓reduceIte] at hrip
    rw [ptsN_eq_bytes 8 (A.S - 88 + 24) r]
    xstep Hc with F24 (v := r)
    all_goals vc_side (try rw [k4, show A.S - 120 + 56#64 = A.S - 88 + 24 by bv_omega])
    all_goals vc_side (try pside)
    have R := vb_ret0 (HG0 := HG0) (HG1 := HG') (E := E) (Φ := Φ) (p := p) hfx hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k4)
    rw [hgpr] at R
    simp (disch := decide) only [vector_set!_getElem!_self] at R
    rw [← ptsN_eq_bytes 8 (A.S - 88 + 24) r]
    ihave H16 := fs_any_slots 1 rfl $$ F16
    ihave H24 := slots_of_ptsN $$ F24
    ihave H16 := vb_pslot (b := A.S - 0x48) (by bv_omega) $$ H16
    ihave H24 := vb_pslot (b := A.S - 0x40) (by bv_omega) $$ H24
    ihave H40 := slots_cat (a := A.S - 0x40) (b := A.S - 0x38) 1 1 (by bv_omega) $$ H24 H38
    ihave H48 := slots_cat (a := A.S - 0x48) (b := A.S - 0x40) 1 2 (by bv_omega) $$ H16 H40
    ihave F0 := ptsN_mv (b := A.S - 0x58) (by bv_omega) $$ F0
    ihave F8 := ptsN_mv (b := A.S - 0x50) (by bv_omega) $$ F8
    iapply R $$ Hc Hr0 [Hs] H48 HW [-]
    · iapply slots_mvk rfl (by omega) $$ Hs
    unfold vbFrP
    iframe
    isplitl []; · iexact T0
    isplitl []; · iexact Ho'
    iexact Hcs'
  · have g1 : gpr32 f3 0 = 1 := h1
    generalize hG3 : f3 .GPR = G3 at *
    xstep Hc
    xstep Hc
    simp (config := {decide := true}) only [g1, BitVec.and_self, ↓reduceIte] at hrip
    unfold frameAt
    icases Hfa with ⟨%hfa, F0, F8, F16, F20, F24, Hv, Hsl⟩
    obtain ⟨hls', hd', hsm'⟩ := hfa
    ihave H24 := fs_any_slots 1 rfl $$ F24
    ihave H24 := vb_pslot (b := A.S - 0x40) (by bv_omega) $$ H24
    ihave H40 := slots_cat (a := A.S - 0x40) (b := A.S - 0x38) 1 1 (by bv_omega) $$ H24 H38
    ihave F0 := ptsN_mv (b := A.S - 0x58) (by bv_omega) $$ F0
    ihave F8 := ptsN_mv (b := A.S - 0x50) (by bv_omega) $$ F8
    ihave F16 := ptsN_mv (b := A.S - 0x48) (by bv_omega) $$ F16
    ihave F20 := ptsN_mv (b := A.S - 0x44) (by bv_omega) $$ F20
    iapply vb_pdeopt (HG1 := HG') (pc := pc') (ls := ls') (st := st') (n := n') hfx hcfg
      (by rw [hgpr]; exact k4) hrip ⟨hls', hd', hsm', by simp only [List.length_nil, Nat.add_zero] at hh; omega⟩ $$ HX IH F16 F20 H40 Hv Hsl HW [-]
    unfold vbFrP
    iframe
    isplitl []; · iexact T0
    isplitl []; · iexact Ho'
    iexact Hcs'

end SafeJIT.X86.Sep
