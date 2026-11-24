/-
The interpreter's `JMP` (`0x4059b0`), part 2: on-stack replacement into the function's JIT
code at a loop header (`0x4059e4`, `0x4059f3`).
-/
import SafeJIT.X86.Sep.InterpJmpA
import SafeJIT.X86.Sep.InterpRet
import SafeJIT.X86.Sep.Intf.JitEntry
import SafeJIT.Sep.Model.CompFs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_has_entry_spec.Stmt] [SafeJIT.Holds jit_enter_spec.Stmt]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

/-- `vbFr` without the runtime's world `rtWorld`. -/
def vbFrW (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ ptsN (A.S - 0x70) (.own 1) rwPerm 8 fi.fbP ∗
  slots (A.S - 0x68) 2 ∗ ptsN (A.S - 0x58) (.own 1) rwPerm 8 p ∗
  ptsN (A.S - 0x50) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x48) 3 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗
  globalsInv (HG := HG) ∗ joinSt A.nj ∗ cdIs (A.d + 1) ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

theorem vbFrW_open {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ rtWorld (HG := HG) ∗ vbFrW (HG := HG) HG0 E Φ A p fi := by
  iintro Hfr
  unfold vbFrW vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

theorem vbFrW_close {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    rtWorld (HG := HG) ∗ vbFrW (HG := HG) HG0 E Φ A p fi ⊢ vbFr (HG := HG) HG0 E Φ A p fi := by
  iintro ⟨HW, Hfr⟩
  unfold vbFrW vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  try unfold vmWorld
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

theorem vbFrW_r128 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    vbFrW (HG := HG) HG0 E Φ A p fi ⊢
      slots (A.S - 128) 1 ∗ (slots (A.S - 128) 1 -∗ vbFrW (HG := HG) HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  have hW : 16 ≤ vcW A.nj A.d := by unfold vcW vcL vcF jeW; omega
  iintro Hfr
  unfold vbFrW
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave Hst := slots_mvk (k' := (vcW A.nj A.d - 16) + 1) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hr⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (b := A.S - 128)
    (vcW A.nj A.d - 16) 1 (by bv_omega)).1 $$ Hst
  iframe Hr
  iintro Hr
  ihave Hst := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (b := A.S - 128)
    (vcW A.nj A.d - 16) 1 (by bv_omega)).2 $$ [Hlo Hr]
  · iframe
  ihave Hst := slots_mvk (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

end

private theorem vb_jstk_close {S : Addr} {W K : Nat} (hK : K + 20 = W) (hsl : 8 * W ≤ S.toNat) :
    slots (S - BitVec.ofNat 64 (8 * W)) 4 ∗ slots (S - 128 - BitVec.ofNat 64 (8 * K)) K ∗
      slots (S - 128) 1 ⊢ slots (S - BitVec.ofNat 64 (8 * W)) (W - 15) := by
  iintro ⟨H1, H2, H3⟩
  iapply slots_mvk (k := 4 + (K + 1)) rfl (by omega)
  iapply (slots_split (a := S - BitVec.ofNat 64 (8 * W)) (b := S - 128 - BitVec.ofNat 64 (8 * K))
    4 (K + 1) (by bv_omega)).2
  iframe H1
  iapply (slots_split (a := S - 128 - BitVec.ofNat 64 (8 * K)) (b := S - 128) K 1 (by bv_omega)).2
  iframe

private theorem vb_jslots2 {S : Addr} :
    slots (S - 88 + 24) 1 ∗ slots (S - 72 + 8 + 8) 1 ⊢ slots (S - 0x40) 2 := by
  iintro ⟨H2, H3⟩
  simp only [slots]
  icases H2 with ⟨⟨%w2, H2⟩, -⟩
  icases H3 with ⟨⟨%w3, H3⟩, -⟩
  isplitl [H2]; · iexists w2; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists w3; iapply ptsN_mv (by bv_omega) $$ H3
  iempintro

private theorem vb_jslots3 {S : Addr} :
    slots (S - 88 + 16) 1 ∗ slots (S - 88 + 24) 1 ∗ slots (S - 72 + 8 + 8) 1 ⊢ slots (S - 0x48) 3 := by
  iintro ⟨H1, H23⟩
  ihave H23 := vb_jslots2 $$ H23
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H1
  iapply slots_succ.2
  isplitl [H1]; · iexists w1; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_mv (a := S - 0x40) (by bv_omega) $$ H23

variable [SafeJIT.Holds fprintf_spec.Stmt]

section
variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x405bb2`: under `--trace-jit`, report the on-stack replacement of `p` at the loop header
`t`, and continue at `0x405a1a`. -/
theorem vb_jtrace {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {H : IP} {p : Addr}
    {fi : FnInfo} {t : Nat} {S : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405bb2#64) (h4 : (f .GPR)[4]! = S)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t) (h15 : (f .GPR)[15]! = p)
    (hal : S.toNat % 16 = 0) (hsl : 1576 ≤ S.toNat) (ht : t < 2 ^ 31) :
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ rtCtx pm -∗ □ objAt p (.fn fi) -∗
      slots (S - 1576) 197 -∗ wX H -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x405a1a#64 ∧ (f' .GPR)[4]! = S ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (S - 1576) 197 -∗ wX H -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc #HC #Ho Hs HW K
  ihave ⟨%pe, #Hpe, HW⟩ := wX_errP $$ HW
  ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn0, hsnl⟩, #Hnm, #Hsn⟩ := vt_objAt_name $$ Ho
  ihave ⟨Hs, S1⟩ := (slots_split (a := S - 1576) (b := S - 8) 196 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (p + 8#64), ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (S - 8)]
  xstep Hc with Hnm (v := nm)
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try pside)
  xstep Hc with Hpe (v := pe)
  all_goals vc_side (try pside)
  have e3 : gpr32 f 3 = BitVec.ofNat 32 t := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405bcb#64 := ⟨_, rfl⟩
  xstep Hc with S1 writes (bytesOf 8 ra1)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  rw [bytesOf_qword ra1]
  have r4 : (f .GPR)[4]! = S - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
  have rr : (f .GPR)[7]! = pe ∧ (f .GPR)[6]! = 0x41837e#64 ∧ (f .GPR)[2]! = nm ∧
      (f .GPR)[1]! = BitVec.ofNat 64 t := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3]
    try (apply BitVec.eq_of_toNat_eq; simp; omega)
  obtain ⟨r7, r6, r2, r1⟩ := rr
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have hV := vt_osF_fmt nm (BitVec.ofNat 64 t) ⟨nm, .discard, pn, sn⟩ hnm rfl hpn hsn0
  have M := vt_fprintf (E := E) (Φ := Φ) (H := H) (pm := pm) (ra := ra1) (pe := pe)
    (fa := 0x41837e#64) (fs := vtOsF) (args := [nm, BitVec.ofNat 64 t])
    (ss := [⟨nm, .discard, pn, sn⟩])
    hcfg (by rw [hrip]) (by rw [r4]; bv_omega) (by rw [r4]; bv_omega) r7 r6 vt_osF_ro
    vt_fs_ok.2.2.1 vt_fs_ok.2.2.2 (by dsimp only; omega)
    (fun R ⟨_, hR, _⟩ => vt_osF_va (by rw [hR 2 (by omega) (by omega)]; exact r2)
      (by rw [hR 3 (by omega) (by omega)]; exact r1))
    hV
  rw [r4] at M
  iapply M $$ HC [] [Hs] [] HW S1
  · rw [ptsN_eq_bytes]; iexact Hpe
  · iapply slots_mv (by bv_omega) $$ Hs
  · iapply vt_strs1 $$ Hsn
  iintro %f3 %hx ⟨Hs, -, HW⟩ S1
  obtain ⟨hcfg3, hrip3, h43, hk3⟩ := hx
  subst hra1
  have s4 : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  have sk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => by rw [hk3 i hi, rk i hi]
  clear hk3 rk hgpr
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc
  have hk : Cfg f ∧ f .RIP = 0x405a1a#64 ∧ (f .GPR)[4]! = S ∧
      ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
    · rw [hgpr]; exact s4
    · rw [hgpr]; exact sk i hi
  iapply K $$ %f %hk [Hs S1]
  · rw [← bytesOf_qword]; ihave S1 := ptsN_of_bytes $$ S1; ihave S1 := slots_of_ptsN $$ S1
    iapply (slots_split (a := S - 1576) (b := S - 8) 196 1 (by bv_omega)).2
    iframe S1; iapply slots_mv (by bv_omega) $$ Hs
  iexact HW

end

/-- The JIT code field of `p`, the hole in the world while entering its JIT code. -/
def jitW (p : Addr) (fi : FnInfo) : IP := iprop(∃ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' ∗ jitOk p fi j')

section
variable [HG : HeapGS]

/-- `vbFrW` with the loop header and the stack depth taken out. -/
def vbFrJ (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ ptsN (A.S - 0x70) (.own 1) rwPerm 8 fi.fbP ∗
  slots (A.S - 0x68) 2 ∗ ptsN (A.S - 0x58) (.own 1) rwPerm 8 p ∗
  ptsN (A.S - 0x50) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x40) 2 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗
  globalsInv (HG := HG) ∗ joinSt A.nj ∗ cdIs (A.d + 1) ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

end

set_option maxHeartbeats 32000000 in
/-- `0x405a1a`: enter the JIT code `j` of the function at the loop header `t` (on-stack
replacement), and either return its result or resume interpreting after a deoptimization. -/
theorem vb_jenter2 {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t)
    (ht : t < fi.fc.len) (htg : fi.tgts.getD t 0 ≠ 0)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt t = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) (hrip : f .RIP = 0x405a1a#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitCode p fi j -∗
      □ jitEntry p fi j t -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗ wX (HG := HG1) (jitW p fi) -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
      ptsN (A.S - 0x44) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) -∗
      vbFrJ (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hlen := hfx.fx.wf.2.1
  have hfit := hfx.fx.fits
  have hbsz := hfx.bsz
  have hsl := hfx.sl
  have hal := hfx.al
  have hdl := hfx.d
  have hK : jeW + vcW A.nj (A.d + 1) + 20 = vcW A.nj A.d := by unfold vcW vcL vcF jeW; omega
  generalize hKd : jeW + vcW A.nj (A.d + 1) = K at hK
  iintro #HX #IH #Hjc #Hje Hj HW Hv Hsl Hx Hy Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #HV := vbCx_V $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  unfold vbFrJ
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H40, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave H40 := slots_mv (b := A.S - 0x48 + 8) (by bv_omega) $$ H40
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := 4 + (K + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * K)) 4 (K + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨HK, Hr⟩ := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * K)) (b := A.S - 128) K 1
    (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8, ptsN_eq_bytes 8 (p + 104#64)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hj (v := j)
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try pside)
  have hm20 := hfx.fx.wf
  have e3' : gpr32 f 3 = BitVec.ofNat 32 t := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405a2a#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [h4, show A.S - 120 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have q6 : (f .GPR)[6]! = A.S - 0x58 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 t := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3']
    apply BitVec.eq_of_toNat_eq; simp; omega
  have qs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hpre : JePre f A.nj A.d A.Ee fi A.a t ls st n A.B A.rs := by
    have htop := hfx.fx.top
    have hblo := hfx.blo
    refine ⟨hcfg, ?_, ?_, hfx.nj, hdl, q2, hfx.fx.al, ?_, ?_, ?_, hfx.bal, hblo, ?_⟩
    · rw [q4]; bv_omega
    · rw [q4, hKd]; bv_omega
    · rw [q6]; bv_omega
    · omega
    · omega
    · omega
  have M := jit_enter_spec (HG := HG1) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (ob := A.ob) (p := p) (by rw [hrip]; try rfl) rfl hpre
  rw [q4, q6, q7, hKd] at M
  ihave ⟨⟨%r0, H40a⟩, H38⟩ := slots_succ.1 $$ H40
  simp only [bytesAt]
  rw [bytesOf_qword ra1]
  iapply M $$ HC HΦ HRo HV Ho Hjc [] [Hp H50 Hx Hy H40a Hv Hsl] Hrs HK [HW Hj HGl HJ HD] Hr
  · iright; isplitl; · iexact Hje
    ipureintro; exact htg
  · unfold frameAt
    isplitr; · ipureintro; exact ⟨hls, hd, hsm⟩
    iframe Hp
    isplitl [H50]; · iapply ptsN_mv (by bv_omega) $$ H50
    isplitl [Hx]; · iapply ptsN_mv (by bv_omega) $$ Hx
    isplitl [Hy]; · iapply ptsN_mv (by bv_omega) $$ Hy
    isplitl [H40a]
    · iapply slots_any 1; simp only [slots]; isplitl [H40a]; · iexists r0; iapply ptsN_mv (by bv_omega) $$ H40a
      iempintro
    iframe
  · isplitl [HW Hj]
    · iapply wX_close $$ HW
      unfold jitW; iexists j; isplitl [Hj]; · iapply ptsN_of_bytes $$ Hj
      unfold jitOk; iright; iexact Hjc
    iframe
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HQ Hr
  subst hra1
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk3 i hi).trans (qs i hi)
  have k4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  have k14 : (f3 .GPR)[14]! = fi.codeP := (k3 14 (by decide)).trans h14
  have k15 : (f3 .GPR)[15]! = p := (k3 15 (by decide)).trans h15
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 0x405a2a#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  unfold jeQ
  rw [hKd]
  icases HQ with ⟨%HG', #T, HL, HK, Hw, R⟩
  ihave #T0 := epT_trans (HG := HG0) (HG' := HG1) (HG'' := HG') (R := A.rs) $$ Ht0 T
  ihave #Ho' := epT_fn (HG := HG1) (HG' := HG') $$ T Ho
  ihave #Hcs' := epT_consts (HG := HG1) (HG' := HG') $$ T Ho Hcs
  ihave Hst := vb_jstk_close hK hsl $$ [Hlo HK H128]
  · iframe
  have g3 := hcfg3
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
    xstep Hc
    have R := vb_ret (HG0 := HG0) (HG1 := HG') (E := E) (Φ := Φ) (p := p) hfx hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k4)
    rw [hgpr] at R
    simp (disch := decide) only [vector_set!_getElem!_self] at R
    rw [← ptsN_eq_bytes 8 (A.S - 88 + 24) r]
    ihave H16 := fs_any_slots 1 rfl $$ F16
    ihave H24 := slots_of_ptsN $$ F24
    ihave H48 := vb_jslots3 $$ [H16 H24 H38]
    · iframe
    ihave F8 := ptsN_mv (b := A.S - 0x50) (by bv_omega) $$ F8
    iapply R $$ Hc Hr0 [Hs] [-]
    · iapply slots_mvk rfl hm $$ Hs
    unfold vbFr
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
    ihave H40 := vb_jslots2 $$ [H24 H38]
    · iframe
    ihave F8 := ptsN_mv (b := A.S - 0x50) (by bv_omega) $$ F8
    ihave F16 := ptsN_mv (b := A.S - 0x48) (by bv_omega) $$ F16
    ihave F20 := ptsN_mv (b := A.S - 0x44) (by bv_omega) $$ F20
    iapply vb_jdeopt (HG1 := HG') (pc := pc') (ls := ls') (st := st') (n := n') hfx hcfg
      (by rw [hgpr]; exact k4) (by rw [hgpr]; exact k14) (by rw [hgpr]; exact k15) hrip
      ⟨hls', hd', hsm', by omega⟩ $$ HX IH F16 F20 Hv Hsl [-]
    unfold vbFrH
    iframe
    isplitl []; · iexact T0
    isplitl []; · iexact Ho'
    iexact Hcs'

set_option maxHeartbeats 32000000 in
/-- `0x4059f3`: record the loop header `t` and the stack depth in the frame, report the
on-stack replacement under `--trace-jit`, and enter the JIT code `j` (`vb_jenter2`). -/
theorem vb_jenter {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t)
    (ht : t < fi.fc.len) (htg : fi.tgts.getD t 0 ≠ 0)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt t = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) (hrip : f .RIP = 0x4059f3#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitCode p fi j -∗
      □ jitEntry p fi j t -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗ wX (HG := HG1) (jitW p fi) -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      vbFrW (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hs0 := hs
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hlen := hfx.fx.wf.2.1
  have hfit := hfx.fx.fits
  have hbsz := hfx.bsz
  have hsl := hfx.sl
  have hal := hfx.al
  have hW : 214 ≤ vcW A.nj A.d := by unfold vcW vcF vcR jcW; omega
  iintro #HX #IH #Hjc #Hje Hj HW Hv Hsl Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave #O12 := vb_ro_b 12 (by decide) $$ HRo
  ihave #O12 := cell_ptsN1 $$ O12
  unfold vbFrW
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave #Hnl := vb_fn_nl $$ Ho
  ihave ⟨H48, H40⟩ := slots_succ.1 $$ H48
  ihave ⟨⟨%x, Hx⟩, ⟨%y, Hy⟩⟩ := (word8_split (A.S - 0x48)).1 $$ H48
  rw [ptsN_eq_bytes 8 (A.S - 0x78), ptsN_eq_bytes 4 (A.S - 0x48),
    ptsN_eq_bytes 4 (A.S - 0x48 + 4), ptsN_eq_bytes 4 (p + 20#64), ptsN_eq_bytes 1 (&opt#64 + 12#64)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try rw [h4, show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 t := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 t))
  all_goals vc_side (try rw [h4, show A.S - 120 + 48#64 = A.S - 72 by bv_omega])
  all_goals vc_side (try rw [e3])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  have hm20 := hfx.fx.wf
  have ea : gpr32 f 0 = BitVec.ofNat 32 (ls.length + st.length) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h12, show A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) - A.a =
      BitVec.ofNat 64 (8 * (ls.length + st.length)) by bv_omega]
    rw [BitVec.sshiftRight', BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega)]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try pside)
  have eb : gpr32 f 0 = BitVec.ofNat 32 st.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, ea]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc with O12 (v := A.ob.getD 12 0)
  all_goals vc_side (try pside)
  have eb' : gpr32 f 0 = BitVec.ofNat 32 st.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, ea]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc with Hy writes (bytesOf 4 (BitVec.ofNat 32 st.length))
  all_goals vc_side (try rw [h4, show A.S - 120 + 52#64 = A.S - 0x48 + 4 by bv_omega])
  all_goals vc_side (try rw [eb'])
  all_goals vc_side (try pside)
  xstep Hc
  have hR : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4, h12, h13, h14, h15]
  have g3 : (f .GPR)[3]! = BitVec.ofNat 64 t := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  clear hgpr
  ihave Ha := ptsN_of_bytes $$ Ha
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hy := ptsN_of_bytes $$ Hy
  ihave Hy := ptsN_mv (b := A.S - 0x44) (by bv_omega) $$ Hy
  ihave H40 := slots_mv (b := A.S - 0x40) (by bv_omega) $$ H40
  split at hrip
  · ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
      (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 212) + 197) rfl (by omega) $$ Hst
    ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
      (b := A.S - 120 - 1576) (vcW A.nj A.d - 212) 197 (by bv_omega)).1 $$ Hst
    have M := vb_jtrace (E := E) (Φ := Φ) (pm := A.pm) (H := jitW p fi) (p := p) (fi := fi) (t := t)
      hcfg hrip hR.r4 g3 hR.r15 (by bv_omega) (by unfold vcW vcF vcR jcW at hsl; bv_omega) (by omega)
    iapply M $$ Hc HC Ho Hst HW
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hst HW
    have hR' : VbRS A p fi f' pc (ls.length + st.length) :=
      ⟨hcfg', h4', (hk' 12 (by decide)).trans hR.r12, (hk' 13 (by decide)).trans hR.r13,
        (hk' 14 (by decide)).trans hR.r14, (hk' 15 (by decide)).trans hR.r15⟩
    ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
      (b := A.S - 120 - 1576) (vcW A.nj A.d - 212) 197 (by bv_omega) $$ Hlo Hst
    ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
      (k := (vcW A.nj A.d - 212) + 197) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
    iapply vb_jenter2 hfx hR' ((hk' 3 (by decide)).trans g3) ht htg hs0 hrip' $$ HX IH Hjc Hje Hj HW
      Hv Hsl Hx Hy [Ht0 Hrs Ha Hf H68 Hp H50 H40 Hsv Hst HGl HJ HD Hra K]
    unfold vbFrJ
    iframe
    isplitl []; · iexact Ho
    iexact Hcs
  · iapply vb_jenter2 hfx hR g3 ht htg hs0 hrip $$ HX IH Hjc Hje Hj HW Hv Hsl Hx Hy
      [Ht0 Hrs Ha Hf H68 Hp H50 H40 Hsv Hst HGl HJ HD Hra K]
    unfold vbFrJ
    iframe
    isplitl []; · iexact Ho
    iexact Hcs

set_option maxHeartbeats 32000000 in
/-- `0x4059e4`: ask the JIT code `j` (in RDI) for an entry at the loop header `t`, and enter it
if there is one. -/
theorem vb_jtry {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t)
    (h7 : (f .GPR)[7]! = j) (ht : t < fi.fc.len) (htg : fi.tgts.getD t 0 ≠ 0)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt t = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) (hrip : f .RIP = 0x4059e4#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitCode p fi j -∗
      ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗ wX (HG := HG1) (jitW p fi) -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      vbFrW (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hrs0 := hrs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hlen := hfx.fx.wf.2.1
  iintro #HX #IH #Hjc Hj HW Hv Hsl Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨Hr, Hfc⟩ := vbFrW_r128 (HG := HG1) hfx $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  have e3 : gpr32 f 3 = BitVec.ofNat 32 t := by
    unfold gpr32; rw [h3]; apply BitVec.eq_of_toNat_eq; simp; try omega
  generalize hG : f .GPR = Gr at *
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x4059eb#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [h4, show A.S - 0x78 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have q6 : (f .GPR)[6]! = BitVec.ofNat 64 t := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have qs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := jit_has_entry_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (p := p) (fi := fi) (pc := t) hcfg (by rw [hrip]; try rfl) rfl q6 ht (by omega)
  rw [q4, q7] at M
  simp only [bytesAt]
  rw [bytesOf_qword ra1]
  iapply M $$ Ht Hjc Hr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R Hr
  subst hra1
  simp only []
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk3 i hi).trans (qs i hi)
  have hR3 : VbRS A p fi f3 pc (ls.length + st.length) :=
    ⟨hcfg3, by rw [h43]; bv_omega, (k3 12 (by decide)).trans h12, (k3 13 (by decide)).trans h13,
      (k3 14 (by decide)).trans h14, (k3 15 (by decide)).trans h15⟩
  have k3' : (f3 .GPR)[3]! = BitVec.ofNat 64 t := (k3 3 (by decide)).trans h3
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 0x4059eb#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  ihave Hfr := Hfc $$ H128
  clear hk3 qs
  generalize hal : (f3 .GPR)[0]!.setWidth 8 = al
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  rw [hal] at hrip
  have hR4 : VbRS A p fi f3 pc (ls.length + st.length) := by
    obtain ⟨_, a4, a12, a13, a14, a15⟩ := hR3
    rw [hG3] at a4 a12 a13 a14 a15
    exact ⟨hcfg, by rw [hgpr]; exact a4, by rw [hgpr]; exact a12, by rw [hgpr]; exact a13,
      by rw [hgpr]; exact a14, by rw [hgpr]; exact a15⟩
  have k3g : (f3 .GPR)[3]! = BitVec.ofNat 64 t := by rw [hgpr]; exact k3'
  split at hrip <;> rename_i hc
  · iapply vb_jgo (HG1 := HG1) hR4 k3g (by omega) hrip $$ Hc IH [Hv Hsl Hfr Hj HW]
    unfold vbResE vbRes
    iframe Hv Hsl
    isplitr; · ipureintro; exact hs
    iapply vbFrW_close
    iframe Hfr
    iapply wX_close $$ HW
    unfold jitW; iexists j; iframe Hj
    unfold jitOk; iright; iexact Hjc
  · icases R with (%h0 | #Hje)
    · exfalso; subst h0; simp at hc
    iapply vb_jenter hfx hR4 k3g ht htg hs hrip $$ HX IH Hjc Hje Hj HW Hv Hsl Hfr

end SafeJIT.X86.Sep
