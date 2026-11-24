/-
`handle_deopt(f)` (`0x405170`): count a deoptimization of `f->fn`, drop its JIT code and reset
its tiering counters, or disable the JIT for it once `opt.max_deopts` is reached.
-/
import SafeJIT.X86.Sep.InterpTrace
import SafeJIT.Sep.Model.Strtol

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

/-- A byte of `opt`. -/
theorem vb_ro_b {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ (&opt#64 + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
  iexact Hb

/-- A 4-byte field of `opt`. -/
theorem vb_ro_w4 {E : Addr} {ob : List Byte} (k : Nat) (hk : k + 4 ≤ 16) :
    vmRo E ob ⊢ ∃ w, ptsN (&opt#64 + BitVec.ofNat 64 k) .discard rwPerm 4 w := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_mid _ k 4 _ (by omega) $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) (bs := (ob.drop k).take 4) (by simp; omega)
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

section
variable [HG : HeapGS]

variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x405174`: count the deoptimization of `p` and, under `--trace-jit`, report it. -/
theorem vb_hd_tr {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {H : IP} {b : Byte}
    {p fr : Addr} {fi : FnInfo} {pc : Nat} {deopts : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405174#64) (h3 : (f .GPR)[3]! = p) (h7 : (f .GPR)[7]! = fr)
    (hal : (f .GPR)[4]!.toNat % 16 = 0) (hsl : 1584 ≤ (f .GPR)[4]!.toNat)
    (hpc : pc < fi.fc.len) (hpc' : pc < 2 ^ 31) (hop : fi.fc.byte pc < 45) :
    ⊢ codeAt 0x405170#64 vbHdCode -∗ □ rtCtx pm -∗ □ objAt p (.fn fi) -∗
      □ ptsN (&opt#64 + 12#64) .discard rwPerm 1 b -∗
      ptsN (fr + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
      ptsN (p + 96#64) (.own 1) rwPerm 4 deopts -∗
      slots ((f .GPR)[4]! - 1576) 197 -∗ wX H -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x405186#64 ∧ (f' .GPR)[4]! = (f .GPR)[4]! ∧ (f' .GPR)[3]! = p ∧
          gpr32 f' 2 = deopts + 1 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (fr + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
        ptsN (p + 96#64) (.own 1) rwPerm 4 (deopts + 1) -∗
        slots ((f .GPR)[4]! - 1576) 197 -∗ wX H -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = s at *
  iintro #Hc #HC #Ho #O12 Hpc Hde Hs HW K
  rw [ptsN_eq_bytes 1 (&opt#64 + 12#64), ptsN_eq_bytes 4 (p + 96#64)]
  xstep Hc with O12 (v := b)
  all_goals vc_side (try pside)
  xstep Hc with Hde (v := deopts)
  all_goals vc_side (try rw [h3])
  all_goals vc_side (try pside)
  xstep Hc
  have e2 : gpr32 f 2 = deopts + 1 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc with Hde writes (bytesOf 4 (deopts + 1))
  all_goals vc_side (try rw [h3])
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  have q3 : (f .GPR)[3]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have q4 : (f .GPR)[4]! = s := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  have q7 : (f .GPR)[7]! = fr := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have qk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have q2 : gpr32 f 2 = deopts + 1 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
  clear hgpr
  generalize hF : f .GPR = F at *
  split at hrip
  · ihave ⟨%pe, #Hpe, HW⟩ := wX_errP $$ HW
    ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn0, hsnl⟩, #Hnm, #Hsn⟩ := vt_objAt_name $$ Ho
    ihave #Hcp := vt_objAt_cp $$ Ho
    ihave #Hb := code_cell (i := pc) hpc $$ Ho
    ihave #Hb := cell_ptsN1 $$ Hb
    ihave ⟨#Hop, #Hon⟩ := rtCtx_opName (fi.fc.byte pc) hop $$ HC
    ihave ⟨Hs, S1⟩ := (slots_split (a := s - 1576) (b := s - 8) 196 1 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
    rw [ptsN_eq_bytes 4 (fr + 16#64), ptsN_eq_bytes 8 (p + 32#64), ptsN_eq_bytes 8 &stderr#64,
      ptsN_eq_bytes 1 (fi.codeP + BitVec.ofNat 64 pc), ptsN_eq_bytes 8 (p + 8#64),
      ptsN_eq_bytes 8 (&op_names#64 + BitVec.ofNat 64 (8 * fi.fc.byte pc)), ptsN_eq_bytes 8 (s - 8)]
    xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
    all_goals vc_side (try rw [q7])
    all_goals vc_side (try pside)
    rw [vb_sx32_ofNat hpc'] at hgpr
    xstep Hc with Hcp (v := fi.codeP)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q3]))
    all_goals vc_side (try pside)
    xstep Hc
    xstep Hc with Hpe (v := pe)
    all_goals vc_side (try pside)
    xstep Hc
    xstep Hc with Hb (v := fi.fc.code.getD pc 0)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals vc_side (try pside)
    xstep Hc with Hnm (v := nm)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q3]))
    all_goals vc_side (try pside)
    have eop : BitVec.setWidth 64 (fi.fc.code.getD pc 0) <<< 3#2 + 4333568#64 =
        4333568#64 + BitVec.ofNat 64 (8 * fi.fc.byte pc) := vb_opn_addr _
    xstep Hc with Hop (v := opPtrs.getD (fi.fc.byte pc) 0)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]))
    all_goals vc_side (try rw [eop])
    all_goals vc_side (try pside)
    xstep Hc
    obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x4051de#64 := ⟨_, rfl⟩
    xstep Hc with S1 writes (bytesOf 8 ra1)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]))
    all_goals vc_side (try (subst hra1; pside))
    all_goals vc_side (try pside)
    rw [bytesOf_qword ra1]
    have r4 : (f .GPR)[4]! = s - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]
    have rr : (f .GPR)[7]! = pe ∧ (f .GPR)[6]! = 0x4187c8#64 ∧ (f .GPR)[2]! = F[2]! ∧
        (f .GPR)[1]! = nm ∧ (f .GPR)[8]! = BitVec.ofNat 64 pc ∧
        (f .GPR)[9]! = opPtrs.getD (fi.fc.byte pc) 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    obtain ⟨r7, r6, r2, r1, r8, r9⟩ := rr
    have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F[i]! := by
      intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    obtain ⟨-, hol⟩ := opNames_ok _ hop
    ihave %hpm := rtCtx_pm $$ HC
    have hz := opName_nz (fi.fc.byte pc)
    generalize opName (fi.fc.byte pc) = on at *
    have hV := vt_hdF_fmt F[2]! nm (BitVec.ofNat 64 pc) (opPtrs.getD (fi.fc.byte pc) 0)
      ⟨nm, .discard, pn, sn⟩ ⟨opPtrs.getD (fi.fc.byte pc) 0, .discard, pm, on⟩
      hnm rfl hpn hsn0 (vt_opPtrs_nz _ hop) rfl hpm hz
    have M := vt_fprintf (E := E) (Φ := Φ) (H := H) (pm := pm) (ra := ra1) (pe := pe)
      (fa := 0x4187c8#64) (fs := vtHdF)
      (args := [F[2]!, nm, BitVec.ofNat 64 pc, opPtrs.getD (fi.fc.byte pc) 0])
      (ss := [⟨nm, .discard, pn, sn⟩, ⟨opPtrs.getD (fi.fc.byte pc) 0, .discard, pm, on⟩])
      hcfg (by rw [hrip]) (by rw [r4]; bv_omega) (by rw [r4]; bv_omega) r7 r6 vt_hdF_ro
      vt_fs_ok.1.1 vt_fs_ok.1.2 (by dsimp only; omega)
      (fun R ⟨_, hR, _⟩ => vt_hdF_va (by rw [hR 2 (by omega) (by omega)]; exact r2)
        (by rw [hR 3 (by omega) (by omega)]; exact r1) (by rw [hR 4 (by omega) (by omega)]; exact r8)
        (by rw [hR 5 (by omega) (by omega)]; exact r9))
      hV
    rw [r4] at M
    iapply M $$ HC [] [Hs] [] HW S1
    · rw [ptsN_eq_bytes]; iexact Hpe
    · iapply slots_mv (by bv_omega) $$ Hs
    · iapply vt_strs2; iframe Hsn Hon
    iintro %f3 %hx ⟨Hs, -, HW⟩ S1
    obtain ⟨hcfg3, hrip3, h43, hk3⟩ := hx
    subst hra1
    have s4 : (f3 .GPR)[4]! = s := by rw [h43]; bv_omega
    have s3 : (f3 .GPR)[3]! = p := by rw [hk3 3 (by decide), rk 3 (by decide), q3]
    have sk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => by
      rw [hk3 i hi, rk i hi, qk i hi]
    clear hk3 rk hgpr
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc with Hde (v := deopts + 1)
    all_goals vc_side (try rw [s3])
    all_goals vc_side (try pside)
    xstep Hc
    have hk : Cfg f ∧ f .RIP = 0x405186#64 ∧ (f .GPR)[4]! = s ∧ (f .GPR)[3]! = p ∧
        gpr32 f 2 = deopts + 1 ∧ ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_, fun i hi => ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s4]
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s3]
      · simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
      · rw [hgpr, ← sk i hi]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    try simp only [← ptsN_eq_bytes]
    iapply K $$ %f %hk Hpc Hde [Hs S1] HW
    rw [← bytesOf_qword]; ihave S1 := ptsN_of_bytes $$ S1; ihave S1 := slots_of_ptsN $$ S1
    iapply (slots_split (a := s - 1576) (b := s - 8) 196 1 (by bv_omega)).2
    iframe S1; iapply slots_mv (by bv_omega) $$ Hs
  · have hk : Cfg f ∧ f .RIP = 0x405186#64 ∧ (f .GPR)[4]! = s ∧ (f .GPR)[3]! = p ∧
        gpr32 f 2 = deopts + 1 ∧ ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      rw [hF]; exact ⟨hcfg, hrip, q4, q3, q2, qk⟩
    try simp only [← ptsN_eq_bytes]
    iapply K $$ %f %hk Hpc Hde Hs HW

set_option maxHeartbeats 16000000 in
/-- **`handle_deopt(fr)`** (`0x405170`), called with the `struct Frame` `fr` of `p` at `pc`. -/
theorem vb_hdeopt {E : CoPset} {Φ : Byte → IP} {ra : Addr} {f : Regs} {pm : Perm}
    {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo} {fr : Addr} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405170#64) (h7 : (f .GPR)[7]! = fr)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1592 ≤ (f .GPR)[4]!.toNat)
    (hpc : pc < fi.fc.len) (hpc' : pc < 2 ^ 31) (hop : fi.fc.byte pc < 45) :
    ⊢ codeAt 0x405170#64 vbHdCode -∗ □ vmRo Ee ob -∗ □ rtCtx pm -∗ □ objAt p (.fn fi) -∗
      ptsN fr (.own 1) rwPerm 8 p -∗ ptsN (fr + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) -∗
      slots ((f .GPR)[4]! - 1584) 198 -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra (.own 1) rwPerm (f .GPR) (fun _ => iprop(ptsN fr (.own 1) rwPerm 8 p ∗
        ptsN (fr + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) ∗
        slots ((f .GPR)[4]! - 1584) 198 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Hc #HRo #HC #Ho Hf Hpc Hs HW Hra K
  ihave #O12 := vb_ro_b 12 (by decide) $$ HRo
  ihave #O12 := cell_ptsN1 $$ O12
  ihave ⟨%o8, #O8⟩ := vb_ro_w4 8 (by decide) $$ HRo
  ihave ⟨Hb, HW⟩ := rtWorld_fnX $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  ihave ⟨Hs, S0⟩ := (slots_split (a := sp - 1584) (b := sp - 8) 197 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%s0, S0⟩, -⟩ := slots_succ.1 $$ S0
  ihave H88 := (word8_split (p + 88#64)).2 $$ [Hca Hlo]
  · isplitl [Hca]; · iexists calls; iexact Hca
    iexists loops; iapply ptsN_mv (by bv_omega) $$ Hlo
  icases H88 with ⟨%cl, H88⟩
  rw [ptsN_eq_bytes 8 (sp - 8) s0, ptsN_eq_bytes 8 fr p]
  xstep Hc with S0 writes (bytesOf 8 Gr[3]!)
  all_goals vc_side (try rw [hsp])
  all_goals vc_side (try pside)
  have r7 : (f .GPR)[7]! = fr := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  xstep Hc with Hf (v := p)
  all_goals vc_side (try rw [h7])
  all_goals vc_side (try pside)
  have r3 : (f .GPR)[3]! = p := by rw [hgpr]; exact vector_set!_getElem!_self _ _ _ (by decide)
  have r4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  have r7' : (f .GPR)[7]! = fr := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have rk : ∀ i, i ≠ 3 → i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h3 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  have M := vb_hd_tr (E := E) (Φ := Φ) (pm := pm) (H := fnBody p fi) (b := ob.getD 12 0)
    (deopts := deopts) hcfg hrip r3 r7' (by rw [r4]; bv_omega) (by rw [r4]; bv_omega) hpc hpc' hop
  rw [r4, show sp - 8 - 1576 = sp - 1584 by bv_omega] at M
  unfold fnBody at M
  iapply M $$ Hc HC Ho O12 Hpc Hde Hs HW
  iintro %f %⟨hcfg, hrip, h42, h32, e2, hk2⟩ Hpc Hde Hs HW
  clear M
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3; rw [hk2 i hi, rk i h3 (by simp [calleeSaved] at hi; omega)]
  clear hk2 rk
  generalize hF : f .GPR = F at *
  rw [ptsN_eq_bytes 1 (&opt#64 + 12#64), ptsN_eq_bytes 4 (&opt#64 + BitVec.ofNat 64 8),
    ptsN_eq_bytes 4 (p + 96#64), ptsN_eq_bytes 8 (p + 104#64), ptsN_eq_bytes 8 (p + 88#64),
    ptsN_eq_bytes 1 (p + 112#64)]
  xstep Hc with O8 (v := o8)
  all_goals vc_side (try pside)
  xstep Hc with Hj writes (bytesOf 8 0#64)
  all_goals vc_side (try rw [h32])
  all_goals vc_side (try pside)
  xstep Hc with H88 writes (bytesOf 8 0#64)
  all_goals vc_side (try rw [h32])
  all_goals vc_side (try pside)
  xstep Hc
  split at hrip
  rotate_left
  focus
    xstep Hc with O12 (v := ob.getD 12 0)
    all_goals vc_side (try pside)
    xstep Hc with Hn writes (bytesOf 1 1#8)
    all_goals vc_side (try rw [h32])
    all_goals vc_side (try pside)
    xstep Hc
    split at hrip
    · ihave ⟨%pe, #Hpe, HW⟩ := wX_errP $$ HW
      ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hsn0, hsnl⟩, #Hnm, #Hsn⟩ := vt_objAt_name $$ Ho
      rw [ptsN_eq_bytes 8 (p + 8#64), ptsN_eq_bytes 8 &stderr#64]
      xstep Hc with Hnm (v := nm)
      all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h32]))
      all_goals vc_side (try pside)
      xstep Hc with Hpe (v := pe)
      all_goals vc_side (try pside)
      xstep Hc
      xstep Hc
      xstep Hc with S0 (v := Gr[3]!)
      all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h42]))
      all_goals vc_side (try pside)
      xstep Hc
      have t4 : (f .GPR)[4]! = sp := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]
        bv_omega
      have tt : (f .GPR)[7]! = pe ∧ (f .GPR)[6]! = 0x418331#64 ∧ (f .GPR)[2]! = nm := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [hgpr] <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      obtain ⟨t7, t6, t2⟩ := tt
      have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
        intro i hi; rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          rw [qk _ (by decide) (by decide)]
      ihave %hpm := rtCtx_pm $$ HC
      have hV := vt_guF_fmt nm ⟨nm, .discard, pn, sn⟩ hnm rfl hpn hsn0
      have M := vt_fprintf (E := E) (Φ := Φ) (H := fnBody p fi) (pm := pm) (ra := ra) (pe := pe)
        (fa := 0x418331#64) (fs := vtGuF) (args := [nm]) (ss := [⟨nm, .discard, pn, sn⟩])
        hcfg (by rw [hrip]) (by rw [t4]; exact hal) (by rw [t4]; omega) t7 t6 vt_guF_ro
        vt_fs_ok.2.1.1 vt_fs_ok.2.1.2 (by dsimp only; omega)
        (fun R ⟨_, hR, _⟩ => vt_guF_va (by rw [hR 2 (by omega) (by omega)]; exact t2)) hV
      rw [t4] at M
      unfold fnBody at M
      try simp only [← ptsN_eq_bytes]
      ihave S0 := slots_of_ptsN $$ S0
      ihave ⟨Hs0, Hs⟩ := (slots_split (a := sp - 1584) (b := sp - 1568) 2 195 (by bv_omega)).1 $$ Hs
      iapply M $$ HC [] [Hs S0] [] HW Hra
      · iexact Hpe
      · iapply slots_cat (a := sp - 1568) (b := sp - 8) 195 1 (by bv_omega) $$ Hs S0
      · iapply vt_strs1 $$ Hsn
      iintro %f3 %hx ⟨Hs, -, HW⟩ Hra
      iapply K $$ %f3 %(hx.mono tk) [Hf Hpc Hs0 Hs HW Hfb H88 Hde Hj Hn] Hra
      simp only []
      iframe Hf Hpc
      isplitl [Hs0 Hs]
      · iapply (slots_split (a := sp - 1584) (b := sp - 1568) 2 196 (by bv_omega)).2
        iframe
      iapply wX_close $$ HW
      ihave H88 := (word8_split (p + 88#64)).1 $$ [H88]
      · iexists _; iexact H88
      icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
      iexists fb, ca, lo, _, 0, _
      iframe Hfb Hca Hde Hj Hn
      isplitr; · ipureintro; exact hfb
      isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
      isplitr; · unfold jitOk; ileft; ipureintro; rfl
      iexact Hcs
  all_goals
    xstep Hc with S0 (v := Gr[3]!)
    all_goals vc_side (try rw [h42])
    all_goals vc_side (try pside)
    have q48 : F[4]! + 8 = sp := by rw [h42]; bv_omega
    xstep Hc with Hra (v := ra)
    all_goals try rw [q48]
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, q48]
      · rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          rw [qk _ (by decide) (by decide)]
    try simp only [← ptsN_eq_bytes]
    ihave S0 := slots_of_ptsN $$ S0
    ihave H88 := (word8_split (p + 88#64)).1 $$ [H88]
    · iexists _; iexact H88
    icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
    iapply K $$ %f %hret [Hf Hpc Hs S0 HW Hfb Hca Hlo Hde Hj Hn] Hra
    simp only []
    iframe Hf Hpc
    isplitl [Hs S0]
    · iapply slots_cat (a := sp - 1584) (b := sp - 8) 197 1 (by bv_omega) $$ Hs S0
    iapply wX_close $$ HW
    iexists fb, ca, lo, _, 0, _
    iframe Hfb Hca Hde Hj Hn
    isplitr; · ipureintro; exact hfb
    isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
    isplitr; · unfold jitOk; ileft; ipureintro; rfl
    iexact Hcs

end

end SafeJIT.X86.Sep
