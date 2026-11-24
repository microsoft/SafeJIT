/-
The interpreter's `SET_PROP k` instruction (`vm_call_body.cold`, `0x40100d`, and `run_prop_op`,
`0x40524e`): call `rt_set_prop` with the function's `k`-th inline cache.
-/
import SafeJIT.X86.Sep.InterpPropA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds rt_set_prop_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 16000000 in
theorem vb_set_prop {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.SET_PROP := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  replace hrip : f .RIP = 0x40100d#64 := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, h2le, hnext, hlen⟩ := sp_wf hop (wf_at hfx.fx.wf hd)
  have hlen' : fi.fc.len ≤ 65535 := hfx.fx.wf.2.1
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hcb : fi.fc.code.getD pc 0 = 44#8 := BitVec.eq_of_toNat_eq hop
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc0 := vb_cold_code $$ Ht
  ihave #Hc1 := vb_hd_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Hb := code_cell (HG := HG1) (i := pc) hpc $$ Ho
  ihave #Hb := cell_ptsN1 $$ Hb
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave #H32 := vb_objAt_code (HG := HG1) $$ Ho
  ihave ⟨%hic, #H120, #Hns⟩ := objAt_ics (HG := HG1) $$ Ho
  obtain ⟨hic16, hicA, hicB⟩ := hic
  have hk := hicB pc (by rw [hd]; omega) (Or.inr hop)
  have hk16 : fi.fc.u16 (pc + 1) < 2 ^ 16 := by omega
  ihave #Hpn := BigSepL.bigSepL_lookup (List.getElem?_eq_getElem hk) $$ Hns
  obtain ⟨s, vo, vw, rfl⟩ := pop2 h2le
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hd hm hsm hpc hnext h2le
  rw [show ls ++ (s ++ [vo, vw]) = ls ++ s ++ [vo] ++ [vw] by simp]
  ihave ⟨Hv, Hy, #Hvw⟩ := vstk_pop (HG := HG1) (a := A.a) (vs := ls ++ s ++ [vo])
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Hx, #Hvo⟩ := vstk_pop (HG := HG1) (a := A.a) (vs := ls ++ s)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp) $$ Hv
  have hW : 204 + 20 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  ihave ⟨Hk, P0, P1, P2, P3, Hr, HW, HGl, Hfc⟩ :=
    vbFr_rpo (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) (k := 204) hfx hW $$ Hfr
  ihave ⟨HS, HIc, Hgc⟩ := vb_globalsInv_ic (HG := HG1) $$ HGl
  imod vb_ic_lend (HG := HG1) hk $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ P0
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ P1
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ P2
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ P3
  ihave ⟨⟨%w4, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 160) w0, ptsN_eq_bytes 8 (A.S - 152) w1, ptsN_eq_bytes 8 (A.S - 144) w2,
    ptsN_eq_bytes 8 (A.S - 136) w3, ptsN_eq_bytes 8 (A.S - 128) w4,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) vo,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + s.length + 1))) vw,
    ptsN_eq_bytes 8 (p + 32#64), ptsN_eq_bytes 8 (p + 120#64), ptsN_eq_bytes 1 (fi.codeP + _), hcb]
  have hal := hfx.al
  have hS : 8 * 400 ≤ A.S.toNat := by have := hfx.sl; unfold vcW vcR at this; omega
  generalize hG : f .GPR = Gr at *
  xstep Hc0
  have e13 : gpr32 f 13 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc0
  xstep Hc0
  have e128 : Gr[4]! - 8 = A.S - 128 := by rw [h4]; bv_omega
  obtain ⟨ra0, hra0⟩ : ∃ r : BitVec 64, r = 0x40101b#64 := ⟨_, rfl⟩
  xstep Hc0 with Hr writes (bytesOf 8 ra0)
  all_goals vc_side (try rw [e128])
  all_goals vc_side (try (subst hra0; pside))
  have g4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e128]
  have g6 : (f .GPR)[6]! = Gr[12]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have g7 : (f .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h15]
  have g2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e13]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have gk : ∀ i, i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h2 h4 h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F at *
  have e136 : F[4]! - 8 = A.S - 136 := by rw [g4]; bv_omega
  have e144 : F[4]! - 8 - 8 = A.S - 144 := by rw [g4]; bv_omega
  have e152 : F[4]! - 8 - 8 - 8 = A.S - 152 := by rw [g4]; bv_omega
  have e32 : F[7]! + 32#64 = p + 32#64 := by rw [g7]
  xstep Hc1 with P3 writes (bytesOf 8 F[5]!)
  all_goals vc_side (try rw [e136])
  all_goals vc_side (try pside)
  have x2 : gpr32 f 2 = (BitVec.ofNat 64 pc).setWidth 32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g2]
  have eb : BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) + fi.codeP = fi.codeP + BitVec.ofNat 64 pc := by
    rw [vb_sx32 (show pc < 2 ^ 31 by omega), BitVec.add_comm]
  xstep Hc1
  xstep Hc1 with P2 writes (bytesOf 8 F[3]!)
  all_goals vc_side (try rw [e144])
  all_goals vc_side (try pside)
  xstep Hc1
  xstep Hc1 with P1 writes (bytesOf 8 F[1]!)
  all_goals vc_side (try rw [e152])
  all_goals vc_side (try pside)
  xstep Hc1 with H32 (v := fi.codeP)
  all_goals vc_side (try rw [e32])
  all_goals vc_side (try pside)
  xstep Hc1 with Hb (v := 44#8)
  all_goals vc_side (try rw [x2, eb])
  all_goals vc_side (try pside)
  xstep Hc1
  xstep Hc1
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  xstep Hc1
  xstep Hc1
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  have eu : BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) + fi.codeP + 1#64 =
      fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [vb_sx32 (show pc < 2 ^ 31 by omega)]; bv_omega
  have e120 : F[7]! + 120#64 = p + 120#64 := by rw [g7]
  have ey1 : F[6]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length + 1)) := by
    rw [g6, h12]; bv_omega
  have ey2 : F[6]! - 8#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length + 1)) := by
    rw [g6, h12]; bv_omega
  have ex1 : F[6]! + 18446744073709551600#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [g6, h12]; bv_omega
  have ex2 : F[6]! - 16#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [g6, h12]; bv_omega
  xstep Hc1 with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [x2, eu])
  all_goals vc_side (try pside)
  xstep Hc1 with Hy (v := vw)
  all_goals vc_side (try rw [ey1])
  all_goals vc_side (try rw [ey2])
  all_goals vc_side (try pside)
  xstep Hc1
  xstep Hc1
  xstep Hc1 with H120 (v := fi.icsP)
  all_goals vc_side (try rw [e120])
  all_goals vc_side (try pside)
  xstep Hc1 with Hx (v := vo)
  all_goals vc_side (try rw [ex1])
  all_goals vc_side (try rw [ex2])
  all_goals vc_side (try pside)
  have q6 : (f .GPR)[6]! = vbIcAddr fi (fi.fc.u16 (pc + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    exact vb_ic_mul hk16 _
  have q7 : (f .GPR)[7]! = vo := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have q2 : (f .GPR)[2]! = vw := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have q4 : (f .GPR)[4]! = A.S - 152 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e152]
  have q3 : (f .GPR)[3]! = F[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have q5 : (f .GPR)[5]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, ey1]
  have qk : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = F[i]! := by
    intro i h0 h2 h3 h4 h5 h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x40526b#64 := ⟨_, rfl⟩
  have e160 : F2[4]! - 8 = A.S - 160 := by rw [q4]; bv_omega
  xstep Hc1 with P0 writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [e160])
  all_goals vc_side (try (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 160 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e160]
  have gg : ∀ i, i ≠ 4 → (f .GPR)[i]! = F2[i]! := by
    intro i h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have M := rt_set_prop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (n := fi.ics[fi.fc.u16 (pc + 1)]) hcfg hrip rfl (by rw [h4c]; bv_omega)
    (by rw [h4c]; bv_omega)
  rw [h4c, gg 7 (by decide), q7, gg 6 (by decide), q6, gg 2 (by decide), q2] at M
  ihave Hk := slots_mv (b := A.S - 160 - 1632) (by bv_omega) $$ Hk
  iapply M $$ HC Hvo Hvw Hpn Hi Hk HW HS HΦ P0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%h30, Hi, Hk, HW, HS⟩ P0
  subst hra1
  try simp only []
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F2[i]! := by
    intro i hi
    have hi' : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gg i hi']
  have r3 : (f3 .GPR)[3]! = F[6]! := (k3 3 (by decide)).trans q3
  have r5 := (k3 5 (by decide)).trans q5
  have r4 : (f3 .GPR)[4]! = A.S - 152 := by rw [h43]; exact vb_off0 _
  have r13 := (k3 13 (by decide)).trans ((qk 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ((gk 13 (by decide) (by decide) (by decide) (by decide)).trans h13))
  have r14 := (k3 14 (by decide)).trans ((qk 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ((gk 14 (by decide) (by decide) (by decide) (by decide)).trans h14))
  have r15 := (k3 15 (by decide)).trans ((qk 15 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ((gk 15 (by decide) (by decide) (by decide) (by decide)).trans h15))
  clear k3 hk3 gg M
  generalize hF3 : f3 .GPR = F3 at *
  have ez1 : F3[3]! + 18446744073709551600#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [r3, ex1]
  have ez2 : F3[3]! - 16#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [r3, ex2]
  xstep Hc1 with Hx writes (bytesOf 8 F3[0]!)
  all_goals vc_side (try rw [ez1])
  all_goals vc_side (try rw [ez2])
  all_goals vc_side (try pside)
  xstep Hc1
  xstep Hc1
  have p1 : F3[4]! = A.S - 152 := r4
  have p2 : F3[4]! + 8#64 = A.S - 144 := by rw [r4]; exact vb_off1 _
  have p3 : F3[4]! + 8#64 + 8#64 = A.S - 136 := by rw [r4]; exact vb_off2 _
  have p4 : F3[4]! + 8#64 + 8#64 + 8#64 = A.S - 128 := by rw [r4]; exact vb_off3 _
  have p2' : F3[4]! + 8 = A.S - 144 := p2
  have p3' : F3[4]! + 8 + 8 = A.S - 136 := p3
  have p4' : F3[4]! + 8 + 8 + 8 = A.S - 128 := p4
  xstep Hc1 with P1 (v := F[1]!)
  all_goals vc_side (try rw [p1])
  all_goals vc_side (try pside)
  xstep Hc1 with P2 (v := F[3]!)
  all_goals vc_side (try rw [p2])
  all_goals vc_side (try rw [p2'])
  all_goals vc_side (try pside)
  xstep Hc1 with P3 (v := F[5]!)
  all_goals vc_side (try rw [p3])
  all_goals vc_side (try rw [p3'])
  all_goals vc_side (try pside)
  xstep Hc1 with Hr (v := ra0)
  all_goals vc_side (try rw [p4])
  all_goals vc_side (try rw [p4'])
  all_goals vc_side (try pside)
  subst hra0
  xstep Hc0
  xstep Hc0
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hv := vstk_push (a := A.a) (vs := ls ++ s)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp) $$ [Hv Hx]
  · iframe Hv Hx; rw [h30]; iexact Hvw
  imod vb_ic_return hk $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
  ihave HGl := Hgc $$ HS HIc
  ihave P0 := vb_slot_of_qword $$ P0
  ihave P1 := vb_slot_of_bytes $$ P1
  ihave P2 := vb_slot_of_bytes $$ P2
  ihave P3 := vb_slot_of_bytes $$ P3
  ihave Hr := vb_slot_of_bytes $$ Hr
  ihave Hk := slots_mv (b := A.S - 160 - BitVec.ofNat 64 (8 * 204)) (by bv_omega) $$ Hk
  ihave Hfr := Hfc $$ Hk P0 P1 P2 P3 Hr HW HGl
  have hR : VbRS A p fi f3 pc (ls.length + (s ++ [F3[0]!]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [r4]; exact vb_off4 _
    · rw [r5]; simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc]
    · exact r13
    · exact r14
    · exact r15
  have hR3 : (f3 .GPR)[3]! = BitVec.ofNat 64 Op.SET_PROP := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [gk 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply vb_adv (op := Op.SET_PROP) (n := n + 1) hfx hR hR3
    (by decide) (by show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.SET_PROP = 3 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil] at hsm hm hd ⊢
    exact ⟨hls, by rw [hnext]; congr 1, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_succ.2
  isplitl [Hy]
  · ihave Hy := ptsN_of_bytes $$ Hy
    iexists _; iapply (ptsN_mv ?_) $$ Hy
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end SafeJIT.X86.Sep
