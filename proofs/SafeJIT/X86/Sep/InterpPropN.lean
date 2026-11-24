/-
The interpreter's `NEW_OBJECT` instruction (`vm_call_body.cold`, `0x40100d`, and `run_prop_op`,
`0x405222`): call `rt_new_object` and push the result.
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
variable [SafeJIT.Holds rt_new_object_spec.Stmt]

set_option maxRecDepth 100000

theorem vb_nob_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 42) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ fc.depthAt (pc + 1) = ((k + 1 : Nat) : Int) ∧ k + 1 ≤ fc.maxStack ∧
      pc + 1 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

set_option maxHeartbeats 16000000 in
theorem vb_new_object {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.NEW_OBJECT := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  replace hrip : f .RIP = 0x40100d#64 := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hnext, hd1, hlen⟩ := vb_nob_wf hop (wf_at hfx.fx.wf hd)
  have hlen' : fi.fc.len ≤ 65535 := hfx.fx.wf.2.1
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hcb : fi.fc.code.getD pc 0 = 42#8 := BitVec.eq_of_toNat_eq hop
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc0 := vb_cold_code $$ Ht
  ihave #Hc1 := vb_hd_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Hb := code_cell (HG := HG1) (i := pc) hpc $$ Ho
  ihave #Hb := cell_ptsN1 $$ Hb
  ihave #H32 := vb_objAt_code (HG := HG1) $$ Ho
  have hW : 16 + 20 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  ihave ⟨Hk, P0, P1, P2, P3, Hr, HW, HGl, Hfc⟩ :=
    vbFr_rpo (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) (k := 16) hfx hW $$ Hfr
  ihave ⟨HS, HIc, Hgc⟩ := vb_globalsInv_ic (HG := HG1) $$ HGl
  ihave ⟨#Hroot, HS⟩ := shapesInv_root $$ HS
  ihave HGl := Hgc $$ HS HIc
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fx.fits; omega⟩
  ihave ⟨⟨%wx, Hx⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ P0
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ P1
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ P2
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ P3
  ihave ⟨⟨%w4, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 160) w0, ptsN_eq_bytes 8 (A.S - 152) w1, ptsN_eq_bytes 8 (A.S - 144) w2,
    ptsN_eq_bytes 8 (A.S - 136) w3, ptsN_eq_bytes 8 (A.S - 128) w4,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) wx,
    ptsN_eq_bytes 8 (p + 32#64), ptsN_eq_bytes 1 (fi.codeP + _), hcb]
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
  xstep Hc1 with Hb (v := 42#8)
  all_goals vc_side (try rw [x2, eb])
  all_goals vc_side (try pside)
  xstep Hc1
  xstep Hc1
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  xstep Hc1
  xstep Hc1
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  xstep Hc1
  xstep Hc1
  simp (config := {decide := true}) only [↓reduceIte] at hrip
  have q4 : (f .GPR)[4]! = A.S - 152 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, e152]
  have q3 : (f .GPR)[3]! = F[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have qk : ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 6 → (f .GPR)[i]! = F[i]! := by
    intro i h0 h3 h4 h6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405227#64 := ⟨_, rfl⟩
  have e160 : F2[4]! - 8 = A.S - 160 := by rw [q4]; bv_omega
  xstep Hc1 with P0 writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [e160])
  all_goals vc_side (try (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 160 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e160]
  have gg : ∀ i, i ≠ 4 → (f .GPR)[i]! = F2[i]! := by
    intro i h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have M := rt_new_object_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) hcfg hrip rfl
  rw [h4c] at M
  ihave Hk := slots_mv (b := A.S - 160 - 128) (by bv_omega) $$ Hk
  iapply M $$ HC HΦ Hroot Hk HW P0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%q, %hq, #Hq, Hk, HW⟩ P0
  subst hra1
  try simp only []
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F2[i]! := by
    intro i hi
    have hi' : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gg i hi']
  have r3 : (f3 .GPR)[3]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [k3 3 (by decide), q3, g6, h12]
  have r4 : (f3 .GPR)[4]! = A.S - 152 := by rw [h43]; exact vb_off0 _
  have r13 := (k3 13 (by decide)).trans ((qk 13 (by decide) (by decide) (by decide) (by decide)).trans
    ((gk 13 (by decide) (by decide) (by decide) (by decide)).trans h13))
  have r14 := (k3 14 (by decide)).trans ((qk 14 (by decide) (by decide) (by decide) (by decide)).trans
    ((gk 14 (by decide) (by decide) (by decide) (by decide)).trans h14))
  have r15 := (k3 15 (by decide)).trans ((qk 15 (by decide) (by decide) (by decide) (by decide)).trans
    ((gk 15 (by decide) (by decide) (by decide) (by decide)).trans h15))
  clear k3 hk3 gg M
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc1
  xstep Hc1 with Hx writes (bytesOf 8 F3[0]!)
  all_goals vc_side (try rw [r3])
  all_goals vc_side (try rw [BitVec.add_zero])
  all_goals vc_side (try pside)
  have s4 : (f3 .GPR)[4]! = A.S - 152 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r4]
  have s5 : (f3 .GPR)[5]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, r3]
  have s0 : (f3 .GPR)[0]! = F3[0]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have s13 : (f3 .GPR)[13]! = F3[13]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have s14 : (f3 .GPR)[14]! = F3[14]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have s15 : (f3 .GPR)[15]! = F3[15]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [r13] at s13; rw [r14] at s14; rw [r15] at s15
  clear hgpr
  generalize hF4 : f3 .GPR = F4 at *
  xstep Hc1
  xstep Hc1
  have p1 : F4[4]! = A.S - 152 := s4
  have p2 : F4[4]! + 8#64 = A.S - 144 := by rw [s4]; exact vb_off1 _
  have p3 : F4[4]! + 8#64 + 8#64 = A.S - 136 := by rw [s4]; exact vb_off2 _
  have p4 : F4[4]! + 8#64 + 8#64 + 8#64 = A.S - 128 := by rw [s4]; exact vb_off3 _
  have p2' : F4[4]! + 8 = A.S - 144 := p2
  have p3' : F4[4]! + 8 + 8 = A.S - 136 := p3
  have p4' : F4[4]! + 8 + 8 + 8 = A.S - 128 := p4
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
  ihave Hv := vstk_push (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hx]
  · iframe Hv Hx; rw [hq]; iapply objAt_valOk $$ Hq
  ihave P0 := vb_slot_of_qword $$ P0
  ihave P1 := vb_slot_of_bytes $$ P1
  ihave P2 := vb_slot_of_bytes $$ P2
  ihave P3 := vb_slot_of_bytes $$ P3
  ihave Hr := vb_slot_of_bytes $$ Hr
  ihave Hk := slots_mv (b := A.S - 160 - BitVec.ofNat 64 (8 * 16)) (by bv_omega) $$ Hk
  ihave Hfr := Hfc $$ Hk P0 P1 P2 P3 Hr HW HGl
  have hR : VbRS A p fi f3 pc (ls.length + (st ++ [F3[0]!]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [s4]; exact vb_off4 _
    · rw [s5]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
    · exact s13
    · exact s14
    · exact s15
  have hR3 : (f3 .GPR)[3]! = BitVec.ofNat 64 Op.NEW_OBJECT := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [gk 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply vb_adv (op := Op.NEW_OBJECT) (n := n') hfx hR hR3
    (by decide) (by show pc + 1 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.NEW_OBJECT = 1 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil] at hsm hm hd ⊢
    exact ⟨hls, hnext, hd1, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end SafeJIT.X86.Sep
