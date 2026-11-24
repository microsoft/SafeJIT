/-
The interpreter's `GET_LENGTH` (`0x405838`): record the operand's type in the feedback array
and call `rt_get_length`.
-/
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.Value

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

section
variable [HG : HeapGS]

/-- A value tagged as an object points to a live object. -/
theorem vb_valOk_obj {v : BitVec 64} (ht : v >>> 48 = 0xFFFC#64) :
    valOk v ⊢ ∃ k, objAt (v &&& ptrMask) k := by
  unfold valOk
  iintro H
  icases H with (%hn | %hs | ⟨%k, -, #Ho⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  iexists k; iexact Ho

end

variable [SafeJIT.Holds rt_get_length_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_get_length {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) : ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.GET_LENGTH := by
  iintro #HX #IH
  have hW2 : 220 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hS : 1720 ≤ A.S.toNat := by have := hfx.sl; omega
  have hal128 : (A.S - 128).toNat % 16 = 8 := by have := hfx.al; bv_omega
  have hsl128 : 1592 ≤ (A.S - 128).toNat := by bv_omega
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  replace hrip : f .RIP = 0x405838#64 := by rw [hrip]; rfl
  have he : fi.fc.effect pc = (1, 1) := by
    unfold FnCode.effect
    simp [hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
      Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL,
      Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.fx.wf hd
  have hpop := hw.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.JMP, Op.RETURN, Op.GET_LENGTH])
  simp only [he, hop, show opSize Op.GET_LENGTH = 1 from rfl] at hpop hnext
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hsm hpop hnext hd
  rw [← List.append_assoc]
  ihave ⟨Hv, Hx, #Hok⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  have hW : 198 + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  ihave ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩ := vbFr_call (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) hfx hW $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.a + _) v, ptsN_eq_bytes 8 (A.S - 112) fi.fbP, ptsN_eq_bytes 8 (A.S - 128) w8]
  have hal := hfx.fx.al
  have hsl := hfx.sl
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hx (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g0 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m2 : (f .GPR)[2]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hF0 : f .GPR = F0 at *
  have hfb : pc < fi.fc.len := hpc
  split at hrip
  rotate_left
  focus
    rename_i hne
    have ht : v >>> 48 = 0xFFFC#64 := by
      have : ¬ (v >>> (48#8 &&& 63#8) - 65532#64 == 0) = false := by
        intro h; apply hne; rw [h]; rfl
      simp only [beq_iff_eq, Bool.not_eq_false, decide_eq_true_eq] at this
      bv_decide
    ihave ⟨%k, #Hox⟩ := vb_valOk_obj (HG := HG1) ht $$ Hok
    xstep Hc
    xstep Hc
    have m2' : (f .GPR)[2]! = v &&& ptrMask := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [m2]; rfl
    have g1 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g0 i h0 h1 h2
    clear hgpr
    generalize hF1 : f .GPR = F1 at *
    ihave ⟨HH, Hwc⟩ := rtWorld_heap (HG := HG1) $$ HW
    ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hox
    ihave ⟨T, Tr⟩ := objView_ty $$ V
    rw [ptsN_eq_bytes 4 (v &&& ptrMask)]
    xstep Hc with T (v := k.code)
    all_goals vc_side (try rw [m2'])
    all_goals vc_side (try pside)
    xstep Hc
    xstep Hc
    ihave V := Tr $$ T
    ihave HH := Hret $$ V
    ihave HW := Hwc $$ HH
    have g2 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g1 i h0 h1 h2
    clear hgpr hF1 g1 m2' hF0 g0 m2
  all_goals try
    have g2 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by rw [hF0]; exact g0
    clear hF0 g0 m2
  all_goals
    ihave ⟨%b, Hb, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hfb $$ Ho HW
    ihave Hb := cell_ptsN1 $$ Hb
    rw [ptsN_eq_bytes 1]
    have g4 := g2 4 (by decide) (by decide) (by decide)
    have g5 := g2 5 (by decide) (by decide) (by decide)
    have g12 := g2 12 (by decide) (by decide) (by decide)
    generalize hF : f .GPR = F at *
    xstep Hc with Hf (v := fi.fbP)
    all_goals vc_side (try (rw [g4, h4, show A.S - 120 + 8#64 = A.S - 112 by bv_omega]))
    all_goals vc_side (try pside)
    have eb : fi.fbP + F[5]! = fi.fbP + BitVec.ofNat 64 pc := by rw [g5, h5]
    xstep Hc with Hb writes (bytesOf 1 (b ||| BitVec.setWidth 8 F[0]!)) (v := b)
    all_goals vc_side (try rw [eb])
    all_goals vc_side (try pside)
    have e1' : F[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
      rw [g12]; exact e1
    xstep Hc with Hx (v := v)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [e1']))
    all_goals vc_side (try rw [e1'])
    all_goals vc_side (try pside)
    obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x40587e#64 := ⟨_, rfl⟩
    have hs8 : F[4]! - 8 = A.S - 128 := by rw [g4, h4]; bv_omega
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hs8]))
    all_goals vc_side (try rw [hs8])
    all_goals vc_side (try (subst hra1; pside))
    ihave HW := Hbc $$ %(b ||| BitVec.setWidth 8 F[0]!) [Hb]
    · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = A.S - 128 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have gg : ∀ i, i ≠ 1 → i ≠ 4 → i ≠ 7 → (f .GPR)[i]! = F[i]! := by
      intro i h1 h4 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c : (f .GPR)[7]! = v := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have M := rt_get_length_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
      (pm := A.pm) hcfg hrip rfl (by rw [h4c]; exact hal128) (by rw [h4c]; exact hsl128)
    rw [h4c, h7c, show A.S - 128 - (1584 : BitVec 64) = A.S - 128 - BitVec.ofNat 64 (8 * 198) by bv_omega] at M
    iapply M $$ HC Hok Hk HW HΦ Hr
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨#Hr0, Hk, HW⟩ Hr
    subst hra1
    have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hk3 i hi, gg i hi'.2.1 hi'.2.2.2.1 hi'.2.2.2.2, g2 i hi'.1 hi'.2.1 hi'.2.2.1]
    have hR : VbRS A p fi f3 pc (ls.length + st.length + 1) := by
      refine ⟨hcfg3, ?_, ?_, (k3 13 (by decide)).trans h13, (k3 14 (by decide)).trans h14,
        (k3 15 (by decide)).trans h15⟩
      · rw [h43]; bv_omega
      · rw [k3 12 (by decide), h12]; simp only [Nat.add_assoc, Nat.zero_add]
    have q3 := (k3 3 (by decide)).trans h3
    clear k3 hk3 gg h4c h7c M
    generalize hr0 : (f3 .GPR)[0]! = r0 at *
    xstep Hc
    have q0 : (f3 .GPR)[0]! = r0 := by rw [hgpr]; exact hr0
    replace hR : VbRS A p fi f3 pc (ls.length + st.length + 1) :=
      ⟨hcfg, by rw [hgpr]; exact hR.r4, by rw [hgpr]; exact hR.r12, by rw [hgpr]; exact hR.r13,
        by rw [hgpr]; exact hR.r14, by rw [hgpr]; exact hR.r15⟩
    replace q3 : (f3 .GPR)[3]! = BitVec.ofNat 64 Op.GET_LENGTH := by rw [hgpr]; exact q3
    try simp only [bytesAt]
    rw [← ptsN_eq_bytes 8 (A.a + _) v, ← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
    ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4216958#64) ⊢ slots (A.S - 128) 1 by
      rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
    ihave Hfr := Hfc $$ Hf H96 Hk Hr HW HJ H104
    ihave Hx := (slots_succ (a := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (k := 0)).2 $$ [Hx]
    · isplitl [Hx]
      · iexists v; iexact Hx
      · iapply slots_zero
    ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
    have VP := vb_put (op := Op.GET_LENGTH) (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR q3 (by decide)
      (by have := hfx.fx.wf.2.1; have := hw.2.1; simp only [hop] at this; omega) hrip hls
      (by simpa [show opSize Op.GET_LENGTH = 1 from rfl] using hnext) (by simpa using hsm) (by omega)
    rw [q0] at VP
    iapply VP $$ HX IH Hr0 Hv Hx Hsl Hfr
