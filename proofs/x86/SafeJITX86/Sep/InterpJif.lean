/-
The interpreter's conditional jumps `JMP_IF_FALSE`, `JMP_IF_TRUE` (`0x4056b8`): record the
operand's type in the feedback array, test it with `rt_truthy`, and jump or advance.
-/
import SafeJITX86.Sep.InterpOps
import SafeJITX86.Sep.Intf.Value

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

/-- The mutable part of a live function. -/
theorem rtWorld_fn {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnBody p fi ∗ (fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hb
  iintro Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iexists os; iframe

/-- Access to the feedback byte at `pc` of a live function. -/
theorem rtWorld_fb {p : Addr} {fi : FnInfo} {pc : Nat} (hpc : pc < fi.fc.len) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ b : Byte, (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b⟩ ∗
      (∀ b', (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b'⟩ -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, #Hjo, Hn, #Hcs⟩
  ihave ⟨Hx, Hw⟩ := bytesQ_write fb pc fi.fbP (by omega) $$ Hfb
  iexists fb.getD pc 0
  iframe Hx
  iintro %b' Hx
  ihave Hfb := Hw $$ %b' Hx
  iapply Hcl
  iexists fb.set pc b', calls, loops, deopts, j, nj
  iframe; isplitr; · ipureintro; simp [hfb]
  isplitr; · iexact Hjo
  iexact Hcs

end

variable [SafeJIT.Holds rt_truthy_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_jif {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {op : Nat} (hop' : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi op := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, hrip⟩ Hs
  replace hrip : f .RIP = 0x4056b8#64 := by rw [hrip]; rcases hop' with rfl | rfl <;> rfl
  have hsz : opSize op = 3 := by rcases hop' with rfl | rfl <;> rfl
  have he : fi.fc.effect pc = (1, 0) := by
    unfold FnCode.effect
    rcases hop' with rfl | rfl <;> simp [hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
      Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN]
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.fx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have htgt := hw.2.2.2.2.2.2.2.2.2.1 (by rw [hop]; rcases hop' with rfl | rfl <;> simp)
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1 (by
    rw [hop]; rcases hop' with rfl | rfl <;> simp [Op.JMP, Op.RETURN, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE])
  simp only [he, hop, hsz] at hlen hpop htgt hnext
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hsm hpop htgt hnext hd
  rw [← List.append_assoc]
  ihave ⟨Hv, Hx, #Hok⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  unfold vbFr vbSaved
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  ihave ⟨⟨%w, Hw⟩, H60⟩ := slots_succ.1 $$ H68
  rw [ptsN_eq_bytes 8 (A.a + _) v, ptsN_eq_bytes 8 (A.S - 104) w, ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
  have hal := hfx.fx.al
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hx (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hw writes (bytesOf 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))))
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try rw [show A.S - 120 + 16#64 = A.S - 104 by bv_omega])
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hfb : pc < fi.fc.len := hpc
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb (HG := HG1) hfb $$ Ho HW
  ihave Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  have hW16 : 16 ≤ vcW A.nj A.d := by unfold vcW vcF; omega
  have hsl := hfx.sl
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := vcW A.nj A.d - 16 + 1) rfl (by omega) $$ Hst
  ihave ⟨Hst, Hr⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (b := A.S - 128)
    (vcW A.nj A.d - 16) 1 (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  split at hrip
  rotate_left
  focus
    xstep Hc
    xstep Hc
    xstep Hc
    split at hrip
    rotate_left
    focus
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
  all_goals
    have g : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h2 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have g7 : (f .GPR)[7]! = v := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    clear hgpr
    generalize hF : f .GPR = F at *
    xstep Hc with Hf (v := fi.fbP)
    all_goals vc_side (try (rw [g 4 (by decide) (by decide) (by decide), h4,
      show A.S - 120 + 8#64 = A.S - 112 by bv_omega]))
    all_goals vc_side (try pside)
    have g4 := g 4 (by decide) (by decide) (by decide)
    have g5 := g 5 (by decide) (by decide) (by decide)
    have eb : fi.fbP + F[5]! = fi.fbP + BitVec.ofNat 64 pc := by rw [g5, h5]
    xstep Hc with Hb writes (bytesOf 1 (b ||| BitVec.setWidth 8 F[0]!)) (v := b)
    all_goals vc_side (try rw [eb])
    all_goals vc_side (try pside)
    obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405710#64 := ⟨_, rfl⟩
    have hs8 : F[4]! - 8 = A.S - 128 := by rw [g4, h4]; bv_omega
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals vc_side (try rw [hs8])
    all_goals vc_side (try (subst hra1; pside))
    ihave HW := Hbc $$ %(b ||| BitVec.setWidth 8 F[0]!) [Hb]
    · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = A.S - 128 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have gg : ∀ i, i ≠ 1 → i ≠ 4 → (f .GPR)[i]! = F[i]! := by
      intro i h1 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c : (f .GPR)[7]! = v := (gg 7 (by decide) (by decide)).trans g7
    have M := rt_truthy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
      (pm := A.pm) hcfg hrip rfl
    rw [h4c, h7c] at M
    iapply M $$ HC Hok HW Hr
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hb, HW⟩ Hr
    subst hra1
    have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
      rw [hk3 i hi, gg i hi'.2.1 hi'.2.2.2.1, g i hi'.1 hi'.2.2.1 hi'.2.2.2.2]
    have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
    have q3 : (f3 .GPR)[3]! = BitVec.ofNat 64 op := (k3 3 (by decide)).trans h3
    have q5 : (f3 .GPR)[5]! = BitVec.ofNat 64 pc := (k3 5 (by decide)).trans h5
    have q13 := (k3 13 (by decide)).trans h13
    have q14 := (k3 14 (by decide)).trans h14
    have q15 := (k3 15 (by decide)).trans h15
    clear hk3 k3 gg g g7 hgpr h4c hs8 eb M
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc
    xstep Hc with Hw (v := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]))
    all_goals vc_side (try rw [show A.S - 120 + 16#64 = A.S - 104 by bv_omega])
    all_goals vc_side (try pside)
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have r3 : (f3 .GPR)[3]! = BitVec.ofNat 64 op := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q3]
    have r4 : (f3 .GPR)[4]! = A.S - 120 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]
    have r5 : (f3 .GPR)[5]! = BitVec.ofNat 64 pc := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q5]
    have r12 : (f3 .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have r13 : (f3 .GPR)[13]! = BitVec.ofNat 64 pc := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q13]
    have r14 : (f3 .GPR)[14]! = fi.codeP := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q14]
    have r15 : (f3 .GPR)[15]! = p := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q15]
    clear hgpr q3 q4 q5 q13 q14 q15
    try simp only [bytesAt]
    rw [← ptsN_eq_bytes 8 (A.S - 104), ← ptsN_eq_bytes 8 (A.a + _) v, ← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
    ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4216592#64) ⊢ slots (A.S - 128) 1 by
      rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
    ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (b := A.S - 128)
      (vcW A.nj A.d - 16) 1 (by bv_omega) $$ Hst Hr
    ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
      (k := vcW A.nj A.d - 16 + 1) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
    ihave H68 := (slots_succ (a := A.S - 104) (k := 1)).2 $$ [Hw H60]
    · iframe H60; iexists _; iexact Hw
    ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
    ihave Hsl := (slots_succ (a := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (k := n)).2 $$ [Hx Hsl]
    · iframe Hsl; iexists v; iexact Hx
    have hR : VbRS A p fi f3 pc (ls.length + st.length) := ⟨hcfg, r4, r12, r13, r14, r15⟩
    split at hrip <;> split at hrip
    all_goals first
    | iapply vb_adv (op := op) (n := n + 1) hfx hR r3 (by rcases hop' with rfl | rfl <;> decide)
        (by have := hfx.fx.wf.2.1; rw [hsz]; omega) hrip $$ HX IH
      unfold vbResE vbRes
      rw [hsz]
      isplitr
      · ipureintro; exact ⟨hls, by simpa using hnext, by omega, by omega⟩
      iframe Hv Hsl
      unfold vbFr vbSaved vmWorld
      iframe
      isplitl []
      · iexact Ho
      · iexact Hcs
    | have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
        unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
        have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
      ihave #Hu := code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
      generalize hF4 : f3 .GPR = F4 at *
      have ec : F4[14]! + F4[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
        rw [r14, r5]; bv_omega
      xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
      all_goals vc_side (try rw [ec])
      all_goals vc_side (try pside)
      xstep Hc
      have hR' : VbRS A p fi f3 (fi.fc.u16 (pc + 1)) (ls.length + st.length) ∧ f3 .RIP = 0x405570#64 := by
        refine ⟨⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩, hrip⟩
        all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
          vector_set!_getElem!_self, r4, r12, r14, r15]
        bv_omega
      unfold vbLoop
      iapply IH $$ %HG1 %f3 %(fi.fc.u16 (pc + 1)) %ls %st %(n + 1) %hR'
      unfold vbResE vbRes
      isplitr
      · ipureintro; exact ⟨hls, by simpa using htgt, by omega, by omega⟩
      iframe Hv Hsl
      unfold vbFr vbSaved vmWorld
      iframe
      isplitl []
      · iexact Ho
      · iexact Hcs
