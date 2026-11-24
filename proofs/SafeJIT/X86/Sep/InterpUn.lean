/-
The interpreter's unary operators (`0x405640`, ops 27..32): call `rt_unop`, then record the
operand's type in the feedback array.
-/
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.UnOp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds rt_unop_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_unop {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {op : Nat} (hop' : 27 ≤ op ∧ op ≤ 32) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi op := by
  iintro #HX #IH
  have hcases : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  have hW2 : uoWx A.nj + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hS : 8 * (uoWx A.nj + 16) ≤ A.S.toNat := by have := hfx.sl; omega
  have hal128 : (A.S - 128).toNat % 16 = 8 := by have := hfx.al; bv_omega
  have hsl128 : 8 * uoWx A.nj ≤ (A.S - 128).toNat := by bv_omega
  have hE : vbEntry op = 0x405640#64 := by
    unfold vbEntry; rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  rw [hE] at hrip
  have he : fi.fc.effect pc = (1, 1) := by
    unfold FnCode.effect
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL,
      Op.SET_GLOBAL, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE,
      Op.JMP, Op.CALL, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
  have hsz : opSize op = 1 := by rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hfb : pc < fi.fc.len := hpc
  have hw := wf_at hfx.fx.wf hd
  have hpop := hw.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1 (by
    rw [hop]; obtain ⟨h1, h2⟩ := hop'; simp only [Op.JMP, Op.RETURN]; omega)
  simp only [he, hop, hsz] at hpop hnext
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
  ihave ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩ :=
    vbFr_call (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) hfx hW2 $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  ihave ⟨⟨%w104, H104⟩, -⟩ := slots_succ.1 $$ H104
  rw [ptsN_eq_bytes 8 (A.a + _) v, ptsN_eq_bytes 8 (A.S - 112) fi.fbP, ptsN_eq_bytes 8 (A.S - 128) w8,
    ptsN_eq_bytes 8 (A.S - 104) w104]
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hx (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  have g1 : ∀ i, i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m6 : (f .GPR)[6]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hF : f .GPR = F at *
  have g4 := g1 4 (by decide) (by decide)
  xstep Hc with H104 writes (bytesOf 8 v)
  all_goals vc_side (try rw [g4, h4, show A.S - 120 + 16#64 = A.S - 104 by bv_omega])
  all_goals vc_side (try rw [m6])
  all_goals vc_side (try pside)
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405651#64 := ⟨_, rfl⟩
  have hs8 : F[4]! - 8 = A.S - 128 := by rw [g4, h4]; bv_omega
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [hs8])
  all_goals vc_side (try (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have gg : ∀ i, i ≠ 4 → (f .GPR)[i]! = F[i]! := by
    intro i h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h6c : (f .GPR)[6]! = v := (gg 6 (by decide)).trans m6
  have M := rt_unop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (nj := A.nj) hcfg hrip rfl (by rw [h4c]; exact hal128) (by rw [h4c]; exact hsl128)
  rw [h4c, h6c] at M
  iapply M $$ HC HΦ Hok Hk HW HJ Hr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨#Hr0, %-, Hk, HW, HJ⟩ Hr
  subst hra1
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gg i hi'.1, g1 i hi'.2.1 hi'.2.2]
  have q3 := (k3 3 (by decide)).trans h3
  have q5 := (k3 5 (by decide)).trans h5
  have q12 := (k3 12 (by decide)).trans h12
  have q13 := (k3 13 (by decide)).trans h13
  have q14 := (k3 14 (by decide)).trans h14
  have q15 := (k3 15 (by decide)).trans h15
  have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  clear k3 hk3 gg h4c h6c M g1 hgpr hF hs8 m6 g4
  generalize hr0 : (f3 .GPR)[0]! = r0 at *
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc with H104 (v := v)
  all_goals vc_side (try rw [q4, show A.S - 120 + 16#64 = A.S - 104 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have gA : ∀ i, i ≠ 1 → i ≠ 6 → (f3 .GPR)[i]! = F3[i]! := by
    intro i h1 h6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF4 : f3 .GPR = F4 at *
  split at hrip
  all_goals first
    | (have _ : f3 .RIP = 0x40566a#64 := hrip; xstep Hc; xstep Hc; xstep Hc; split at hrip)
    | (have _ : f3 .RIP = 0x405b90#64 := hrip; xstep Hc; xstep Hc; split at hrip)
  all_goals first
    | (have _ : f3 .RIP = 0x405691#64 := hrip)
    | (have _ : f3 .RIP = 0x405678#64 := hrip; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc)
    | (have _ : f3 .RIP = 0x405d6b#64 := hrip; xstep Hc; xstep Hc)
    | (have _ : f3 .RIP = 0x405b99#64 := hrip; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc)
  all_goals
    have gB : ∀ i, i ≠ 2 → (f3 .GPR)[i]! = F4[i]! := by
      intro i h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    clear hgpr
    generalize hF5 : f3 .GPR = F at *
    have gC : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → F[i]! = F3[i]! := fun i h1 h2 h6 => (gB i h2).trans (gA i h1 h6)
    clear gB gA
    ihave ⟨%b, Hb, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hfb $$ Ho HW
    ihave Hb := cell_ptsN1 $$ Hb
    rw [ptsN_eq_bytes 1]
    have g4 : F[4]! = A.S - 120 := (gC 4 (by decide) (by decide) (by decide)).trans q4
    have g5 : F[5]! = BitVec.ofNat 64 pc := (gC 5 (by decide) (by decide) (by decide)).trans q5
    xstep Hc with Hf (v := fi.fbP)
    all_goals vc_side (try rw [g4, show A.S - 120 + 8#64 = A.S - 112 by bv_omega])
    all_goals vc_side (try pside)
    have eb : fi.fbP + F[5]! = fi.fbP + BitVec.ofNat 64 pc := by rw [g5]
    xstep Hc with Hb writes (bytesOf 1 (b ||| BitVec.setWidth 8 F[2]!)) (v := b)
    all_goals vc_side (try rw [eb])
    all_goals vc_side (try pside)
    ihave HW := Hbc $$ %(b ||| BitVec.setWidth 8 F[2]!) [Hb]
    · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
    have gD : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → (f3 .GPR)[i]! = F3[i]! := by
      intro i h1 h2 h6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      exact gC i h1 h2 h6
    have hR : VbRS A p fi f3 pc (ls.length + st.length + 1) := by
      refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
      · rw [gD 4 (by decide) (by decide) (by decide), q4]
      · rw [gD 12 (by decide) (by decide) (by decide), q12]; simp only [Nat.add_assoc, Nat.zero_add]
      · rw [gD 13 (by decide) (by decide) (by decide), q13]
      · rw [gD 14 (by decide) (by decide) (by decide), q14]
      · rw [gD 15 (by decide) (by decide) (by decide), q15]
    have q3' : (f3 .GPR)[3]! = BitVec.ofNat 64 op := (gD 3 (by decide) (by decide) (by decide)).trans q3
    have q0 : (f3 .GPR)[0]! = r0 := (gD 0 (by decide) (by decide) (by decide)).trans hr0
    try simp only [bytesAt]
    rw [← ptsN_eq_bytes 8 (A.a + _) v, ← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
    ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4216401#64) ⊢ slots (A.S - 128) 1 by
      rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
    ihave H104 := (show bytesQ (A.S - 104) (.own 1) rwPerm (bytesOf 8 v) ⊢ slots (A.S - 104) 1 by
      iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ H104
    ihave Hfr := Hfc $$ Hf H96 Hk Hr HW HJ H104
    ihave Hx := (slots_succ (a := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (k := 0)).2 $$ [Hx]
    · isplitl [Hx]
      · iexists v; iexact Hx
      · iapply slots_zero
    ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
    have VP := vb_put (op := op) (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR q3' (by omega)
      (by have := hfx.fx.wf.2.1; have := hw.2.1; simp only [hop, hsz] at this; rw [hsz]; omega) hrip hls
      (by simpa [hsz] using hnext) (by simpa using hsm) (by omega)
    rw [q0] at VP
    iapply VP $$ HX IH Hr0 Hv Hx Hsl Hfr

end SafeJIT.X86.Sep
