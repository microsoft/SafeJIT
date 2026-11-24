/-
The interpreter's binary operators (`0x405590`, ops 8..26): the common tails storing the
result (`0x405632`, `0x405c0c`) and the calls of `rt_binop` (`0x40562d`, `0x405c76`).
-/
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.Binop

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

/-- The registers inside a binary operator's handler, with `sl` values below the operands. -/
structure VbBR (A : VbAct) (p : Addr) (fi : FnInfo) (f : Regs) (pc op sl : Nat) : Prop where
  cfg : Cfg f
  r3 : (f .GPR)[3]! = BitVec.ofNat 64 op
  r4 : (f .GPR)[4]! = A.S - 0x78
  r5 : (f .GPR)[5]! = BitVec.ofNat 64 pc
  r12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (sl + 2))
  r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc
  r14 : (f .GPR)[14]! = fi.codeP
  r15 : (f .GPR)[15]! = p

theorem VbBR.mk' {A : VbAct} {p : Addr} {fi : FnInfo} {f g : Regs} {pc op sl : Nat}
    (h : VbBR A p fi f pc op sl) (hcfg : Cfg g)
    (hg : ∀ i, i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 → (g .GPR)[i]! = (f .GPR)[i]!) :
    VbBR A p fi g pc op sl :=
  ⟨hcfg, (hg 3 (by omega)).trans h.r3, (hg 4 (by omega)).trans h.r4, (hg 5 (by omega)).trans h.r5,
    (hg 12 (by omega)).trans h.r12, (hg 13 (by omega)).trans h.r13, (hg 14 (by omega)).trans h.r14,
    (hg 15 (by omega)).trans h.r15⟩

/-- The pure facts of a binary operator at `pc`, with the stack `st` below the operands. -/
structure VbBP (A : VbAct) (fi : FnInfo) (pc op : Nat) (ls st : List (BitVec 64)) (n : Nat) : Prop where
  hls : ls.length = fi.fc.nlocals
  hd : fi.fc.depthAt (pc + 1) = st.length + 1
  hsm : st.length + 1 ≤ fi.fc.maxStack
  hm : ls.length + st.length + 1 + (n + 1) = A.m
  hpc : pc + 1 ≤ 65535
  hfb : pc < fi.fc.len
  hop : op < 45
  hsz : opSize op = 1

section
variable [HG : HeapGS]

/-- The frame inside a binary operator's handler: the frame opened for a call of `rt_binop`,
with the saved operand pointer `w` at `S - 104`. -/
def vbBF (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) (w : Addr) :
    IP := iprop(
  □ objAt (HG := HG) p (.fn fi) ∗ ptsN (A.S - 112) (.own 1) rwPerm 8 fi.fbP ∗
  ptsN (A.S - 104) (.own 1) rwPerm 8 w ∗ slots (A.S - 96) 1 ∗
  slots (A.S - 128 - BitVec.ofNat 64 (8 * boWx A.nj)) (boWx A.nj) ∗ slots (A.S - 128) 1 ∗
  rtWorld (HG := HG) ∗ joinSt A.nj ∗
  (ptsN (A.S - 112) (.own 1) rwPerm 8 fi.fbP -∗ slots (A.S - 96) 1 -∗
    slots (A.S - 128 - BitVec.ofNat 64 (8 * boWx A.nj)) (boWx A.nj) -∗ slots (A.S - 128) 1 -∗
    rtWorld (HG := HG) -∗ joinSt A.nj -∗ slots (A.S - 104) 1 -∗ vbFr (HG := HG) HG0 E Φ A p fi))

end

set_option maxHeartbeats 8000000 in
/-- `0x405632`: store RAX over the first operand, pop the second and advance. -/
theorem vb_bput {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405632#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[0]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Hr0 Hv Ht Hsl Hfr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  unfold vbBF
  icases Hfr with ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩
  ihave ⟨⟨%w, Ht⟩, -⟩ := slots_succ.1 $$ Ht
  rw [ptsN_eq_bytes 8 (A.a + _) w, ptsN_eq_bytes 8 (A.S - 104)]
  have hal := hfx.fx.al
  generalize hR0 : (f .GPR)[0]! = r0 at *
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551600#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Ht writes (bytesOf 8 r0)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try (rw [hR0]; pside))
  all_goals vc_side (try pside)
  have g1 : ∀ i : Nat, (f .GPR)[i]! = Gr[i]! := by intro i; rw [hgpr]
  clear hgpr
  generalize hF : f .GPR = F at *
  have g4 : F[4]! + 16#64 = A.S - 104 := by rw [g1, h4]; bv_omega
  xstep Hc with H104 (v := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
  all_goals vc_side (try rw [g4])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave H104 := slots_of_ptsN $$ H104
  ihave Hfr := Hfc $$ Hf H96 Hk Hr HW HJ H104
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Hr0
  have hR : VbRS A p fi f pc (ls.length + (st ++ [r0]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g1]
    · exact h4
    · simp only [List.length_append, List.length_cons, List.length_nil]; rfl
    · exact h13
    · exact h14
    · exact h15
  have hsz := hp.hsz
  iapply vb_adv (op := op) (n := n + 1) hfx hR (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g1]; exact h3) hp.hop
    (by rw [hsz]; exact hp.hpc) hrip $$ HX IH
  unfold vbResE vbRes
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil, hsz]
    exact ⟨hp.hls, hp.hd, hp.hsm, by have := hp.hm; omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; rfl

set_option maxHeartbeats 8000000 in
/-- `0x405c0c`: record an int result in the feedback and store it. -/
theorem vb_bres {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c0c#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[0]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Hr0 Hv Ht Hsl Hfr
  have hr' := hr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  unfold vbBF
  icases Hfr with ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩
  ihave ⟨%b, Hb, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hp.hfb $$ Ho HW
  ihave Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1, ptsN_eq_bytes 8 (A.S - 112)]
  generalize hR0 : (f .GPR)[0]! = r0 at *
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hf (v := fi.fbP)
  all_goals vc_side (try rw [h4, show A.S - 120 + 8#64 = A.S - 112 by bv_omega])
  all_goals vc_side (try pside)
  have eb : (f .GPR)[6]! + (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have g1 : ∀ i : Nat, i ≠ 6 → (f .GPR)[i]! = Gr[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with Hb writes (bytesOf 1 (b ||| 1#8)) (v := b)
  all_goals vc_side (try rw [eb])
  all_goals vc_side (try pside)
  xstep Hc
  ihave HW := Hbc $$ %(b ||| 1#8) [Hb]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
  have hR : VbBR A p fi f pc op (ls.length + st.length) := by
    refine VbBR.mk' (f := f) ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hcfg (fun _ _ => rfl) <;> rw [hgpr]
    · exact (g1 3 (by decide)).trans h3
    · exact (g1 4 (by decide)).trans h4
    · exact (g1 5 (by decide)).trans h5
    · exact (g1 12 (by decide)).trans h12
    · exact (g1 13 (by decide)).trans h13
    · exact (g1 14 (by decide)).trans h14
    · exact (g1 15 (by decide)).trans h15
  have q0 : (f .GPR)[0]! = r0 := by rw [hgpr]; exact (g1 0 (by decide)).trans hR0
  have VP := vb_bput (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp hrip
  rw [q0] at VP
  iapply VP $$ HX IH Hr0 Hv Ht Hsl
  unfold vbBF
  iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc

set_option maxHeartbeats 8000000 in
/-- `0x40562d` / `0x405c76`: call `rt_binop` on RSI and RDX and store its result. -/
theorem vb_bcall {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x40562d#64 ∨ f .RIP = 0x405c76#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[6]! -∗
      □ valOk (HG := HG1) (f .GPR)[2]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hW2 : boWx A.nj + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hS : 8 * (boWx A.nj + 16) ≤ A.S.toNat := by have := hfx.sl; omega
  have hal128 : (A.S - 128).toNat % 16 = 8 := by have := hfx.al; bv_omega
  have hsl128 : 8 * boWx A.nj ≤ (A.S - 128).toNat := by bv_omega
  iintro #HX #IH #Ha #Hb Hv Ht Hsl Hfr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  unfold vbBF
  icases Hfr with ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  generalize hG : f .GPR = F at *
  have hs8 : F[4]! - 8 = A.S - 128 := by rw [h4]; bv_omega
  obtain ⟨c, hc⟩ : ∃ c : BitVec 64, f .RIP = c := ⟨_, rfl⟩
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = c + 5 := ⟨_, rfl⟩
  rcases hrip with hrip | hrip <;> rw [hrip] at hc <;> subst hc <;>
    simp only [show (4216365#64 : BitVec 64) + 5 = 4216370#64 from rfl,
      show (4217974#64 : BitVec 64) + 5 = 4217979#64 from rfl] at hra1
  all_goals
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals vc_side (try rw [hs8])
    all_goals vc_side (try (subst hra1; pside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = A.S - 128 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have gg : ∀ i : Nat, i ≠ 4 → (f .GPR)[i]! = F[i]! := by
      intro i h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h6c := gg 6 (by decide)
    have h2c := gg 2 (by decide)
    have M := rt_binop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
      (pm := A.pm) (nj := A.nj) hcfg hrip rfl (by rw [h4c]; exact hal128) (by rw [h4c]; exact hsl128)
    rw [h4c, h6c, h2c] at M
    iapply M $$ HC HΦ Ha Hb Hk HW HJ Hr
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨#Hr0, %-, Hk, HW, HJ⟩ Hr
    subst hra1
    have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F[i]! := by
      intro i hi
      have hi' : i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hk3 i hi, gg i hi']
    have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
    have hR : VbBR A p fi f3 pc op (ls.length + st.length) :=
      ⟨hcfg3, (k3 3 (by decide)).trans h3, q4, (k3 5 (by decide)).trans h5,
        (k3 12 (by decide)).trans h12, (k3 13 (by decide)).trans h13, (k3 14 (by decide)).trans h14,
        (k3 15 (by decide)).trans h15⟩
    clear k3 hk3 gg h4c h6c h2c M
  · have hrip' : f3 .RIP = 0x405632#64 := by rw [hrip3]
    ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4216370#64) ⊢ slots (A.S - 128) 1 by
      rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
    iapply vb_bput (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp hrip' $$ HX IH Hr0 Hv Ht Hsl
    unfold vbBF
    iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc
  · have hrip' : f3 .RIP = 0x405c7b#64 := by rw [hrip3]
    ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4217979#64) ⊢ slots (A.S - 128) 1 by
      rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
    generalize hr0 : (f3 .GPR)[0]! = r0 at *
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc
    have hR' := hR.mk' (g := f3) hcfg (fun i _ => by rw [hgpr, hF3])
    have q0 : (f3 .GPR)[0]! = r0 := by rw [hgpr]; exact hr0
    have VP := vb_bput (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR' hp hrip
    rw [q0] at VP
    iapply VP $$ HX IH Hr0 Hv Ht Hsl
    unfold vbBF
    iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc

set_option maxHeartbeats 8000000 in
/-- `0x40561b`: record the operands' types in the feedback and call `rt_binop`. -/
theorem vb_b1b {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x40561b#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗ □ valOk (HG := HG1) (f .GPR)[6]! -∗
     
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Ha #Hb Hv Ht Hsl Hfr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  unfold vbBF
  icases Hfr with ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩
  ihave ⟨%b, Hb1, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hp.hfb $$ Ho HW
  ihave Hb1 := cell_ptsN1 $$ Hb1
  rw [ptsN_eq_bytes 1, ptsN_eq_bytes 8 (A.S - 112)]
  generalize hva : (f .GPR)[7]! = va at *
  generalize hvb : (f .GPR)[6]! = vb at *
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hf (v := fi.fbP)
  all_goals vc_side (try rw [h4, show A.S - 120 + 8#64 = A.S - 112 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eb : (f .GPR)[1]! + (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have g1 : ∀ i : Nat, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h2 h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m6 : (f .GPR)[6]! = va := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hva]
  have m2 : (f .GPR)[2]! = vb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hvb]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with Hb1 writes (bytesOf 1 (b ||| BitVec.setWidth 8 F[0]!)) (v := b)
  all_goals vc_side (try rw [eb])
  all_goals vc_side (try pside)
  ihave HW := Hbc $$ %(b ||| BitVec.setWidth 8 F[0]!) [Hb1]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb1
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
  have g2 : ∀ i : Nat, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h2 h6 h7; rw [hgpr]; exact g1 i h0 h1 h2 h6 h7
  have hR : VbBR A p fi f pc op (ls.length + st.length) :=
    ⟨hcfg, (g2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3,
      (g2 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
      (g2 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5,
      (g2 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
      (g2 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13,
      (g2 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14,
      (g2 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15⟩
  have VP := vb_bcall (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp (by rw [hrip]; exact Or.inl rfl)
  rw [hgpr, m6, m2] at VP
  iapply VP $$ HX IH Ha Hb Hv Ht Hsl
  unfold vbBF
  iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc

set_option maxHeartbeats 8000000 in
/-- `0x405c65`: an int operation's fallback: record it in the feedback and call `rt_binop`. -/
theorem vb_bslow {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    [SafeJIT.Holds rt_binop_spec.Stmt]
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hr : VbBR A p fi f pc op (ls.length + st.length)) (hp : VbBP A fi pc op ls st n)
    (hrip : f .RIP = 0x405c65#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[7]! -∗ □ valOk (HG := HG1) (f .GPR)[6]! -∗
     
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (n + 1) -∗
      vbBF (HG := HG1) HG0 E Φ A p fi (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Ha #Hb Hv Ht Hsl Hfr
  obtain ⟨hcfg, h3, h4, h5, h12, h13, h14, h15⟩ := hr
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  unfold vbBF
  icases Hfr with ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩
  ihave ⟨%b, Hb1, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hp.hfb $$ Ho HW
  ihave Hb1 := cell_ptsN1 $$ Hb1
  rw [ptsN_eq_bytes 1, ptsN_eq_bytes 8 (A.S - 112)]
  generalize hva : (f .GPR)[7]! = va at *
  generalize hvb : (f .GPR)[6]! = vb at *
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hf (v := fi.fbP)
  all_goals vc_side (try rw [h4, show A.S - 120 + 8#64 = A.S - 112 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have eb : (f .GPR)[0]! + (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have g1 : ∀ i : Nat, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h2 h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m6 : (f .GPR)[6]! = va := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hva]
  have m2 : (f .GPR)[2]! = vb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hvb]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with Hb1 writes (bytesOf 1 (b ||| 2#8)) (v := b)
  all_goals vc_side (try rw [eb])
  all_goals vc_side (try pside)
  ihave HW := Hbc $$ %(b ||| 2#8) [Hb1]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb1
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
  have g2 : ∀ i : Nat, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h2 h6 h7; rw [hgpr]; exact g1 i h0 h1 h2 h6 h7
  have hR : VbBR A p fi f pc op (ls.length + st.length) :=
    ⟨hcfg, (g2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3,
      (g2 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
      (g2 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5,
      (g2 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
      (g2 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13,
      (g2 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14,
      (g2 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15⟩
  have VP := vb_bcall (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hp (by rw [hrip]; exact Or.inr rfl)
  rw [hgpr, m6, m2] at VP
  iapply VP $$ HX IH Ha Hb Hv Ht Hsl
  unfold vbBF
  iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc

end SafeJIT.X86.Sep
