/-
The interpreter's `JMP` (`0x4059b0`), part 3: compiling the function at a hot loop header
(`0x405a83`), and the handler itself.
-/
import SafeJIT.X86.Sep.InterpJmpB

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
variable [SafeJIT.Holds fprintf_spec.Stmt]
  [SafeJIT.Holds jit_compile_spec.Stmt]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

/-- The stack and world taken by a call of `jit_compile` from the loop. -/
theorem vbFrW_jc {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    vbFrW (HG := HG) HG0 E Φ A p fi ⊢
      slots (A.S - 128 - BitVec.ofNat 64 (8 * jcW)) jcW ∗ slots (A.S - 128) 1 ∗
      globalsInv (HG := HG) ∗ joinSt A.nj ∗
      (slots (A.S - 128 - BitVec.ofNat 64 (8 * jcW)) jcW -∗ slots (A.S - 128) 1 -∗
        globalsInv (HG := HG) -∗ joinSt A.nj -∗ vbFrW (HG := HG) HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  have hW : 16 + jcW ≤ vcW A.nj A.d := by unfold vcW vcR vcL vcF jeW; omega
  iintro Hfr
  unfold vbFrW
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  ihave Hst := slots_mvk (k' := (vcW A.nj A.d - 16 - jcW) + (jcW + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * jcW)) (vcW A.nj A.d - 16 - jcW) (jcW + 1)
    (by bv_omega)).1 $$ Hst
  ihave ⟨Hs, Hr⟩ := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * jcW)) (b := A.S - 128)
    jcW 1 (by bv_omega)).1 $$ Hst
  iframe Hs Hr HGl HJ
  iintro Hs Hr HGl HJ
  ihave Hst := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * jcW)) (b := A.S - 128)
    jcW 1 (by bv_omega)).2 $$ [Hs Hr]
  · iframe
  ihave Hst := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * jcW)) (vcW A.nj A.d - 16 - jcW) (jcW + 1)
    (by bv_omega)).2 $$ [Hlo Hst]
  · iframe
  ihave Hst := slots_mvk (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  iframe
  isplitl []
  · iexact Ho
  · iexact Hcs

end

theorem vb_jitOk_code {p : Addr} {fi : FnInfo} {j : Addr} (hj : j ≠ 0) :
    jitOk p fi j ⊢ jitCode p fi j := by
  unfold jitOk; iintro (%h | H)
  · exact absurd h hj
  · iexact H

set_option maxHeartbeats 32000000 in
/-- `0x405a83`: count an iteration of the loop at `t`, and once it is hot, compile the function
and enter the new JIT code (or mark the function as not compilable). -/
theorem vb_jcomp {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : VbRS A p fi f pc (ls.length + st.length)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 t)
    (ht : t < fi.fc.len) (htg : fi.tgts.getD t 0 ≠ 0)
    (hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt t = st.length ∧ st.length ≤ fi.fc.maxStack ∧
      ls.length + st.length + n = A.m) (hrip : f .RIP = 0x405a83#64) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ rtWorld (HG := HG1) -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗
      vbFrW (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hrs0 := hrs
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hsl := hfx.sl
  have hal := hfx.al
  have hlen := hfx.fx.wf.2.1
  have hW : 16 + jcW ≤ vcW A.nj A.d := by unfold vcW vcR vcL vcF jeW; omega
  iintro #HX #IH HW Hv Hsl Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨%o4, #O4⟩ := vb_ro_w4 4 (by decide) $$ HRo
  ihave #Ho := (show vbFrW (HG := HG1) HG0 E Φ A p fi ⊢ □ objAt (HG := HG1) p (.fn fi) by
    unfold vbFrW; iintro ⟨-, -, #Ho, -⟩; iexact Ho) $$ Hfr
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo, Hn, #Hcs⟩
  rw [ptsN_eq_bytes 4 (p + 92#64) loops, ptsN_eq_bytes 4 (&opt#64 + BitVec.ofNat 64 4)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hlo (v := loops)
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try pside)
  have e0' : gpr32 f 0 = loops := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; bv_decide
  xstep Hc
  xstep Hc with O4 (v := o4)
  all_goals vc_side (try pside)
  have e0 : gpr32 f 0 = loops + 1 := by
    show ((f .GPR)[0]!).setWidth 32 = _
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), e0']; bv_decide
  xstep Hc with Hlo writes (bytesOf 4 (loops + 1))
  all_goals vc_side (try rw [h15])
  all_goals vc_side (try rw [e0])
  all_goals vc_side (try pside)
  ihave Hlo := ptsN_of_bytes $$ Hlo
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo Hn]
  · iexists fb, calls, _, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  xstep Hc
  have hR : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4, h12, h13, h14, h15]
  have g3 : (f .GPR)[3]! = BitVec.ofNat 64 t := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have g15 : (f .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]
  split at hrip <;> rename_i hb
  · iapply vb_jgo (HG1 := HG1) hR g3 (by omega) hrip $$ Hc IH [Hv Hsl Hfr HW]
    unfold vbResE vbRes
    iframe Hv Hsl
    isplitr; · ipureintro; exact hs
    iapply vbFrW_close
    iframe
  have a4 := hR.r4
  have a12 := hR.r12
  have a13 := hR.r13
  have a14 := hR.r14
  have a15 := hR.r15
  clear hgpr
  generalize hG1 : f .GPR = Gr1 at *
  ihave ⟨Hs, Hr, HGl, HJ, Hk⟩ := vbFrW_jc (HG := HG1) hfx $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405a9e#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [a4, show A.S - 0x78 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [a4]; bv_omega
  have q7 : (f .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g15]
  have qs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := jit_compile_spec (HG := HG1) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) (nj := A.nj) (pm := A.pm) (Ee := A.Ee) (ob := A.ob) (p := p) (fi := fi)
    hcfg (by rw [hrip]; try rfl) rfl (by rw [q4]; bv_omega) (by rw [q4]; bv_omega) q7 hfx.nj
  rw [q4] at M
  simp only [bytesAt]
  rw [bytesOf_qword ra1]
  iapply M $$ HC HΦ HRo Ho Hs HW HGl HJ Hr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hjo, Hs, HW, HGl, HJ⟩ Hr
  subst hra1
  try simp only []
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr1[i]! := fun i hi => (hk3 i hi).trans (qs i hi)
  have hR3 : VbRS A p fi f3 pc (ls.length + st.length) :=
    ⟨hcfg3, by rw [h43]; bv_omega, (k3 12 (by decide)).trans a12,
      (k3 13 (by decide)).trans a13, (k3 14 (by decide)).trans a14,
      (k3 15 (by decide)).trans a15⟩
  have k3' : (f3 .GPR)[3]! = BitVec.ofNat 64 t := (k3 3 (by decide)).trans g3
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 0x405a9e#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  ihave Hfr := Hk $$ Hs H128 HGl HJ
  clear hk3 qs
  obtain ⟨jn, hjn⟩ : ∃ x, (f3 .GPR)[0]! = x := ⟨_, rfl⟩
  rw [hjn]
  ihave ⟨Hb, Hcl⟩ := rtWorld_fnX $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  rw [ptsN_eq_bytes 8 (p + 104#64) j]
  obtain ⟨_, b4, b12, b13, b14, b15⟩ := hR3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hj writes (bytesOf 8 jn)
  all_goals vc_side (try rw [b15])
  all_goals vc_side (try rw [hjn])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have hR4 : VbRS A p fi f3 pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, b4, b12, b13, b14, b15]
  have r3 : (f3 .GPR)[3]! = BitVec.ofNat 64 t := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, k3']
  have r15 : (f3 .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, b15]
  ihave Hj := ptsN_of_bytes $$ Hj
  split at hrip <;> rename_i hz
  · have r7 : (f3 .GPR)[7]! = jn := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, hjn]
    have hj0 : jn ≠ 0 := by
      rw [hjn] at hz; intro h; subst h; simp at hz
    ihave #Hjc := vb_jitOk_code hj0 $$ Hjo
    iapply vb_jtry hfx hR4 r3 r7 ht htg hs hrip $$ HX IH Hjc Hj [Hcl Hfb Hca Hlo Hde Hn] Hv Hsl Hfr
    iapply wX_mono $$ Hcl
    unfold jitW; iintro ⟨%j', Hj, Hjo⟩
    iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  · have hj0 : jn = 0 := by
      rw [hjn] at hz; revert hz; cases h : (jn == 0) <;> simp_all
    obtain ⟨_, c4, c12, c13, c14, c15⟩ := hR4
    clear hgpr
    generalize hG4 : f3 .GPR = G4 at *
    rw [ptsN_eq_bytes 1 (p + 112#64) nb]
    xstep Hc with Hn writes (bytesOf 1 1#8)
    all_goals vc_side (try rw [r15])
    all_goals vc_side (try pside)
    xstep Hc
    have hR5 : VbRS A p fi f3 pc (ls.length + st.length) := by
      exact ⟨hcfg, by rw [hgpr]; exact c4, by rw [hgpr]; exact c12, by rw [hgpr]; exact c13,
        by rw [hgpr]; exact c14, by rw [hgpr]; exact c15⟩
    have r3' : (f3 .GPR)[3]! = BitVec.ofNat 64 t := by rw [hgpr]; exact r3
    ihave Hn := ptsN_of_bytes $$ Hn
    iapply vb_jgo (HG1 := HG1) hR5 r3' (by omega) hrip $$ Hc IH [Hv Hsl Hfr Hcl Hfb Hca Hlo Hde Hn Hj Hjo]
    unfold vbResE vbRes
    iframe Hv Hsl
    isplitr; · ipureintro; exact hs
    iapply vbFrW_close
    iframe Hfr
    iapply wX_close $$ Hcl
    iexists fb, calls, loops, deopts, jn, _; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs

set_option maxHeartbeats 32000000 in
/-- **`JMP`** (`0x4059b0`): jump to the target; at a loop header, try on-stack replacement into
the function's JIT code (compiling it once the loop is hot). -/
theorem vb_jmp {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.JMP := by
  vb_pre 0x4059b0#64
  obtain ⟨-, hdt, hl3⟩ := vb_jmp_wf hop hw
  have htg := hfx.fx.tg pc (by rw [hd]; omega) (.inl hop)
  have ht := depth_pc hdt
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
    unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
    have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  have hs : ls.length = fi.fc.nlocals ∧ fi.fc.depthAt (fi.fc.u16 (pc + 1)) = st.length ∧
      st.length ≤ fi.fc.maxStack ∧ ls.length + st.length + n = A.m := ⟨hls, hdt, hsm, hm⟩
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  have a3 : (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hR : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4, h12, h13, h14, h15]
  obtain ⟨_, a4, a12, a13, a14, a15⟩ := hR
  clear hgpr
  generalize hG2 : f .GPR = Gr2 at *
  xstep Hc
  xstep Hc
  have hR2 : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, a4, a12, a13, a14, a15]
  have b3 : (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    simp (disch := decide) only [hgpr, a3]
  split at hrip <;> rename_i hb
  · iapply vb_jgo (HG1 := HG1) hR2 b3 hu16 hrip $$ Hc IH [Hv Hsl Hfr]
    unfold vbResE vbRes
    iframe
    ipureintro; exact hs
  ihave #HRo := vbCx_Ro $$ HX
  ihave #O0 := vb_ro_b 0 (by decide) $$ HRo
  ihave #O0 := cell_ptsN1 $$ O0
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 0)]
  xstep Hc with O0 (v := A.ob.getD 0 0)
  all_goals vc_side (try pside)
  xstep Hc
  have hR3 : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, a4, a12, a13, a14, a15]
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    simp (disch := decide) only [hgpr, a3]
  split at hrip <;> rename_i hb
  · iapply vb_jgo (HG1 := HG1) hR3 c3 hu16 hrip $$ Hc IH [Hv Hsl Hfr]
    unfold vbResE vbRes
    iframe
    ipureintro; exact hs
  ihave ⟨HW, Hfr⟩ := vbFrW_open (HG := HG1) $$ Hfr
  ihave ⟨Hb, Hcl⟩ := rtWorld_fnX $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo, Hn, #Hcs⟩
  rw [ptsN_eq_bytes 1 (p + 112#64) nb]
  xstep Hc with Hn (v := nb)
  all_goals vc_side (try rw [a15])
  all_goals vc_side (try pside)
  xstep Hc
  have hR4 : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, a4, a12, a13, a14, a15]
  have d3 : (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    simp (disch := decide) only [hgpr, a3]
  ihave Hn := ptsN_of_bytes $$ Hn
  split at hrip <;> rename_i hb
  · iapply vb_jgo (HG1 := HG1) hR4 d3 hu16 hrip $$ Hc IH [Hv Hsl Hfr Hcl Hfb Hca Hlo Hde Hj Hjo Hn]
    unfold vbResE vbRes
    iframe Hv Hsl
    isplitr; · ipureintro; exact hs
    iapply vbFrW_close
    iframe Hfr
    iapply wX_close $$ Hcl
    iexists fb, calls, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  rw [ptsN_eq_bytes 8 (p + 104#64) j]
  xstep Hc with Hj (v := j)
  all_goals vc_side (try rw [a15])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  have hR5 : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, a4, a12, a13, a14, a15]
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, a3]
  have e7 : (f .GPR)[7]! = j := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  ihave Hj := ptsN_of_bytes $$ Hj
  split at hrip <;> rename_i hz
  · have hj0 : j = 0 := by
      revert hz; cases h : (j == 0) <;> simp_all
    subst hj0
    iapply vb_jcomp hfx hR5 e3 ht htg hs hrip $$ HX IH [Hcl Hfb Hca Hlo Hde Hj Hjo Hn] Hv Hsl Hfr
    iapply wX_close $$ Hcl
    iexists fb, calls, loops, deopts, 0, nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  · have hj0 : j ≠ 0 := by
      intro h; subst h; simp at hz
    ihave #Hjc := vb_jitOk_code hj0 $$ Hjo
    iapply vb_jtry hfx hR5 e3 e7 ht htg hs hrip $$ HX IH Hjc Hj [Hcl Hfb Hca Hlo Hde Hn] Hv Hsl Hfr
    iapply wX_mono $$ Hcl
    unfold jitW; iintro ⟨%j', Hj, Hjo⟩
    iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs

end SafeJIT.X86.Sep
