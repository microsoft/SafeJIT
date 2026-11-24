/-
The interpreter's prologue, part 3: choosing between the JIT code and the interpreter
(`0x4054fa`), and compiling a hot function on its call (`0x405a40`).
-/
import SafeJIT.X86.Sep.InterpEntB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

theorem vbFrP_obj {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFrP (HG := HG) HG0 E Φ A p fi ⊢ □ objAt (HG := HG) p (.fn fi) ∗ vbFrP (HG := HG) HG0 E Φ A p fi := by
  iintro Hfr
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  isplitl []; · iexact Ho
  iframe
  isplitl []; · iexact Ho
  iexact Hcs

/-- The stack and world taken by a call of `jit_compile` from the prologue. -/
theorem vbFrP_jc {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    vbFrP (HG := HG) HG0 E Φ A p fi ⊢
      slots (A.S - 128 - BitVec.ofNat 64 (8 * jcW)) jcW ∗ slots (A.S - 128) 1 ∗
      globalsInv (HG := HG) ∗ joinSt A.nj ∗
      (slots (A.S - 128 - BitVec.ofNat 64 (8 * jcW)) jcW -∗ slots (A.S - 128) 1 -∗
        globalsInv (HG := HG) -∗ joinSt A.nj -∗ vbFrP (HG := HG) HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  have hW : 16 + jcW ≤ vcW A.nj A.d := by unfold vcW vcR vcL vcF jeW; omega
  iintro Hfr
  unfold vbFrP
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, Hp, H50, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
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

private theorem vb_pjit_code {p : Addr} {fi : FnInfo} {j : Addr} (hj : j ≠ 0) :
    jitOk p fi j ⊢ jitCode p fi j := by
  unfold jitOk; iintro (%h | H)
  · exact absurd h hj
  · iexact H

set_option maxHeartbeats 32000000 in
/-- `0x4054fa`: enter the function's JIT code `j` (in RDI) if it has one, else interpret it from
`pc = 0`. -/
theorem vb_p4fa {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = j)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length) (h15 : (f .GPR)[15]! = p)
    (hrip : f .RIP = 0x4054fa#64) (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitOk p fi j -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 0#32 -∗ ptsN (A.S - 0x44) (.own 1) rwPerm 4 0#32 -∗
      slots (A.S - 0x40) 2 -∗
      vstk (HG := HG1) A.a ls -∗ slots (A.a + BitVec.ofNat 64 (8 * ls.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hd0 : fi.fc.depthAt 0 = (([] : List (BitVec 64)).length : Int) := hfx.fx.wf.1
  iintro #HX #IH #Hjo Hx Hy H40 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have q4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr]; exact h4
  have q7 : (f .GPR)[7]! = j := by rw [hgpr]; exact h7
  have q11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length := by rw [hgpr]; exact h11
  have q15 : (f .GPR)[15]! = p := by rw [hgpr]; exact h15
  split at hrip <;> rename_i hz
  · have hj0 : j = 0 := by
      rw [h7] at hz; revert hz; cases h : (j == 0) <;> simp_all
    clear hgpr
    generalize hG1 : f .GPR = Gr1 at *
    xstep Hc
    xstep Hc
    have r4 : (f .GPR)[4]! = A.S - 0x78 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q4]
    have r11 : (f .GPR)[11]! = BitVec.ofNat 64 (ls.length + ([] : List (BitVec 64)).length) := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q11, List.length_nil, Nat.add_zero]
    have r13 : (f .GPR)[13]! = BitVec.ofNat 64 0 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
      try bv_decide
    have r15 : (f .GPR)[15]! = p := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q15]
    ihave H48 := (word8_split (A.S - 0x48)).2 $$ [Hx Hy]
    · isplitl [Hx]; · iexists _; iexact Hx
      iexists _; iapply ptsN_mv (by bv_omega) $$ Hy
    ihave H40 := slots_mv (b := A.S - 0x48 + 8) (by bv_omega) $$ H40
    ihave H48 := (slots_succ (a := A.S - 0x48) (k := 2)).2 $$ [H48 H40]
    · iframe H40; iexact H48
    rw [← List.append_nil ls] at hls hm
    iapply vb_pgo (HG1 := HG1) (st := []) hfx hcfg r4 r11 r13 r15 hrip
      ⟨by simpa using hls, hd0, Nat.zero_le _, by simpa using hm⟩ $$ HX IH [Hv] [Hsl] H48 HW Hfr
    · simp only [List.append_nil]; iexact Hv
    · simp only [List.length_nil, Nat.add_zero]; iexact Hsl
  · have hj0 : j ≠ 0 := by
      rw [h7] at hz; intro h; subst h; simp at hz
    ihave #Hjc := vb_pjit_code hj0 $$ Hjo
    iapply vb_penter hfx hcfg q4 q7 hrip hls hm $$ HX IH Hjc Hx Hy H40 Hv Hsl HW Hfr

set_option maxHeartbeats 64000000 in
/-- `0x405a40`: the function's call count reached `opt.jit_threshold`; compile it unless the JIT
is off, it is marked not compilable or it already has JIT code. -/
theorem vb_ptier {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = j)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length) (h15 : (f .GPR)[15]! = p)
    (hrip : f .RIP = 0x405a40#64) (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ jitOk p fi j -∗
      ptsN (A.S - 0x48) (.own 1) rwPerm 4 0#32 -∗ ptsN (A.S - 0x44) (.own 1) rwPerm 4 0#32 -∗
      slots (A.S - 0x40) 2 -∗
      vstk (HG := HG1) A.a ls -∗ slots (A.a + BitVec.ofNat 64 (8 * ls.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrP (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hd0 : fi.fc.depthAt 0 = (([] : List (BitVec 64)).length : Int) := hfx.fx.wf.1
  have hsl := hfx.sl
  have hal := hfx.al
  have hW : 16 + jcW ≤ vcW A.nj A.d := by unfold vcW vcR vcL vcF jeW; omega
  iintro #HX #IH #Hjo Hx Hy H40 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFrP_obj $$ Hfr
  ihave #O0 := vb_ro_b 0 (by decide) $$ HRo
  ihave #O0 := cell_ptsN1 $$ O0
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 0)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with O0 (v := A.ob.getD 0 0)
  all_goals vc_side (try pside)
  xstep Hc
  have q4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr]; exact h4
  have q7 : (f .GPR)[7]! = j := by rw [hgpr]; exact h7
  have q11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length := by rw [hgpr]; exact h11
  have q15 : (f .GPR)[15]! = p := by rw [hgpr]; exact h15
  split at hrip <;> rename_i hb
  · iapply vb_p4fa hfx hcfg q4 q7 q11 q15 hrip hls hm $$ HX IH Hjo Hx Hy H40 Hv Hsl HW Hfr
  clear hgpr
  generalize hG1 : f .GPR = Gr1 at *
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j', %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo', Hn, #Hcs⟩
  rw [ptsN_eq_bytes 1 (p + 112#64) nb]
  xstep Hc with Hn (v := nb)
  all_goals vc_side (try rw [q15])
  all_goals vc_side (try pside)
  xstep Hc
  have r4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr]; exact q4
  have r7 : (f .GPR)[7]! = j := by rw [hgpr]; exact q7
  have r11 : (f .GPR)[11]! = BitVec.ofNat 64 ls.length := by rw [hgpr]; exact q11
  have r15 : (f .GPR)[15]! = p := by rw [hgpr]; exact q15
  ihave Hn := ptsN_of_bytes $$ Hn
  split at hrip <;> rename_i hb
  · iapply vb_p4fa hfx hcfg r4 r7 r11 r15 hrip hls hm $$ HX IH Hjo Hx Hy H40 Hv Hsl [Hcl Hfb Hca Hlo Hde Hj Hjo' Hn] Hfr
    iapply Hcl
    iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  clear hgpr
  generalize hG2 : f .GPR = Gr2 at *
  xstep Hc
  xstep Hc
  have s4 : (f .GPR)[4]! = A.S - 0x78 := by rw [hgpr]; exact r4
  have s7 : (f .GPR)[7]! = j := by rw [hgpr]; exact r7
  have s15 : (f .GPR)[15]! = p := by rw [hgpr]; exact r15
  split at hrip <;> rename_i hz
  · have hj0 : j ≠ 0 := by
      rw [r7] at hz; intro h; subst h; simp at hz
    ihave #Hjc := vb_pjit_code hj0 $$ Hjo
    iapply vb_penter hfx hcfg s4 s7 hrip hls hm $$ HX IH Hjc Hx Hy H40 Hv Hsl [Hcl Hfb Hca Hlo Hde Hj Hjo' Hn] Hfr
    iapply Hcl
    iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo' Hn]
  · iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  clear hgpr
  generalize hG3 : f .GPR = Gr3 at *
  ihave ⟨Hs, Hr, HGl, HJ, Hk⟩ := vbFrP_jc (HG := HG1) hfx $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x405a69#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, s4]))
  all_goals vc_side (try rw [s4, show A.S - 0x78 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try rw [show A.S - 0x78 - 8 = A.S - 128 by bv_omega])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [s4]; bv_omega
  have q7 : (f .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s15]
  have qs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr3[i]! := by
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
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨#Hjn, Hs, HW, HGl, HJ⟩ Hr
  subst hra1
  try simp only []
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr3[i]! := fun i hi => (hk3 i hi).trans (qs i hi)
  have t4 : (f3 .GPR)[4]! = A.S - 0x78 := by rw [h43]; bv_omega
  have t15 : (f3 .GPR)[15]! = p := (k3 15 (by decide)).trans s15
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 0x405a69#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  ihave Hfr := Hk $$ Hs H128 HGl HJ
  clear hk3 qs
  obtain ⟨jn, hjn⟩ : ∃ x, (f3 .GPR)[0]! = x := ⟨_, rfl⟩
  rw [hjn]
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j2, %nb2, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  rw [ptsN_eq_bytes 8 (p + 104#64) j2]
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hj writes (bytesOf 8 jn)
  all_goals vc_side (try rw [t15])
  all_goals vc_side (try rw [hjn])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have u4 : (f3 .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t4]
  have u15 : (f3 .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15]
  ihave Hj := ptsN_of_bytes $$ Hj
  split at hrip <;> rename_i hz
  · have u7 : (f3 .GPR)[7]! = jn := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self, hjn]
    have hj0 : jn ≠ 0 := by
      rw [hjn] at hz; intro h; subst h; simp at hz
    ihave #Hjc := vb_pjit_code hj0 $$ Hjn
    iapply vb_penter hfx hcfg u4 u7 hrip hls hm $$ HX IH Hjc Hx Hy H40 Hv Hsl [Hcl Hfb Hca Hlo Hde Hj Hn] Hfr
    iapply Hcl
    iexists fb, calls, loops, deopts, jn, nb2; iframe; isplitr; · ipureintro; exact hfb
    isplitl []; · iexact Hjn
    iexact Hcs
  · clear hgpr
    generalize hG5 : f3 .GPR = G5 at *
    rw [ptsN_eq_bytes 1 (p + 112#64) nb2]
    xstep Hc with Hn writes (bytesOf 1 1#8)
    all_goals vc_side (try rw [u15])
    all_goals vc_side (try pside)
    xstep Hc
    have v4 : (f3 .GPR)[4]! = A.S - 0x78 := by rw [hgpr]; exact u4
    ihave Hn := ptsN_of_bytes $$ Hn
    rw [← List.append_nil ls] at hls hm
    iapply vb_presume (HG1 := HG1) (pc := 0) (st := []) hfx hcfg v4 hrip
      ⟨by simpa using hls, hd0, Nat.zero_le _, by simpa using hm⟩ $$ HX IH Hx Hy H40 [Hv] [Hsl] [Hcl Hfb Hca Hlo Hde Hj Hn] Hfr
    · simp only [List.append_nil]; iexact Hv
    · simp only [List.length_nil, Nat.add_zero]; iexact Hsl
    iapply Hcl
    iexists fb, calls, loops, deopts, jn, _; iframe; isplitr; · ipureintro; exact hfb
    isplitl []; · iexact Hjn
    iexact Hcs

end SafeJIT.X86.Sep
