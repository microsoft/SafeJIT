/-
`compile_program` (`0x404c90`): the end (`0x404e4c`): `finish_function(c)`, give back the frame
and return the function.
-/
import SafeJIT.X86.Sep.CompProgA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404e4c`: the end of the program. -/
theorem xcp_tail (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * cpW ≤ G0[4]!.toNat)
    {p : Addr} {e' : Em} {ls' : List Loc} (hI' : e'.Inv []) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x404e4c#64) (h4 : (f .GPR)[4]! = G0[4]! - 24936) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      xcpR E Φ ra dq' pm' fa G0 p -∗ pStX (xcpC G0) src bs (xcpS G0) e' ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ ⟨HB, Lo, H6, W28, W140, Hs0, Hp, Hfn, HTl, HLp, Hpad, HW, HGl, HV, HN, HX⟩ HP
  icases HB with ⟨H5, H3, Ht, Hra, K⟩
  have hc : cpW = 2000000 := rfl
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold lvCs
  icases Hcs with ⟨%cs, %hn, Hcs⟩
  generalize hG0 : f .GPR = Gr at *
  -- `finish_function(c)`
  have hffw : ffWx = 28262 := rfl
  ihave ⟨Hb, Hsp, S1⟩ := xcp_lo_open ffWx (by rw [hc]; omega) hsl
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * ffWx)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w0]
  rw [hc] at hsl
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x404e56#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4])
  all_goals try (rw [show G0[4]! - (24936 : BitVec 64) - (8 : Addr) = G0[4]! - (24944 : Addr) by
    bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG1 : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG | refine XcpG.set ?_ (by decide) _)
  have c4 : (f .GPR)[4]! = G0[4]! - 24944 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = xcpC G0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    rw [h4]; bv_omega
  have M := finish_function_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := xcpS G0) (p := p) (nm := 0x4181e6#64) (e := e')
    (cs := cs) (ls := ls') (np := 0) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
    hI' hn (Nat.zero_le _)
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW HGl Hfs Hp HE Hcs Hlc Hfn S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hp0, #Hv, Hsp, HW, HGl, HV, Hfs, Hp, Hlc, Hsh⟩ S0
  subst hra2
  clear M
  have hG3 : XcpG G0 (f3 .GPR) := hG1.ret hk3
  have g4' : (f3 .GPR)[4]! = G0[4]! - 24936 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c7 hG1 hG hcfg s6
  generalize hG3' : f3 .GPR = G3 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xcp_lo_close ffWx (by rw [hc]; omega) (by rw [hc]; omega)
    (a := G0[4]! - 24944 - BitVec.ofNat 64 (8 * ffWx)) rfl $$ Hb Hsp S0
  -- epilogue
  xstep Hc
  have k4 : (f3 .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4']
    bv_omega
  have k0 : (f3 .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hp0
  have k14 : XcpG G0 (f3 .GPR) := by
    rw [hgpr]; exact hG3.set (by decide) _
  clear hgpr
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with Hra (v := ra)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave HS := fs_fin $$ [Hs0 Hp Hsh Hlc HTl HLp Hpad]
  · iframe
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave Hc18 := xcp_c_close (src := src) (bs := bs) (o := o) (ln := ln) (t1 := t1) (t2 := t2)
    $$ [HX HL W28 T1 T2 Hfs HN W140]
  · iframe
  ihave Hs := slots_cat (cpW - 3117) 6 (by rw [hc]; bv_omega) $$ Lo H6
  ihave Hs := slots_cat (cpW - 3117 + 6) 18 (by rw [hc]; bv_omega) $$ Hs Hc18
  ihave Hs := slots_cat (cpW - 3117 + 6 + 18) 3089 (by rw [hc]; bv_omega) $$ Hs HS
  ihave Hs := slots_cat (cpW - 3117 + 6 + 18 + 3089) 2 (by rw [hc]; bv_omega) $$ Hs Ht
  ihave Hs := slots_cat (cpW - 3117 + 6 + 18 + 3089 + 2) 1 (by rw [hc]; bv_omega) $$ Hs H3
  ihave Hs := slots_cat (cpW - 3117 + 6 + 18 + 3089 + 2 + 1) 1 (by rw [hc]; bv_omega) $$ Hs H5
  rw [show cpW - 3117 + 6 + 18 + 3089 + 2 + 1 + 1 = cpW by rw [hc]]
  iunfold cpVarsF at HV
  icases HV with ⟨-, -, HJ0⟩
  iapply K $$ %f3 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HGl HJ0] Hra
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k4]; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k14.1,
        k14.2.1, k14.2.2.1, k14.2.2.2]
  unfold xcpPost
  isplitr [Hs HW HGl HJ0]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k0]
    rw [BitVec.or_comm]; iexact Hv
  iframe

end

end SafeJIT.X86.Sep
