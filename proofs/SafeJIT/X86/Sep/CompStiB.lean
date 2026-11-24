/-
`statement_inner` (`0x404080`): the tail calls (`accept(c, ";")`, `function_declaration`,
`patch_jump`).
-/
import SafeJIT.X86.Sep.CompStiA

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
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- Pop the six saved registers (the stack pointer at `G0[4] - 48`). -/
theorem xst_saved6 :
    ⊢ bytesAt (G0[4]! - 48) rwPerm (qword G0[3]!) -∗ bytesAt (G0[4]! - 40) rwPerm (qword G0[5]!) -∗
      bytesAt (G0[4]! - 32) rwPerm (qword G0[12]!) -∗ bytesAt (G0[4]! - 24) rwPerm (qword G0[13]!) -∗
      bytesAt (G0[4]! - 16) rwPerm (qword G0[14]!) -∗ bytesAt (G0[4]! - 8) rwPerm (qword G0[15]!) -∗
      slots (G0[4]! - 48) 6 := by
  iintro S3 S5 S12 S13 S14 S15
  ihave S3 := p_slot_of_qword $$ S3
  ihave S5 := p_slot_of_qword $$ S5
  ihave S12 := p_slot_of_qword $$ S12
  ihave S13 := p_slot_of_qword $$ S13
  ihave S14 := p_slot_of_qword $$ S14
  ihave S15 := p_slot_of_qword $$ S15
  ihave H := slots_cat 1 1 (a := G0[4]! - 48) (by bv_omega) $$ S3 S5
  ihave H := slots_cat 2 1 (a := G0[4]! - 48) (by bv_omega) $$ H S12
  ihave H := slots_cat 3 1 (a := G0[4]! - 48) (by bv_omega) $$ H S13
  ihave H := slots_cat 4 1 (a := G0[4]! - 48) (by bv_omega) $$ H S14
  iapply slots_cat 5 1 (a := G0[4]! - 48) (by bv_omega) $$ H S15

variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4041af`: return through `accept(c, ";")`. -/
theorem xst_tacc (hx : XsE pm' G0 src bs n tb) {e1 : Em} {ls1 : List Loc} {L1 : List Lp}
    (hE : StE e e1 B L L1) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4041af#64)
    (hG : XsG G0 (f .GPR)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e1 ls1 L1 n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hsrc ⟨⟨S15, S14, S13, S12, S5, S3, Hra, K⟩, Lo, H1, H39⟩
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  have := stS_ge n tb
  have := stS_le n tb
  have := ppS_ge n
  ihave #Hc := xst_c2 $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Hsm := ol_lit xst_semi_ro (by decide) $$ HC
  obtain ⟨h4, h13⟩ := hG
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have k4 : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have k13 : (f .GPR)[13]! = G0[7]! := by xsreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 48 := by xsreg; exact k4
  have m7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact k13
  have m6 : (f .GPR)[6]! = 0x41817c#64 := by xsreg
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with S3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S15 (v := G0[15]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!, bytesOf_qword G0[15]!]
  ihave H6 := xst_saved6 $$ S3 S5 S12 S13 S14 S15
  ihave Hs := xst_join hsl $$ Lo H1 H39 H6
  ihave Hs := slots_mvk rfl (k' := (stS n tb - 246) + 246) (by omega) $$ Hs
  ihave ⟨Hs, H246⟩ := (slots_split (b := G0[4]! - 1968) (stS n tb - 246) 246 (by bv_omega)).1 $$ Hs
  have c4 : (f .GPR)[4]! = G0[4]! := by xsreg; rw [m4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact m7
  have c6 : (f .GPR)[6]! = 0x41817c#64 := by xsreg; exact m6
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := accept_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [59]) hcfg hrip hpr' hpm
    (by rw [c4]; exact hal) (by rw [c4]; omega) hbs
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hsm H246 HW HV HT Hra
  iintro %f' %hX ⟨H246, HW, HV, HT⟩ Hra
  iapply K $$ %f' %(hX.mono (fun i hi => (ck i hi))) [Hs H246 HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    Hra
  isplitl [Hs H246]
  · ihave Hs := slots_cat (stS n tb - 246) 246 (by bv_omega) $$ Hs H246
    iapply slots_mvk rfl (by omega) $$ Hs
  unfold stPost pStX
  iexists e1, ls1, L1
  isplitr
  · ipureintro; exact hE
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404203`: tail call `function_declaration(c)`. -/
theorem xst_tfd (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404203#64) (hG : XsG G0 (f .GPR)) :
    ⊢ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HFD #HC #HΦ #Hsrc ⟨⟨S15, S14, S13, S12, S5, S3, Hra, K⟩, Lo, H1, H39⟩
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  ihave #Hc := xst_c2 $$ HC
  obtain ⟨h4, h13⟩ := hG
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have k4 : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have k13 : (f .GPR)[13]! = G0[7]! := by xsreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 48 := by xsreg; exact k4
  have m7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact k13
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with S3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S15 (v := G0[15]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!, bytesOf_qword G0[15]!]
  ihave H6 := xst_saved6 $$ S3 S5 S12 S13 S14 S15
  ihave Hs := xst_join hsl $$ Lo H1 H39 H6
  have c4 : (f .GPR)[4]! = G0[4]! := by xsreg; rw [m4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact m7
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold STAt
  iapply HFD $$ %E %Φ %ra %dq' %pm' %f %pm %fa %fn %src %bs %s %e %B %L %ls %n %tb
    %⟨hrip, hpr', hcfg, by rw [c4]; exact hal, by rw [c4]; exact hsl, hn, hI, hC, hbs, hsrc.1,
      hsrc.2⟩ [HW HGl HV HP HN HTl HLp HX] [Hs] [Hra]
  · unfold stPre; rw [c7]; iframe
    isplitl []; · iexact HC
    isplitl []; · iexact HΦ
    iexact Hsrc
  · rw [c4]; iexact Hs
  · rw [c4]; iexact Hra
  rw [c4, c7]
  iintro %f' %hX HQ Hra
  iapply K $$ %f' %(hX.mono (fun i hi => (ck i hi))) HQ Hra

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4043b7`: tail call `patch_jump(c, a)`. -/
theorem xst_tpj (hx : XsE pm' G0 src bs n tb) {e1 : Em} {ls1 : List Loc} {L1 : List Lp} {a : Nat}
    (hE : StE e (e1.patch a) B L L1) (ha : a + 1 < e1.len) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4043b7#64) (hG : XsG G0 (f .GPR)) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 a) :
    ⊢ □ cCtx pm fa fn -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e1 ls1 L1 n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC ⟨⟨S15, S14, S13, S12, S5, S3, Hra, K⟩, Lo, H1, H39⟩
    ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx
  ihave #Hc := xst_c2 $$ HC
  ihave #Ht := lx_text' $$ HC
  obtain ⟨h4, h13⟩ := hG
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have k4 : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have k13 : (f .GPR)[13]! = G0[7]! := by xsreg; exact h13
  have k6 : (f .GPR)[6]! = BitVec.ofNat 64 a := by xsreg; exact h6
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have m4 : (f .GPR)[4]! = G0[4]! - 48 := by xsreg; exact k4
  have m7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact k13
  have m6 : (f .GPR)[6]! = BitVec.ofNat 64 a := by xsreg; exact k6
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with S3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc with S15 (v := G0[15]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
  xstep Hc
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!, bytesOf_qword G0[15]!]
  ihave H6 := xst_saved6 $$ S3 S5 S12 S13 S14 S15
  ihave Hs := xst_join hsl $$ Lo H1 H39 H6
  have c4 : (f .GPR)[4]! = G0[4]! := by xsreg; rw [m4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by xsreg; exact m7
  have c6 : (f .GPR)[6]! = BitVec.ofNat 64 a := by xsreg; exact m6
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := patch_jump_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (s := s)
    (e := e1) (a := a) hcfg hrip hpr' c6 ha
  rw [c4, c7] at M
  iapply M $$ Ht Hfs HE Hra
  iintro %f' %hX ⟨-, Hfs, HE⟩ Hra
  iapply K $$ %f' %(hX.mono (fun i hi => (ck i hi))) [Hs HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    Hra
  isplitl [Hs]
  · iexact Hs
  unfold stPost pStX
  iexists e1.patch a, ls1, L1
  isplitr
  · ipureintro; exact hE
  simp only [lvCs, Em.patch_nc, Em.patch_ni, Em.patch_nl]
  iframe

end

end SafeJIT.X86.Sep
