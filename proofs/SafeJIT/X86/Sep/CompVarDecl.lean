/-
`var_declaration` (`0x4038d0`) meets `vd_spec`: the prologue, then the declarator loop.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompVarDeclL
import SafeJIT.X86.Sep.Intf.CompVarDecl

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
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds vd_spec := by
  replace hrip : f .RIP = 0x4038d0#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x4038d0#64 xvdCode := cCtx_rt.trans (rtCtx_text.trans xvd_code)
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  iintro #PP #HC #HΦ #Hsrc Hs HW HGl HV HP HN HTl Hra K
  ihave #Hc := hTC $$ HC
  ihave Hs := slots_mvk (b := Gr[4]! - BitVec.ofNat 64 (8 * vdS n)) rfl
    (k' := (ppS (n + 1) + 5) + (7 + 4)) (by omega) $$ Hs
  ihave ⟨Lo, Hs⟩ := (slots_split (b := Gr[4]! - 88) (ppS (n + 1) + 5) (7 + 4) (by bv_omega)).1 $$ Hs
  ihave ⟨Ht, Hs4⟩ := (slots_split (b := Gr[4]! - 32) 7 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S32⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 24) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w1, S24⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w2, S16⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w3, S8⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (Gr[4]! - 8) w3, ptsN_eq_bytes 8 (Gr[4]! - 16) w2,
    ptsN_eq_bytes 8 (Gr[4]! - 24) w1, ptsN_eq_bytes 8 (Gr[4]! - 32) w0]
  rw [hsp] at hal hsl ⊢
  xstep Hc with S8 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc with S16 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have e6 : gpr32 f 6 = Gr[6]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc with S24 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S32 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  have hG1 : VdG Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne] <;>
      first | rfl | (simp only [e6]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega)
  have h4 : (f .GPR)[4]! = Gr[4]! - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [hsp]; bv_omega
  have L := xvd_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (src := src) (bs := bs) (s := s) (opn := opn) (ls0 := ls) (n := n) (tb := tb)
    (G0 := Gr) (e0 := e) hpr' (by rw [hsp]; exact hal) (by rw [hsp]; exact hsl) hbs hn hsrc
  ihave #IH := L $$ Hc PP HC HΦ Hsrc
  ihave Lo := slots_mv (b := Gr[4]! - BitVec.ofNat 64 (8 * vdS n)) (by rw [hsp]) $$ Lo
  iapply IH $$ %f %e %ls %⟨hcfg, hrip, hG1, h4, ⟨Em.Ext.refl _, hI, rfl⟩, List.prefix_refl _⟩
    [S8 S16 S24 S32 Ht Hra K] Lo HW HGl HV HP HN HTl
  unfold xvdFr
  rw [← hsp]
  iframe

end

end SafeJIT.X86.Sep
