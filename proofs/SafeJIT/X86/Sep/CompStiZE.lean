/-
`statement_inner` (`0x404080`): the dispatch chain on the statement keyword (`0x404180`).
-/
import SafeJIT.X86.Sep.CompStiZD
import SafeJIT.X86.Sep.CompStiB
import SafeJIT.X86.Sep.CompStiG
import SafeJIT.X86.Sep.CompStiJ
import SafeJIT.X86.Sep.CompStiK
import SafeJIT.X86.Sep.CompStiN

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.add_patch_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]



set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40451d`: a keyword test of the statement dispatch. -/
theorem xst_dfor (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40451d#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x40452a#64) (jt := 0x404a7c#64) (jf := 0x404532#64) hx hcfg xst_for_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_brk (ls := ls) hx hI hC hcfg hrip hG $$ PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_for (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404411`: a keyword test of the statement dispatch. -/
theorem xst_dwh (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404411#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x40441e#64) (jt := 0x40451d#64) (jf := 0x404426#64) hx hcfg xst_while_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dfor (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_wh (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404297`: a keyword test of the statement dispatch. -/
theorem xst_dif (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404297#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x4042a4#64) (jt := 0x404411#64) (jf := 0x4042ac#64) hx hcfg xst_if_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dwh (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_if (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40422c`: a keyword test of the statement dispatch. -/
theorem xst_dret (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40422c#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x404239#64) (jt := 0x404297#64) (jf := 0x40423d#64) hx hcfg xst_return_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dif (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_rchk (ls := ls) hx hI hcfg hrip hG $$ PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4041f2`: a keyword test of the statement dispatch. -/
theorem xst_dfn (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4041f2#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x4041ff#64) (jt := 0x40422c#64) (jf := 0x404203#64) hx hcfg xst_function_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dret (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_tfd (ls := ls) hx hI hC hcfg hrip hG $$ HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4041e1`: a keyword test of the statement dispatch. -/
theorem xst_dcst (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4041e1#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x4041ee#64) (jt := 0x404220#64) (jf := 0x4041f2#64) hx hcfg xst_const_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dlet (ls := ls) hx hI hcfg hrip hG $$ PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_dfn (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4041d0`: a keyword test of the statement dispatch. -/
theorem xst_dlt (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4041d0#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x4041dd#64) (jt := 0x404220#64) (jf := 0x4041e1#64) hx hcfg xst_let_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dlet (ls := ls) hx hI hcfg hrip hG $$ PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_dcst (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404191`: a keyword test of the statement dispatch. -/
theorem xst_dv (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404191#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x40419e#64) (jt := 0x4041d0#64) (jf := 0x4041a2#64) hx hcfg xst_var_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_dlt (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_dvar (ls := ls) hx hI hcfg hrip hG $$ PP HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404180`: a keyword test of the statement dispatch. -/
theorem xst_dsemi (hx : XsE pm' G0 src bs n tb) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404180#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ PPIX -∗ STAt &function_declaration#64 -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HS #PP #HFD #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xst_accb (r := 0x40418d#64) (jt := 0x404165#64) (jf := 0x404191#64) hx hcfg xst_semi_ro (by decide) (by rw [hrip]; decide) hG $$ HC HΦ Hsrc Lo H1 HW HV HT
  clear hcfg hrip hG
  iintro %f %⟨hcfg, hrip, hG⟩ Lo H1 HW HV HT
  rcases hrip with hrip | hrip
  · iapply xst_done (ls1 := ls) hx (StE.refl hI) hcfg hrip hG $$ HC [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_dv (ls := ls) hx hI hC hcfg hrip hG $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

end

end SafeJIT.X86.Sep
