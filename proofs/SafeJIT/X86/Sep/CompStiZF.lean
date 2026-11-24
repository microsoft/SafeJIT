/-
`statement_inner` (`0x404080`): the prologue and `sti_spec`.
-/
import SafeJIT.X86.Sep.CompStiZE
import SafeJIT.X86.Sep.Intf.CompStmtG
import SafeJIT.X86.Sep.Intf.CompFD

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
  [SafeJIT.Holds SafeJIT.X86.Sep.ppi_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.fd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]



set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `statement_inner(c)` (`0x404080`): the prologue and `accept(c, "{")`. -/
theorem xst_entry {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404080#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * stS n tb + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ ▷ STIX -∗ stPre pm fa fn Φ (f .GPR)[7]! src bs s e ls L n tb -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (xstPost fa src bs s e B L n tb (f .GPR)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have := stS_ge n tb
  have := stS_le n tb
  generalize hG : f .GPR = Gr at *
  have hx : XsE pm' Gr src bs n tb := ⟨hpr', hal, hsl, hn, hbs, hsrc.1, hsrc.2⟩
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  iintro #HS HPre Hs Hra K
  unfold stPre
  icases HPre with ⟨#HC, #HΦ, #Hsrc, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c1 $$ HC
  ihave #PP := ppi_spec
  ihave ⟨Lo, H1, H39, H6⟩ := xst_split (G0 := Gr) hsl $$ Hs
  ihave ⟨⟨%w0, S48⟩, H6⟩ := slots_succ.1 $$ H6
  ihave H6 := slots_mv (b := Gr[4]! - 40) (by bv_omega) $$ H6
  ihave ⟨⟨%w1, S40⟩, H6⟩ := slots_succ.1 $$ H6
  ihave H6 := slots_mv (b := Gr[4]! - 32) (by bv_omega) $$ H6
  ihave ⟨⟨%w2, S32⟩, H6⟩ := slots_succ.1 $$ H6
  ihave H6 := slots_mv (b := Gr[4]! - 24) (by bv_omega) $$ H6
  ihave ⟨⟨%w3, S24⟩, H6⟩ := slots_succ.1 $$ H6
  ihave H6 := slots_mv (b := Gr[4]! - 16) (by bv_omega) $$ H6
  ihave ⟨⟨%w4, S16⟩, H6⟩ := slots_succ.1 $$ H6
  ihave H6 := slots_mv (b := Gr[4]! - 8) (by bv_omega) $$ H6
  ihave ⟨⟨%w5, S8⟩, -⟩ := slots_succ.1 $$ H6
  rw [ptsN_eq_bytes 8 (Gr[4]! - 8) w5, ptsN_eq_bytes 8 (Gr[4]! - 16) w4,
    ptsN_eq_bytes 8 (Gr[4]! - 24) w3, ptsN_eq_bytes 8 (Gr[4]! - 32) w2,
    ptsN_eq_bytes 8 (Gr[4]! - 40) w1, ptsN_eq_bytes 8 (Gr[4]! - 48) w0]
  rw [hsp] at hal hsl ⊢
  xstep Hc with S8 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc with S16 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S24 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc with S32 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with S40 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  xstep Hc with S48 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  xstep Hc
  have k4 : (f .GPR)[4]! = sp - 360 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    bv_omega
  have k6 : (f .GPR)[6]! = 0x41811b#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  have k13 : (f .GPR)[13]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave #HFD := fd_spec $$ HS
  ihave ⟨%w6, S0⟩ := xst_slot _ $$ H1
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40409e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [k4])
  all_goals try (rw [show sp - 360 - 8 = sp - 368 by bv_omega])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = Gr[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [k4, hsp]; bv_omega
  have c7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k7
  have c6 : (f .GPR)[6]! = 0x41811b#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k6
  have r13 : (f .GPR)[13]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k13
  rw [bytesOf_qword ra1, ← hsp]
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply xsc_acc hx hcfg hrip c4 c7 xfd_lbr_ro (by decide) c6 $$ HC HΦ Hsrc Lo S0 HW HV HT
  iintro %f3 %⟨hX3, -⟩ Lo H1 ⟨HW, HV, HT⟩
  subst hra1
  have hG4 := XsG.of_ret r13 hX3
  clear hgpr c4 c7 c6 r13 k4 k6 k7 k13 hcfg hrip hG2
  have hcfg := hX3.1
  have hrip := hX3.2.1
  generalize hG4' : f3 .GPR = G4 at *
  xstep Hc
  xstep Hc
  rw [← hgpr] at hG4
  ihave HF : xstF E Φ ra dq' pm' fa src bs s e B L n tb Gr $$ [S8 S16 S24 S32 S40 S48 Hra K]
  · simp only [xstF]; iframe
  split at hrip
  · iapply xst_dsemi (ls := ls) hx hI hC hcfg hrip hG4
      $$ HS PP HFD HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe
  · iapply xst_blk (ls := ls) hx hI hC hcfg hrip hG4
      $$ HS HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
    · simp only [xstFr]; iframe
    simp only [xstSt, pStX]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds sti_spec := by
  iloeb as IH
  unfold STIX STAt
  imodintro
  iintro %E %Φ %ra %dq' %pm' %f %pm %fa %fn %src %bs %s %e %B %L %ls %n %tb
    %⟨hrip, hpr', hcfg, hal, hsl, hn, hI, hC, hbs, hs0, hs1⟩ HPre Hs Hra K
  replace hrip : f .RIP = 0x404080#64 := hrip
  iapply (xst_entry (E := E) (Φ := Φ) hcfg hrip hpr' hal hsl hn hI hC hbs ⟨hs0, hs1⟩)
    $$ [] HPre Hs Hra K
  unfold STIX STAt
  iexact IH

end

end SafeJIT.X86.Sep
