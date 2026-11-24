/-
`object_literal` (`0x403794`): a property's value `: v` (`0x40385e`): `expect(c, ":")`,
`DUP`, `parse_prec(c, 1)`, `SET_PROP k`, `POP`, then `accept(c, ",")` loops or ends.
-/
import SafeJIT.X86.Sep.CompObjLitA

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
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_prop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40385e`: a property's value. -/
theorem ol_val (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat) (hn : n ≤ 1000) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {i : Nat} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40385e#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : OlG G0 (f .GPR))
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) :
    ⊢ codeAt 0x403794#64 olCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ propName i -∗
      □ olH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
      olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ olLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #Hnm #IH HF Lo HW HGl HV HP HN
  ihave %hpm := lx_pm' $$ HC
  ihave #Hco := ol_lit ol_colon (by decide) $$ HC
  ihave #Hcm := ol_lit ol_comma (by decide) $$ HC
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  generalize hr5 : (f .GPR)[5]! = r5 at h5
  generalize hG0 : f .GPR = Gr at *
  -- `expect(c, ":")`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40386b#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f .GPR) := by olg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! := by oreg; exact hG.1
  have c6 : (f .GPR)[6]! = 0x418151#64 := by oreg; try rfl
  have c5 : (f .GPR)[5]! = r5 := by oreg; exact hr5
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [58]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs (by rw [c6]; decide) (by decide) hsrc
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hco Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra1
  clear M
  have hG2 : OlG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = r5 := by rw [hk2 5 (by decide), c5]
  clear hk2 hgpr h42 c4 c5 c6 c7 hG1 hG hcfg hrip h4 hr5 hs96
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Hb Hsp S0
  -- `emit_op(c, DUP)`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : G2[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403878#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f2 .GPR) := by olg
  have c4 : (f2 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f2 .GPR)[7]! = G0[7]! := by oreg; exact hG2.1
  have c6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 2 := by oreg; try rfl
  have c5 : (f2 .GPR)[5]! = r5 := by oreg; exact g5
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 2) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 (by decide)
    (by rw [show cPops 2 = 1 by decide, hok.2.2.1]; omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%-, Hsp, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG3 : OlG G0 (f3 .GPR) := hG1.ret hk3
  have g4' : (f3 .GPR)[4]! = G0[4]! - 88 := by rw [h43]; bv_omega
  have g5' : (f3 .GPR)[5]! = r5 := by rw [hk3 5 (by decide), c5]
  clear hk3 hgpr h43 c4 c5 c6 c7 hG1 hG2 hcfg hrip g4 g5 hs96 hG2'
  generalize hG3' : f3 .GPR = G3 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Hb Hsp S0
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have ok2 : ExprOk e0 (e.emitOpEffect 2 (cPops 2) (cPushes 2)) opn 2 := by
    rw [ee_ins] at hb2 ⊢
    rw [show cPops 2 = 1 by decide, show cPushes 2 = 2 by decide] at hb2 ⊢
    exact oins_ok (op := 2) (po := 1) (pu := 2) (args := []) hok (by decide) (by decide) rfl
      (by decide) (by omega) hb2.2 hb2.1 (by onop) (by onop) (by onop)
  generalize he2 : e.emitOpEffect 2 (cPops 2) (cPushes 2) = e2 at ok2 ⊢
  have hc2 : e2.nconsts = e.nconsts ∧ e2.nics = e.nics ∧ e2.nlocals = e.nlocals := by
    subst he2; exact ⟨rfl, rfl, rfl⟩
  ihave Hcs := lvCs_mono (s := s) (e := e) (e' := e2) hc2.1 hc2.2.1 $$ Hcs
  rw [← hc2.2.2]
  -- `parse_prec(c, 1)`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open (ppS (n + 1) + 2) (by omega) hsl rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : G3[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403885#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f3 .GPR) := by olg
  have c4 : (f3 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f3 .GPR)[7]! = G0[7]! := by oreg; exact hG3.1
  have c6 : (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by oreg; try rfl
  have c5 : (f3 .GPR)[5]! = r5 := by oreg; exact g5'
  have M := parse_prec_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e2) (opn := opn)
    (ls := ls) (n := n) (prec := 1) (wd := ppS (n + 1) + 2) hcfg hrip rfl
    (by rw [c4]; bv_omega) (Nat.le_refl _) (by rw [c4]; bv_omega) c6 (by decide) hn ok2.2.1 hbs hsrc
  rw [c4, c7] at M
  iapply M $$ HPI HC HΦ Hsrc Hsp HW HGl HV [HT Hfs HE Hcs Hlc] HN S0
  · unfold pStX; iframe
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hsp, HQ⟩ S0
  subst hra1
  clear M
  unfold ppiPost
  icases HQ with ⟨%e3, %ok3, HW, HGl, HV, HP, HN⟩
  have hG4 : OlG G0 (f4 .GPR) := hG1.ret hk4
  have g4 : (f4 .GPR)[4]! = G0[4]! - 88 := by rw [h44]; bv_omega
  have g5 : (f4 .GPR)[5]! = r5 := by rw [hk4 5 (by decide), c5]
  clear hk4 hgpr h44 c4 c5 c6 c7 hG1 hG3 hcfg hrip g4' g5' hs96 hG3'
  generalize hG4' : f4 .GPR = G4 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close (ppS (n + 1) + 2) (by omega) hsl rfl $$ Hb Hsp S0
  have ok4 := ok2.trans ok3
  -- `emit_prop(c, SET_PROP, k)`
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  unfold lvCs
  icases Hcs with ⟨%cs, %hcs, Hcs⟩
  unfold csAt
  icases Hcs with ⟨H0, Hic⟩
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 239 (by omega) hsl (a := G0[4]! - 96 - 1912) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  have hs96 : G4[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403894#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f4 .GPR) := by olg
  have c4 : (f4 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f4 .GPR)[7]! = G0[7]! := by oreg; exact hG4.1
  have c6 : (f4 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 44 := by oreg; try rfl
  have c2 : (f4 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 i := by
    oreg; simp only [gpr32]; rw [hG4', g5, ← h5]; bv_omega
  have c5 : (f4 .GPR)[5]! = r5 := by oreg; exact g5
  have M := emit_prop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e3) (nm := i) (op := 44) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 c2 (by decide)
    (by rw [show cPops 44 = 2 by decide, ok4.2.2.1]; omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ Hnm Hic HV Hsp HW Hfs HE S0
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨%-, Hsp, HW, HV, Hfs, Hic, HE⟩ S0
  subst hra1
  clear M
  have hG5 : OlG G0 (f5 .GPR) := hG1.ret hk5
  have g4' : (f5 .GPR)[4]! = G0[4]! - 88 := by rw [h45]; bv_omega
  clear hk5 hgpr h45 c4 c5 c6 c7 c2 hG1 hG4 hcfg hrip g4 g5 hs96 hG4'
  generalize hG5' : f5 .GPR = G5 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 239 (by omega) hsl (a := G0[4]! - 96 - 1912) (by bv_omega) $$ Hb Hsp S0
  ihave ⟨%hb4, HE⟩ := emAt_ok $$ HE
  have ok5 : ExprOk e0 ({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44)
      (Em.u16b e3.nics)) opn 2 := by
    rw [show cPops 44 = 2 by decide, show cPushes 44 = 1 by decide] at hb4 ⊢
    exact oins_ok (op := 44) ok4.bump (by decide) (by decide) rfl (eff_prop e3.nics).2.2 (by omega)
      hb4.2 hb4.1 (by onop) (by onop) (by onop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
  -- `emit_op(c, POP)`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : G5[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4']; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4038a1#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f5 .GPR) := by olg
  have c4 : (f5 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f5 .GPR)[7]! = G0[7]! := by oreg; exact hG5.1
  have c6 : (f5 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by oreg; try rfl
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (op := 1) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 (by decide)
    (by rw [show cPops 1 = 1 by decide, ok5.2.2.1]; omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ ⟨%-, Hsp, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG6 : OlG G0 (f6 .GPR) := hG1.ret hk6
  have g4 : (f6 .GPR)[4]! = G0[4]! - 88 := by rw [h46]; bv_omega
  clear hk6 hgpr h46 c4 c6 c7 hG1 hG5 hcfg hrip g4' hs96 hG5'
  generalize hG6' : f6 .GPR = G6 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Hb Hsp S0
  ihave ⟨%hb6, HE⟩ := emAt_ok $$ HE
  have ok6 : ExprOk e0 (({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44)
      (Em.u16b e3.nics)).emitOpEffect 1 (cPops 1) (cPushes 1)) opn 1 := by
    rw [ee_ins] at hb6 ⊢
    rw [show cPops 1 = 1 by decide, show cPushes 1 = 0 by decide] at hb6 ⊢
    exact oins_ok (op := 1) (po := 1) (pu := 0) (args := []) ok5 (by decide) (by decide) rfl
      (by decide) (by omega) hb6.2 hb6.1 (by onop) (by onop) (by onop)
  ihave HP : pStX G0[7]! src bs s (({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44)
      (cPushes 44) (Em.u16b e3.nics)).emitOpEffect 1 (cPops 1) (cPushes 1)) ls $$
      [HT Hfs HE H0 Hic Hlc]
  · unfold pStX lvCs
    simp only [ee_ins, emitIns_nc, emitIns_ni, emitIns_nl]
    iframe HT Hfs HE Hlc
    iexists cs; isplitr; · ipureintro; exact hcs
    unfold csAt; iframe
  generalize ({ e3 with nics := e3.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44)
      (Em.u16b e3.nics)).emitOpEffect 1 (cPops 1) (cPushes 1) = e6 at ok6 ⊢
  -- `accept(c, ",")`
  unfold pStX
  icases HP with ⟨HT, HX⟩
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : G6[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [g4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4038ae#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f6 .GPR) := by olg
  have c4 : (f6 .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f6 .GPR)[7]! = G0[7]! := by oreg; exact hG6.1
  have c6 : (f6 .GPR)[6]! = 0x418119#64 := by oreg; try rfl
  have M := accept_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [44]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hcm Hsp HW HV HT S0
  iintro %f7 %⟨hcfg7, hrip7, h47, hk7⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra1
  clear M
  have hG7 : OlG G0 (f7 .GPR) := hG1.ret hk7
  have g4' : (f7 .GPR)[4]! = G0[4]! - 88 := by rw [h47]; bv_omega
  clear hk7 hgpr h47 c4 c6 c7 hG1 hG6 hcfg hrip g4 hs96 hG6'
  generalize hG7' : f7 .GPR = G7 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Hb Hsp S0
  ihave HP : pStX G0[7]! src bs s e6 ls $$ [HT HX]
  · unfold pStX; iframe
  xstep Hc
  xstep Hc
  have hG8 : OlG G0 (f7 .GPR) := by olg
  have g4 : (f7 .GPR)[4]! = G0[4]! - 88 := by rw [hgpr]; exact g4'
  split at hrip
  · iapply IH $$ %f7 %e6 %⟨hcfg, hrip, hG8, g4, ok6⟩ HF Lo HW HGl HV HP HN
  · iapply ol_end hpr' hal hsl hbs hsrc ok6 hcfg hrip g4 hG8 $$ Hc HC HΦ Hsrc HF Lo HW HGl HV HP HN

end

end SafeJIT.X86.Sep
