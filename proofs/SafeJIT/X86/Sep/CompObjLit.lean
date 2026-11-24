/-
`object_literal` (`0x403794`): the prologue (`NEW_OBJECT`) and the loop head `0x4037af`
(`}` ends the literal; a string key is interned, any other key goes through `prop_name`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompObjLitS
import SafeJIT.X86.Sep.Intf.CompPropName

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
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_index_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_name_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- The loop head `0x4037af`, by Löb induction. -/
theorem ol_head (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat) (hn : n ≤ 1000) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ codeAt 0x403794#64 olCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ olH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 := by
  iintro #Hc #HPI #HC #HΦ #Hsrc
  iloeb as IH
  iintro %f %e %⟨hcfg, hrip, hG, h4, hok⟩ HF Lo HW HGl HV HP HN
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #Hrb := ol_lit ol_rbrace (by decide) $$ HC
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  generalize hG0 : f .GPR = Gr at *
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  -- `tok_is(&c->cur, "}")`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 4 (by omega) hsl (a := G0[4]! - 96 - 32) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc
  xstep Hc
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4037bc#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f .GPR) := by olg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f .GPR)[7]! = G0[7]! + 32#64 := by oreg; exact hG.2.1
  have c6 : (f .GPR)[6]! = 0x418449#64 := by oreg
  have M := tok_is_x (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (src := src)
    (bs := bs) (t := t1) (p := pm) (s := [125]) hcfg hrip rfl hpm
  rw [c4, c7, c6] at M
  iapply M $$ Ht Hsrc Hrb T1 Hsp S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨T1, Hsp⟩ S0
  subst hra1
  clear M
  have hG2 : OlG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 c6 hG1 hG hcfg hrip h4 hs96
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 4 (by omega) hsl (a := G0[4]! - 96 - 32) (by bv_omega) $$ Hb Hsp S0
  xstep Hc
  xstep Hc
  split at hrip
  · -- `}`
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (ol_end hpr' hal hsl hbs hsrc hok hcfg hrip (by kept g4) (by olg)) $$ Hc HC HΦ Hsrc HF
      Lo HW HGl HV HP HN
  -- `cur.kind == TOK_STR`?
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  have r3 : G2[3]! = G0[7]! := hG2.1
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [r3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  have hG3 : OlG G0 (f2 .GPR) := by olg
  have r4 : (f2 .GPR)[4]! = G0[4]! - 88 := by kept g4
  split at hrip
  · -- any other key: `prop_name(c)`
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave ⟨HPr, KGl⟩ := ol_props $$ HGl
    ihave ⟨Hb, Hsp, S1⟩ := lo_open 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Lo
    ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S1
    rw [ptsN_eq_bytes 8 (G0[4]! - 96) w1]
    xstep Hc
    have hs : (f2 .GPR)[4]! = G0[4]! - 88 := by kept g4
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40385c#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra2)
    all_goals try (subst hra2; pside hs)
    rw [bytesOf_qword ra2]
    have hG4 : OlG G0 (f2 .GPR) := by olg
    have c4 : (f2 .GPR)[4]! = G0[4]! - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
      bv_omega
    have c7 : (f2 .GPR)[7]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact hG2.1
    have M := prop_name_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
      (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) hcfg hrip rfl
      (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs hsrc
    rw [c4, c7] at M
    iapply M $$ HC HΦ Hsrc Hsp HW HPr HV HT S0
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%i, %hi0, #Hpn, Hsp, HW, HPr, HV, HT⟩ S0
    subst hra2
    clear M
    have hG5 : OlG G0 (f3 .GPR) := hG4.ret hk3
    have g4' : (f3 .GPR)[4]! = G0[4]! - 88 := by rw [h43]; bv_omega
    clear hk3 hgpr h43 c4 c7 hG4 hG3 hcfg hrip hs r3 r4
    generalize hG3' : f3 .GPR = G3 at *
    ihave S0 := p_slot_of_qword $$ S0
    ihave Lo := lo_close 246 (by omega) hsl (a := G0[4]! - 96 - 1968) (by bv_omega) $$ Hb Hsp S0
    ihave HGl := KGl $$ HPr
    xstep Hc
    have d5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      (try simp only [gpr32]); (try simp only [hG3']); (try rw [hi0]); bv_omega
    ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (ol_val hpr' hal hsl hn hbs hsrc hok hcfg hrip (by kept g4') (by olg) d5) $$ Hc HPI HC
      HΦ Hsrc Hpn IH HF Lo HW HGl HV HP HN
  · -- a string key
    rename_i hc
    have hk : t1.kind = 2#32 := by
      first | (revert hc; bv_decide) | (simp at hc; bv_omega) | (simpa using hc)
    iapply (ol_str hpr' hal hsl hn hbs hsrc hok hk hcfg hrip r4 hG3) $$ Hc HPI HC HΦ Hsrc IH HF Lo
      HW HGl HV HL T1 T2 Hfs HE Hcs Hlc HN

end

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_prop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_index_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_name_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
spec_holds object_literal_spec := by
  replace hrip : f .RIP = 0x403794#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HPI #HC #HΦ #Hsrc Hs HW HGl HV HP HN Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := ol_code $$ Ht
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  ihave Hs := (show slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 14) ⊢
      slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 3 + 7 + 1 + 1 + 1 + 1) by
    rw [show ppS (n + 1) + 3 + 7 + 1 + 1 + 1 + 1 = ppS (n + 1) + 14 by omega]; try exact .rfl) $$ Hs
  ihave ⟨Hs, H13⟩ := (slots_split (b := G0[4]! - 8) (ppS (n + 1) + 3 + 7 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H12⟩ := (slots_split (b := G0[4]! - 16) (ppS (n + 1) + 3 + 7 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H5⟩ := (slots_split (b := G0[4]! - 24) (ppS (n + 1) + 3 + 7 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H3⟩ := (slots_split (b := G0[4]! - 32) (ppS (n + 1) + 3 + 7) 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Lo, Htk⟩ := (slots_split (b := G0[4]! - 88) (ppS (n + 1) + 3) 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ H13
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w13, ptsN_eq_bytes 8 (G0[4]! - 16) w12,
    ptsN_eq_bytes 8 (G0[4]! - 24) w5, ptsN_eq_bytes 8 (G0[4]! - 32) w3]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H13 writes (bytesOf 8 G0[13]!)
  all_goals try pside hs0
  xstep Hc
  have hs8 : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with H12 writes (bytesOf 8 G0[12]!)
  all_goals try pside hs8
  have hs16 : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs16
  have hs24 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs24
  xstep Hc
  xstep Hc
  xstep Hc
  -- `emit_op(c, NEW_OBJECT)`
  ihave ⟨Hb, Hsp, S1⟩ := lo_open 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  have hs88 : (f .GPR)[4]! = G0[4]! - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4037af#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs88)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 42 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have hG1 : OlG G0 (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 42) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 (by decide)
    (by rw [show cPops 42 = 0 by decide]; omega)
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%-, Hsp, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG2 : OlG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 233 (by omega) hsl (a := G0[4]! - 96 - 1864) (by bv_omega) $$ Hb Hsp S0
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 : ExprOk e (e.emitOpEffect 42 (cPops 42) (cPushes 42)) opn 1 := by
    rw [ee_ins] at hb1 ⊢
    rw [show cPops 42 = 0 by decide, show cPushes 42 = 1 by decide] at hb1 ⊢
    exact oins_ok (op := 42) (po := 0) (pu := 1) (args := [])
      ⟨Em.Ext.refl e, hinv, rfl, rfl, Em.PS.refl _⟩ (by decide) (by decide) rfl
      (by decide) (by omega) hb1.2 hb1.1 (by onop) (by onop) (by onop)
  generalize he1 : e.emitOpEffect 42 (cPops 42) (cPushes 42) = e1 at ok1 ⊢
  have hc1 : e1.nconsts = e.nconsts ∧ e1.nics = e.nics ∧ e1.nlocals = e.nlocals := by
    subst he1; exact ⟨rfl, rfl, rfl⟩
  ihave Hcs := lvCs_mono (s := s) (e := e) (e' := e1) hc1.1 hc1.2.1 $$ Hcs
  rw [← hc1.2.2]
  ihave HP : pStX G0[7]! src bs s e1 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave HF : olFr E Φ ra dq' pm' fa src bs s e opn ls n G0 $$ [H13 H12 H5 H3 Htk Hra K]
  · unfold olFr; iframe
  ihave IH := ol_head (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (s := s) (e0 := e)
    (opn := opn) (ls := ls) hpr' hal hsl hn hbs hsrc $$ Hc HPI HC HΦ Hsrc
  iapply IH $$ %f2 %e1 %⟨hcfg2, hrip2, hG2, g4, ok1⟩ HF
    Lo HW HGl HV HP HN

end

end SafeJIT.X86.Sep
