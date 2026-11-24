/-
`finish_function(c)` (`0x403d00`) in the separation logic: emit `return undefined` and publish
the function of `c->fs` as a heap object.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompFinM
import SafeJIT.X86.Sep.Intf.CompFin
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xff_lc_ok {s : Addr} {ls : List Loc} {n : Nat} :
    lcAt s ls n ⊢ ⌜LocOk ls n⌝ ∗ lcAt s ls n := by
  iintro H
  unfold lcAt
  icases H with ⟨%hlo, H⟩
  isplitl []
  · ipureintro; exact hlo
  · iframe H; ipureintro; exact hlo

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.gc_add_fn_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.disasm_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds finish_function_spec := by
  replace hrip : f .RIP = 0x403d00#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x403d00#64 ffCode := cCtx_rt.trans (rtCtx_text.trans ff_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  have hffw : ffWx = 28262 := rfl
  rw [hffw] at hsl ⊢
  iintro #HC #HΦ HV Hs HW HG Hfs Hsp8 HE Hcs Hlc Hp Hra K
  ihave #Hc := hTC $$ HC
  ihave Hs := slots_mvk (b := sp - 226096) (k' := 28016 + 246) (by bv_omega) rfl $$ Hs
  ihave ⟨Hx, Hs⟩ := (slots_split (b := sp - 1968) 28016 246 (by bv_omega)).1 $$ Hs
  ihave ⟨%hlo, Hlc⟩ := xff_lc_ok $$ Hlc
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := sp - 32) 242 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S32⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w1, S24⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w2, S16⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w3, S8⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (sp - 16) w2, ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc
  xstep Hc with S8 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S16 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hc])
  all_goals try mside
  have g4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have g3 : (f .GPR)[3]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc]
  have g5 : (f .GPR)[5]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g6 : (f .GPR)[6]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have gr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403d1f#64 := ⟨_, rfl⟩
  xstep Hc with S32 writes (bytesOf 8 ra1)
  all_goals try (rw [g4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g7]
  have h6c : (f .GPR)[6]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave #Hu : valOk (f .GPR)[6]! $$ []
  · rw [h6c]; unfold valOk; iright; ileft; ipureintro; exact xff_undef
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  ihave ⟨H6, Hs⟩ := (slots_split (b := sp - 1936) 4 238 (by bv_omega)).1 $$ Hs
  have M := emit_const_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (cs := cs) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, show sp - 32 - 1904 = sp - 1936 by bv_omega] at M
  ihave Hfs := ptsN_of_bytes $$ Hfs
  iapply M $$ HC HΦ Hu Hcs HV Hs HW Hfs HE S32
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hsp1, Hs, HW, HV, Hfs, Hcs, HE⟩ H0
  rw [h6c]
  subst hra1
  ihave S32 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  obtain ⟨e1, he1⟩ : ∃ e1 : Em, e1 = ({ e with nconsts := (addC cs 0xfffa000000000003#64).length } : Em).emitIns
      Op.CONST 0 1 (Em.u16b (cs.idxOf 0xfffa000000000003#64)) := ⟨_, rfl⟩
  rw [← he1]
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := xff_const_ok (e0 := e) (e := e) (val := 0xfffa000000000003#64)
    ⟨Em.Ext.refl _, hI, by simp, rfl, Em.PS.refl _⟩ hn hcl (he1 ▸ hb1.2) (he1 ▸ hb1.1)
  rw [← he1] at ok1
  clear hk2 hk1 h6c h7c h4c hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have h3c : G2[3]! = c := by rw [hk2' 3 (by decide), g3]
  have hs3 : (f2 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  ihave ⟨⟨%w4, S0⟩, -⟩ := slots_succ.1 $$ S32
  rw [ptsN_eq_bytes 8 (sp - 32) w4]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403d33#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs3])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4c : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs3]
  have h7c : (f2 .GPR)[7]! = c := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3c]
  have h6c : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 37 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk3 : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e3]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hpo : 1 ≤ e1.sp := by rw [ok1.2.2.1]; omega
  ihave ⟨H12, Hs⟩ := (slots_split (b := sp - 1888) 6 232 (by bv_omega)).1 $$ Hs
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e1) (op := 37) (pops := 1) (pushes := 0) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c (by decide) hpo (by decide)
  rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk4⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra2
  ihave S32 := xoe_slot $$ H0
  obtain ⟨e2, he2⟩ : ∃ e2 : Em, e2 = e1.emitOpEffect 37 1 0 := ⟨_, rfl⟩
  rw [← he2]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have heq : e1.emitIns 37 1 0 [] = e2 := by rw [he2]; rfl
  have ok2 := oins_ok ok1 (op := 37) (po := 1) (pu := 0) (args := []) (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) (heq ▸ hb2.2) (heq ▸ hb2.1) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have ok3 : ExprOk e e2 [] 0 := heq ▸ ok2
  have hl1 : 1 ≤ e2.code.length := by rw [he2]; simp [Em.emitOpEffect]
  have hl : e2.lastOp = ((e1.len : Nat) : Int) := by rw [he2]; rfl
  have hret : e2.byte e1.len = Op.RETURN := by
    rw [he2]; simp [Em.byte, Em.emitOpEffect, Em.len, Op.RETURN]
  have hnl2 : e2.nlocals = e.nlocals := ok3.2.2.2.1
  have hnc2 : e2.nconsts = (addC cs 0xfffa000000000003#64).length := by
    rw [he2, eoe_nc, he1, emitIns_nc]
  have hpt2 : e2.pt = false := by rw [he2]; rfl
  have hni : e2.nics = e.nics := by rw [he2, he1]; rfl
  have hwf := Em.finish ok3.2.1 hl hret hpt2 (by rw [hnl2]; exact hlo.2.1)
  have hics : ∀ q, 0 ≤ e2.fc.depthAt q → (e2.fc.byte q = Op.GET_PROP ∨ e2.fc.byte q = Op.SET_PROP) →
      e2.fc.u16 (q + 1) < e2.nics := fun q hd hp => Em.ics_ok ok3.2.1 q hd hp
  have hc1 : 1 ≤ (addC cs 0xfffa000000000003#64).length := by
    have := (addC_idx cs 0xfffa000000000003#64).1; omega
  have f5 : (f3 .GPR)[5]! = s := by rw [hk4 5 (by decide), hk3 5 (by decide), hk2' 5 (by decide), g5]
  have fk : ∀ i ∈ [12, 13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega
    rw [hk4 i hi', hk3 i hi', hk2' i hi', gr i hi]
  have M := ff_mid (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (Gr := Gr) (pm := pm)
    (fa := fa) (fn := fn) (sp := sp) (s := s) (p := p) (nm := nm) (e := e2)
    (cs := addC cs 0xfffa000000000003#64) (ls := ls) (np := np)
    (R := iprop((ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
      ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s))
    hpr' hcfg3 hrip3 (by rw [h43]; bv_omega) f5 fk hal hsl hwf (by rw [hnl2]; exact hnp) hnc2 hics hl1 hc1
  rw [hnl2, hni] at M
  ihave Hs : slots (sp - 1968) 242 $$ [H6 H12 Hs]
  · iapply slots_cat (a := sp - 1968) (b := sp - 1888) 10 232 (by bv_omega) $$ [H6 H12] Hs
    iapply slots_cat (a := sp - 1968) (b := sp - 1936) 4 6 (by bv_omega) $$ H6 H12
  ihave S24 := slots_of_ptsN $$ S24
  ihave S16 := ptsN_of_bytes $$ S16
  ihave S8 := ptsN_of_bytes $$ S8
  ihave ⟨Hfa, Hln, HJ⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  iapply M $$ Hc HC HΦ Hs S32 S24 S16 S8 HW Hx HG HJ Hsp8 HE Hcs Hlc Hp [Hfa Hln Hfs] Hra
  · iframe
  iintro %f' %hx ⟨%h0, #Hv, Hs, HW, Hx, HG, HJ, ⟨⟨Hfa, Hln⟩, Hfs⟩, Hsp8, Hlc, Hsh⟩ Hra
  iapply K $$ %f' %hx [Hs Hx HW HG HJ Hfa Hln Hfs Hsp8 Hlc Hsh] Hra
  simp only []
  rw [← ptsN_eq_bytes 8 (c + 128#64) s]
  isplitl []
  · ipureintro; exact h0
  isplitl []
  · iexact Hv
  isplitl [Hs Hx]
  · iapply slots_mvk (a := sp - 226096) (k := 28016 + 246) (by bv_omega) rfl
    iapply (slots_split (b := sp - 1968) 28016 246 (by bv_omega)).2
    iframe
  isplitl [HW]
  · iexact HW
  isplitl [HG]
  · iexact HG
  isplitl [Hfa Hln HJ]
  · unfold cpVarsF; iframe
  iframe

end main

end SafeJIT.X86.Sep
