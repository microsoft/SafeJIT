/-
`vm_call` (`0x405370`), the safepoint: it collects garbage once enough objects were allocated
since the last collection, then tail-calls `vm_call_body`. The roots are the callee, the VM stack
up to the arguments' end and the globals.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Sep.Intf.VmCall
import SafeJITX86.Sep.Intf.InterpVM
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges
import SafeJITX86.Sep.LeafPtsN
import SafeJIT.Sep.Model.GcRoots
import SafeJIT.Sep.Model.BinopE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def vbVmCallCode : List Byte :=
  [0x55, 0x48, 0x89, 0xf5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x8b, 0x05, 0xe9, 0x1d, 0x01, 0x00, 0x48,
   0x39, 0x05, 0x4a, 0xcf, 0x01, 0x00, 0x73, 0x10, 0x48, 0x83, 0xc4, 0x10, 0x48, 0x89, 0xee, 0x5d,
   0xeb, 0x2e, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x63, 0xc2, 0x89, 0x54, 0x24, 0x0c, 0x48,
   0x8d, 0x34, 0xc6, 0x48, 0x89, 0x3c, 0x24, 0xe8, 0xb4, 0xfb, 0xff, 0xff, 0x8b, 0x54, 0x24, 0x0c,
   0x48, 0x8b, 0x3c, 0x24, 0x48, 0x89, 0xee, 0x48, 0x83, 0xc4, 0x10, 0x5d, 0xeb, 0x02]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem vb_vm_call_code : textCode ⊢ codeAt 0x405370#64 vbVmCallCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS]

/-- `gc_count` and `gc_limit`, out of the runtime's world. -/
theorem vb_rtWorld_gcCL : rtWorld ⊢ ∃ c l : BitVec 64, ptsN &gc_count#64 (.own 1) rwPerm 8 c ∗
    ptsN &gc_limit#64 (.own 1) rwPerm 8 l ∗
    (ptsN &gc_count#64 (.own 1) rwPerm 8 c -∗ ptsN &gc_limit#64 (.own 1) rwPerm 8 l -∗ rtWorld) := by
  unfold rtWorld heapInv heapL gcSt
  iintro ⟨%os, Hos, HS, He, HA, ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, Hfn, ⟨%c, Hc⟩, ⟨%l, Hl⟩, Hr⟩, HR⟩
  iexists c, l
  iframe Hc Hl
  iintro Hc Hl
  iexists os
  iframe Hos HS He HA HR
  iexists M, L, FS
  iframe Hauth Hm Ho Hfn Hr
  isplitr; · ipureintro; exact hok
  isplitl [Hc]; · iexists c; iexact Hc
  iexists l; iexact Hl

/-- The globals' values as a `vstk`, to be put back in any epoch where they are still valid. -/
theorem vb_globals_vstk : globalsInv ⊢ ∃ vals : List (BitVec 64), ⌜vals.length = 4096⌝ ∗
    vstk gVals vals ∗ ∀ HG' : HeapGS, vstk (HG := HG') gVals vals -∗ globalsInv (HG := HG') := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  iexists vals
  isplitr; · ipureintro; exact hl.2
  ihave Hv := (vstk_words gVals vals).1 $$ [Hv]
  · iframe Hv; iexact Hvs
  iframe Hv
  iintro %HG' Hv
  ihave ⟨Hv, #Hvs'⟩ := (vstk_words (HG := HG') gVals vals).2 $$ Hv
  iexists ns, rest, vals
  iframe
  isplitr; · ipureintro; exact hl
  isplitl []; · iexact Hns
  iexact Hvs'

/-- An 8-byte stack slot as two 4-byte words. -/
theorem vb_slot_w4 {a : Addr} : slots a 1 ⊣⊢ word4 a ∗ word4 (a + 4) := by
  constructor
  · iintro H
    ihave ⟨⟨%v, H⟩, -⟩ := slots_succ.1 $$ H
    have hj : ((BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 0 32 v).cast (by decide) :
        BitVec (8 * 8)) = v := by
      have : ∀ v : BitVec 64, ((BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 0 32 v).cast
          (by decide) : BitVec 64) = v := by intro v; bv_decide
      exact this v
    rw [← hj]
    ihave ⟨A, B⟩ := (spec_join a _ _).2 $$ H
    isplitl [A]
    · iexists _; iexact A
    · iexists _; iexact B
  · iintro ⟨⟨%l, A⟩, ⟨%z, B⟩⟩
    ihave H := (spec_join a l z).1 $$ [A B]
    · iframe
    iapply slots_of_ptsN $$ H

end

theorem vb_sx_shl3 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.ofNat 64 n).setWidth 32) <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  have key : ∀ x : BitVec 64, x < 0x80000000#64 →
      BitVec.signExtend 64 (x.setWidth 32) <<< 3#2 = x * 8#64 := by
    intro x hx; bv_decide
  rw [key _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem vb_zx32 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.setWidth 64 ((BitVec.ofNat 64 n).setWidth 32) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [SafeJIT.Holds gc_spec.Stmt] [SafeJIT.Holds vm_call_body_spec.Stmt]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment. -/
elab "vc_side " t:tactic : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if (`Iris).isPrefixOf ty.consumeMData.getAppFn.constName then
    pure ()
  else evalTactic t

set_option hygiene false in
macro "vside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

set_option hygiene false in
macro "vside8" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (n := 8) (by simp [bytesOf]) (by decide) _)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
spec_holds vm_call_spec := by
  iloeb as IH
  ihave #HB := vm_call_body_spec $$ IH
  unfold VC VCAt
  imodintro
  iintro %HG %E %Φ %ra %dq' %pm' %f %nj %d %n %pm %Ee %ob %vs %rs %B %⟨hpre, hrip, hpr'⟩
    #HC #HΦ #HRo #Hv Hrs Hvs Hn Hst ⟨HW, HGl, HJ, HD⟩ Hra K
  obtain ⟨hcfg, hal, hsl, hnj, hd, hargc, hvl, haal, htop, hbal, hblo, hbsz⟩ := hpre
  replace hrip : f .RIP = 0x405370#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vb_vm_call_code $$ Ht
  have hW : 30 ≤ vcW nj d := by unfold vcW vcR; omega
  have e8 : sp - 8 = sp - BitVec.ofNat 64 (8 * vcW nj d) + BitVec.ofNat 64 (8 * (vcW nj d - 1)) := by
    generalize vcW nj d = V at hW hsl ⊢; bv_omega
  ihave ⟨Hst, H8⟩ := (slots_split (b := sp - 8) (vcW nj d - 1) 1 e8).1 $$ [Hst]
  · iapply slots_mvk rfl (by omega) $$ Hst
  ihave ⟨⟨%w, H8⟩, -⟩ := slots_succ.1 $$ H8
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H8 writes (bytesOf 8 Gr[5]!)
  all_goals try rw [hs8]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%c, %l, Hcnt, Hlim, HWc⟩ := vb_rtWorld_gcCL $$ HW
  rw [ptsN_eq_bytes 8 &gc_count#64 c, ptsN_eq_bytes 8 &gc_limit#64 l]
  xstep Hc with Hlim (v := l)
  all_goals vc_side (try pside)
  xstep Hc with Hcnt (v := c)
  all_goals vc_side (try pside)
  xstep Hc
  split at hrip
  · have e0 := hgpr
    have e240 : sp - 240 = sp - BitVec.ofNat 64 (8 * vcW nj d) + BitVec.ofNat 64 (8 * (vcW nj d - 30)) := by
      generalize vcW nj d = V at hW hsl ⊢; bv_omega
    ihave ⟨Hst, Hg⟩ := (slots_split (b := sp - 240) (vcW nj d - 30) 29 e240).1 $$ [Hst]
    · iapply slots_mvk rfl (by omega) $$ Hst
    ihave ⟨Hg, H32⟩ := (slots_split (b := sp - 32) 26 3 (by bv_omega)).1 $$ Hg
    ihave ⟨H32, H24⟩ := (slots_split (b := sp - 24) 1 2 (by bv_omega)).1 $$ H32
    ihave ⟨H24, H16⟩ := (slots_split (b := sp - 16) 1 1 (by bv_omega)).1 $$ H24
    ihave ⟨H16, ⟨%w12, H12⟩⟩ := vb_slot_w4.1 $$ H16
    ihave ⟨⟨%w24, H24⟩, -⟩ := slots_succ.1 $$ H24
    ihave ⟨⟨%w32, H32⟩, -⟩ := slots_succ.1 $$ H32
    rw [show sp - 16 + 4 = sp - 12 by bv_omega, ptsN_eq_bytes 4 (sp - 12) w12,
      ptsN_eq_bytes 8 (sp - 24) w24, ptsN_eq_bytes 8 (sp - 32) w32]
    xstep Hc
    have e1 := hgpr
    xstep Hc with H12 writes (bytesOf 4 (Gr[2]!.setWidth 32))
    all_goals vc_side (try (rw [hsp, show sp - 8 - 16#64 + 12#64 = sp - 12 by bv_omega]))
    all_goals vc_side (try (simp only [gpr32, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]))
    all_goals vc_side (try vside4)
    xstep Hc
    have e2 := hgpr
    xstep Hc with H24 writes (bytesOf 8 Gr[7]!)
    all_goals vc_side (try (simp (disch := decide) only [e2, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
    all_goals vc_side (try (rw [hsp, show sp - 8 - 16#64 = sp - 24 by bv_omega]))
    all_goals vc_side (try vside8)
    have hk : ∀ j ∈ [3, 7, 12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
      intro j hj
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
    have g4 : (f .GPR)[4]! = sp - 24 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      bv_omega
    have g5 : (f .GPR)[5]! = Gr[6]! := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have g6 : (f .GPR)[6]! = Gr[6]! + BitVec.ofNat 64 (8 * vs.length) := by
      simp (disch := decide) only [hgpr, e0, gpr32, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hargc, vb_sx_shl3 hvl]
    clear e0 e1 e2 hgpr
    generalize hF : f .GPR = F at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4053ac#64 := ⟨_, rfl⟩
    xstep Hc with H32 writes (bytesOf 8 ra1)
    all_goals vc_side (try (rw [g4, show sp - 24 - 8 = sp - 32 by bv_omega]))
    all_goals vc_side (try vside8)
    all_goals vc_side (try (subst hra1; vside8))
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
    have h6c : (f .GPR)[6]! = Gr[6]! + BitVec.ofNat 64 (8 * vs.length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g6]
    have h7c : (f .GPR)[7]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk 7 (by decide)]
    have hkc : ∀ j ∈ calleeSaved, (f .GPR)[j]! = F[j]! := by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    ihave #HRo' := HRo
    unfold vmRo
    icases HRo' with ⟨%hro, #HRe, #HRopt, #Hvms⟩
    have hBE : B = Ee - 0x800000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp; omega
    rw [← hBE]
    ihave ⟨%vals, %hvals, Hgv, Hgcl⟩ := vb_globals_vstk $$ HGl
    ihave Hvs := (vstk_roots rs vs hblo).1 $$ [Hrs Hvs]
    · iframe
    ihave HW := HWc $$ Hcnt Hlim
    have M := gc_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (B := B) (R := rs ++ vs) (vals := vals) hcfg hrip rfl (by
        have := Ee.isLt; obtain ⟨-, -, -, hE, -⟩ := hro
        rw [h6c, BitVec.toNat_add, List.length_append, BitVec.toNat_ofNat]
        omega) hvals
    rw [h4c, h7c, show sp - 32 - 208 = sp - 240 by bv_omega] at M
    rw [bytesOf_qword ra1]
    iapply M $$ HC HΦ Hvms Hv Hvs Hgv Hg HW H32
    iintro %f2 %hx2 ⟨%HG', #T, Hvs, Hgv, Hg, HW⟩ H32
    clear M
    obtain ⟨hcfg2, hrip2, h42, hcs2⟩ := hx2
    subst hra1
    have k5 : (f2 .GPR)[5]! = Gr[6]! := by rw [hcs2 5 (by decide), hkc 5 (by decide), g5]
    have kk : ∀ j ∈ [3, 12, 13, 14, 15], (f2 .GPR)[j]! = Gr[j]! := by
      intro j hj
      rw [hcs2 j (by simp [calleeSaved] at hj ⊢; omega), hkc j (by simp [calleeSaved] at hj ⊢; omega),
        hk j (by simp at hj ⊢; omega)]
    rw [show sp - 32 + 8 = sp - 24 by bv_omega] at h42
    clear hcs2 hkc hk h4c h6c h7c g4 g5 g6 hgpr hrip hcfg
    generalize hF2 : f2 .GPR = F2 at *
    xstep Hc with H12 (v := Gr[2]!.setWidth 32)
    all_goals vc_side (try (rw [h42, show sp - 24 + 12#64 = sp - 12 by bv_omega]))
    all_goals vc_side (try vside4)
    xstep Hc with H24 (v := Gr[7]!)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h42]))
    all_goals vc_side (try vside8)
    xstep Hc
    xstep Hc
    xstep Hc with H8 (v := Gr[5]!)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]))
    all_goals vc_side (try (rw [show sp - 24 + 16#64 = sp - 8 by bv_omega]))
    all_goals vc_side (try vside8)
    xstep Hc
    have hk : ∀ j ∈ [3, 5, 7, 12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
      intro j hj
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        simp (disch := decide) only [kk]
    have h2 : (f .GPR)[2]! = Gr[2]! := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hargc, vb_zx32 hvl]
    have h4 : (f .GPR)[4]! = sp := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]
      bv_omega
    have h6 : (f .GPR)[6]! = Gr[6]! := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, k5]
    ihave #Hv' := epT_valOk (HG := HG) (HG' := HG') (v := Gr[7]!) List.mem_cons_self $$ T Hv
    ihave #T' := epT_mono (HG := HG) (HG' := HG') (R := rs) (R' := Gr[7]! :: (rs ++ vs))
      (fun v h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) $$ T
    ihave ⟨Hrs, Hvs⟩ := (vstk_roots rs vs hblo).2 $$ Hvs
    rw [← ptsN_eq_bytes 4 (sp - 12) _, ← ptsN_eq_bytes 8 (sp - 24) Gr[7]!,
      ← ptsN_eq_bytes 8 (sp - 8) Gr[5]!, ← bytesOf_qword 0x4053ac#64,
      ← ptsN_eq_bytes 8 (sp - 32) _]
    ihave H16 := vb_slot_w4.2 $$ [H16 H12]
    · iframe H16; rw [show sp - 16 + 4 = sp - 12 by bv_omega]; iexists _; iexact H12
    ihave H32 := slots_of_ptsN $$ H32
    ihave H24 := slots_of_ptsN $$ H24
    ihave H8 := slots_of_ptsN $$ H8
    ihave H16 := (slots_split (a := sp - 24) (b := sp - 16) 1 1 (by bv_omega)).2 $$ [H24 H16]
    · iframe
    ihave H32 := (slots_split (a := sp - 32) (b := sp - 24) 1 2 (by bv_omega)).2 $$ [H32 H16]
    · iframe
    ihave Hg := (slots_split (a := sp - 240) (b := sp - 32) 26 3 (by bv_omega)).2 $$ [Hg H32]
    · iframe
    ihave Hst := (slots_split (a := sp - BitVec.ofNat 64 (8 * vcW nj d)) (b := sp - 240) (vcW nj d - 30) 29 e240).2 $$ [Hst Hg]
    · iframe
    ihave Hst := (slots_split (a := sp - BitVec.ofNat 64 (8 * vcW nj d)) (b := sp - 8) (vcW nj d - 30 + 29) 1
      (by rw [show vcW nj d - 30 + 29 = vcW nj d - 1 by omega]; exact e8)).2 $$ [Hst H8]
    · iframe
    ihave HGl := Hgcl $$ %HG' Hgv
    unfold VCB VCAt
    iapply HB $$ %HG' %E %Φ %ra %dq' %pm' %f %nj %d %n %pm %Ee %ob %vs %rs %B [] HC HΦ [] []
      [Hrs] [Hvs] [Hn] [Hst] [HW HGl HJ HD] [Hra] [K]
    · ipureintro
      refine ⟨⟨hcfg, ?_, ?_, hnj, hd, ?_, hvl, ?_, ?_, hbal, ?_, hbsz⟩, hrip, hpr'⟩ <;>
        simp only [h2, h4, h6] <;> assumption
    · unfold vmRo; rw [← hBE]; iexact HRo
    · rw [hk 7 (by decide)]; iexact Hv'
    · iexact Hrs
    · rw [h6]; iexact Hvs
    · rw [h6]; iexact Hn
    · rw [h4]; iapply slots_mvk rfl (by omega) $$ Hst
    · isplitl [HW]; · iexact HW
      isplitl [HGl]; · iexact HGl
      isplitl [HJ]; · iexact HJ
      iexact HD
    · rw [h4]; iexact Hra
    · rw [h4, h6]
      iintro %f' %hx HQ Hr
      iapply K $$ %f' %(hx.mono (fun i hi => by
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hk])) [HQ] Hr
      unfold vcQ
      icases HQ with ⟨%HG'', #T2, HQ⟩
      iexists HG''
      iframe HQ
      iapply epT_trans $$ T' T2
  · xstep Hc
    xstep Hc
    xstep Hc with H8 (v := Gr[5]!)
    all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
    all_goals vc_side (try (rw [hsp, show sp - 8 - 16#64 + 16#64 = sp - 8 by bv_omega]))
    all_goals vc_side (try pside)
    xstep Hc
    ihave HW := HWc $$ Hcnt Hlim
    have hk : ∀ i ∈ [2, 3, 4, 5, 6, 7, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        bv_omega
    rw [← ptsN_eq_bytes 8 (sp - 8) Gr[5]!]
    ihave H8 := slots_of_ptsN $$ H8
    ihave Hst := (slots_split (vcW nj d - 1) 1 e8).2 $$ [Hst H8]
    · isplitl [Hst] <;> iassumption
    unfold VCB VCAt
    iapply HB $$ %HG %E %Φ %ra %dq' %pm' %f %nj %d %n %pm %Ee %ob %vs %rs %B [] HC HΦ HRo [] Hrs
      [Hvs] [Hn] [Hst] [HW HGl HJ HD] [Hra] [K]
    · ipureintro
      have h2 := hk 2 (by decide); have h4 := hk 4 (by decide); have h6 := hk 6 (by decide)
      refine ⟨⟨hcfg, ?_, ?_, hnj, hd, ?_, hvl, ?_, ?_, hbal, ?_, hbsz⟩, hrip, hpr'⟩ <;>
        simp only [h2, h4, h6, hsp] <;> assumption
    · rw [hk 7 (by decide)]; iexact Hv
    · rw [hk 6 (by decide)]; iexact Hvs
    · rw [hk 6 (by decide)]; iexact Hn
    · rw [hk 4 (by decide), hsp]; iapply slots_mvk rfl (by omega) $$ Hst
    · isplitl [HW]; · iexact HW
      isplitl [HGl]; · iexact HGl
      isplitl [HJ]; · iexact HJ
      iexact HD
    · rw [hk 4 (by decide), hsp]; iexact Hra
    · rw [hk 4 (by decide), hk 6 (by decide), hsp]
      iintro %f' %hx HQ Hr
      iapply K $$ %f' %(hx.mono (fun i hi => (hk i (by simp at hi ⊢; omega)))) HQ Hr

end SafeJIT.X86.Sep
