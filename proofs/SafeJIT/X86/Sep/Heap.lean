import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.HeapLemmas
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges
import SafeJIT.X86.BridgeMemAlu10
import SafeJIT.X86.BridgeSseBase

set_option linter.unusedSectionVars false
/-! The collector's lists (`gc_add`, `gc_add_fn`), `free` in the runtime's world, and strings
(`str_new`, `str_value`) in separation logic. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def gcAddCode : List Byte :=
  [0x48, 0x8b, 0x05, 0xe1, 0x83, 0x02, 0x00, 0x48, 0x89, 0x47, 0xf8, 0x48, 0x89, 0x3d, 0xd6, 0x83,
   0x02, 0x00, 0x48, 0x83, 0x05, 0xa6, 0x83, 0x02, 0x00, 0x01, 0xc3]

variable [G : EngineGS]

theorem gc_add_code : textCode ⊢ codeAt 0x404f10#64 gcAddCode := textCode_code (by decide +kernel)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 4000000 in
spec_holds gc_add_spec := by
  replace hrip : f .RIP = 0x404f10#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  generalize hpp : Gr[7]! = p at *
  unfold heapL gcSt
  iintro #Ht ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, Hfn, ⟨%cnt, Hcnt⟩, Hlim, Hstk, Hn, Hcap⟩ Hty Hr Hb
    ⟨Hsz, Hpad⟩ Hra K
  ihave #Hc := gc_add_code $$ Ht
  unfold mpad
  icases Hpad with ⟨%hpad, Hh, Htl⟩
  ihave ⟨%hw0, Hh⟩ := anyBytes_word8 $$ Hh
  rw [ptsN_eq_bytes 8 gcObjsA, ptsN_eq_bytes 8 (p - 8), ptsN_eq_bytes 8 gcCountA]
  xstep Hc with Ho (v := gcHead L)
  all_goals try (simp only [gcObjsA_x86] at hdat hfit ⊢; mside)
  obtain ⟨h0, hh0⟩ : ∃ v : BitVec 64, v = gcHead L := ⟨_, rfl⟩
  rw [← hh0] at hgpr
  have hm8 : Gr[7]! + 18446744073709551608#64 = p - 8 := by rw [hpp]; bv_omega
  xstep Hc with Hh writes (bytesOf 8 h0)
  all_goals try (rw [hm8]; mside)
  xstep Hc with Ho writes (bytesOf 8 p)
  all_goals try (simp only [gcObjsA_x86, hpp] at hdat hfit ⊢; mside)
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 64, v = cnt + 1 := ⟨_, rfl⟩
  xstep Hc with Hcnt writes (bytesOf 8 c1) (v := cnt)
  all_goals try (simp only [gcCountA_x86] at hdat hfit ⊢; subst hc1; mside)
  xstep Hc with Hra (v := ra)
  · rw [hsp]; exact hdat.load8 hfit
  · rw [hsp]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  icases heap_fresh (n := 3) $$ Hm Hty with ⟨%hf, Hm, Hty⟩
  imod heap_ins hf $$ Hauth Hty Hr with ⟨Hauth, #Htyi, #Hro, Hmem⟩
  ihave Hh := ptsN_of_bytes $$ Hh
  ihave Ho := ptsN_of_bytes $$ Ho
  ihave Hcnt := ptsN_of_bytes $$ Hcnt
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply K $$ %f %hret [Hauth Hm Hmem Hb Hsz Htl Hh Ho Hfn Hcnt Hlim Hstk Hn Hcap] Hra
  isplitl [Hauth Hm Hmem Hb Hsz Htl Hh Ho Hfn Hcnt Hlim Hstk Hn Hcap]
  · iexists _, (p :: L), FS
    iframe Hauth Hfn Hlim Hstk Hn Hcap
    isplitl [Hm Hmem Hb Hsz Htl Hh]
    · iapply (BigSepM.bigSepM_insert hf).2
      isplitl [Hmem Hb Hsz Htl Hh]
      · unfold heapEnt; iframe Hro Hb
        isplitl [Hmem]; · iapply objMem_hpow; iexact Hmem
        rw [gcNext_self, ← hh0]
        iapply newBlk_gcBlk hk $$ Hsz [] Htl Hh
        ipureintro; exact ⟨hpad.1, hpad.2⟩
      · iapply heapEnts_cons hf $$ Hm
    isplitr; · ipureintro; exact gcOk_coll hok hf hk hp
    isplitl [Ho]; · simp only [gcHead, List.head?_cons, Option.getD_some]; iexact Ho
    iexists _; iexact Hcnt
  · unfold objAt
    isplitl []; · ipureintro; exact hp
    iframe Htyi Hro

section free
variable [SafeJIT.Holds free_spec.Stmt]

spec_holds free_rt := by
  iintro Ht HW ⟨%n, %bs, Hb⟩ Hra K
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply free_spec (E := E) (Φ := Φ) (n := n) (bs := bs) hpr' hcfg hrip $$ Ht HA Hb Hra
  iintro %f' %hc HA Hra
  have hret : XRet (f .GPR) (f .GPR)[4]! ra f' := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i hi => hc.2.2.2 i ?_ ?_ ?_ ?_⟩ <;>
      (simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
  iapply K $$ %f' %hret [Hos HS He HA HW] Hra
  iexists os; iframe

end free

end heap

end SafeJIT.X86.Sep

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def gcAddFnCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0xbf, 0x10, 0x00, 0x00, 0x00, 0xe8, 0x22, 0x12, 0x00, 0x00, 0x66, 0x48,
   0x0f, 0x6e, 0xc3, 0x0f, 0x16, 0x05, 0xa6, 0x83, 0x02, 0x00, 0x48, 0x89, 0x05, 0x9f, 0x83, 0x02,
   0x00, 0x0f, 0x11, 0x00, 0x5b, 0xc3]

end SafeJIT.X86.Sep

namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option maxHeartbeats 0 in
/-- `REX.W 89 /r`: `mov [rip + disp32], r64` (rip), keeping the vector registers (sorted
before `cycle_store_r64_rip`, so that `xstep` prefers it). -/
theorem cycle_a_store_r64_rip_z (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 0#2) (hb5 : b.extractLsb' 0 3 = 5#3) (d : BitVec 32) (hea : Canonical (pc + 7 + d.signExtend 64)) :
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let ea := pc + 7 + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 7 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x89#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 4 d, .write ea 8 ((f .GPR)[r]!)]) orc
      [⟨1, x⟩, ⟨1, 0x89#8⟩, ⟨1, b⟩, ⟨4, d⟩] f cycle := by
  intro r ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, r, ea])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | mem_close

end SafeJIT.X86

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem gc_add_fn_code : textCode ⊢ codeAt 0x404f30#64 gcAddFnCode := textCode_code (by decide +kernel)

theorem bytesOf_16' (w : BitVec 128) :
    bytesOf 16 w = bytesOf 8 (w.extractLsb' 0 64) ++ bytesOf 8 (w.extractLsb' 64 64) := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
macro "hfact" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  try first | rfl | decide | bv_omega))

theorem setXmm_lo (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  unfold setXmm; bv_decide
theorem setXmm_lo64 (z : BitVec 512) (v : BitVec 128) :
    (setXmm z v).extractLsb' 0 64 = v.extractLsb' 0 64 := by
  unfold setXmm; bv_decide

theorem slot_of_qword'' {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds xmalloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds gc_add_fn_spec := by
  replace hrip : f .RIP = 0x404f30#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  generalize hpp : Gr[7]! = p at *
  iintro Ht #HR #HΦ Hs Hos HS He HA HH Hty Hr Hb Hra K
  ihave #Hc := gc_add_fn_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 144) (b := sp - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 16) w0, show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 (sp - 8) w1]
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H1 writes (bytesOf 8 b0)
  all_goals try (rw [hs8])
  all_goals try (subst hb0; mside)
  rw [bytesOf_qword b0]
  xstep Hc; xstep Hc
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by hfact
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404f3e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = 16#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h3c : (f .GPR)[3]! = p := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hpp]
  have hk : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [h4c, h7c, show sp - 16 - 128 = sp - 144 by bv_omega] at M
  iapply M $$ Ht HR HΦ Hs Hos HS He HA H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs, Hos, HS, He⟩ H0
  subst hra1
  have gk : ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    refine (hk2 i ?_).trans (hk i hi)
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  have g3 : (f2 .GPR)[3]! = p := (hk2 3 (by decide)).trans h3c
  clear hk2 hk hgpr e1 hrip M h4c h7c h3c hs16
  generalize hG2 : f2 .GPR = G2 at *
  generalize hv : G2[0]! = v at *
  rw [show xmSize 16#64 = 16 from rfl]
  unfold mblock
  icases Hm with ⟨%hmb, Hhd, Hpad, B⟩
  unfold heapInv heapL gcSt
  icases HH with ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, ⟨%c, Hfn, #Hreg⟩, Hcnt, Hlim, Hstk, Hn, Hcap⟩
  rw [ptsN_eq_bytes 8 gcFnsA]
  xstep Hc (b := (0 : BitVec 8) + (0xc3 : BitVec 8))
  have hz1 : (f2 .ZMM)[0]!.extractLsb' 0 64 = p := by
    rw [hzmm]
    simp (disch := decide) only [vector_set!_getElem!_self, g3, setXmm_lo64]
    bv_decide
  clear hzmm
  xstep Hc with Hfn (b := (0 : BitVec 8) + (0x05 : BitVec 8))
    (d := (0 : BitVec 32) + (0x283a6 : BitVec 32)) (v := c)
  all_goals try (simp only [gcFnsA_x86] at hdat hfit ⊢; mside)
  have hz : (f2 .ZMM)[0]!.extractLsb' 0 128 = c ++ p := by
    rw [hzmm]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [setXmm_lo, hz1]
  clear hzmm
  xstep Hc with Hfn writes (bytesOf 8 v)
  all_goals try (simp only [gcFnsA_x86, hv] at hdat hfit huser ⊢; mside)
  have h0c : (f2 .GPR)[0]! = v := by rw [hgpr, hv]
  xstep Hc with B writes (bytesOf 16 (c ++ p)) (b := (0 : BitVec 8) + (0x00 : BitVec 8))
  all_goals try (rw [hv])
  all_goals try (erw [hz])
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 16) (by simp) (by decide) _
  xstep Hc with H1 (v := b0)
  all_goals try (rw [hgpr, h42, show sp - 16 + 8 = sp - 8 by bv_omega])
  all_goals try (rw [h42, show sp - 16 + 8 = sp - 8 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h42, show sp - 16 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h42]
      bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hb0] <;>
        exact gk _ (by decide)
  rw [bytesOf_16']
  ihave ⟨B0, B1⟩ := (bytesQ_append _ _ _).1 $$ B
  rw [show (c ++ p).extractLsb' 0 64 = p by bv_decide, show (c ++ p).extractLsb' 64 64 = c by bv_decide,
    bytesOf_length]
  ihave B0 := ptsN_of_bytes $$ B0
  ihave B1 := ptsN_of_bytes $$ B1
  ihave Hfn := ptsN_of_bytes $$ Hfn
  ihave H0 := slot_of_qword'' $$ H0
  rw [← bytesOf_qword b0]
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H1 := slots_of_ptsN $$ H1
  icases heap_fresh (n := 3) $$ Hm Hty with ⟨%hf, Hm, Hty⟩
  imod heap_ins hf $$ Hauth Hty Hr with ⟨Hauth, #Htyi, #Hro, Hmem⟩
  imod ptsN_persist 8 _ _ _ $$ B0 with #B0
  imod ptsN_persist 8 _ _ _ $$ B1 with #B1
  iapply K $$ %f2 %hret [Hs H0 H1 Hos HS He HA Hauth Hm Hmem Hb Ho Hfn Hcnt Hlim Hstk Hn Hcap] Hra
  dsimp only
  iframe Hos HS He HA
  isplitl [Hs H0 H1]
  · ihave Hs := slots_cat 16 1 (by bv_omega) $$ Hs H0
    iapply (slots_cat 17 1 (by bv_omega)) $$ Hs H1
  isplitl [Hauth Hm Hmem Hb Ho Hfn Hcnt Hlim Hstk Hn Hcap]
  · iexists _, L, (p :: FS)
    iframe Hauth Ho Hcnt Hlim Hstk Hn Hcap
    isplitl [Hm Hmem Hb]
    · iapply (BigSepM.bigSepM_insert hf).2
      iframe Hm
      unfold heapEnt; iframe Hro Hb
      isplitl [Hmem]; · iapply objMem_hpow; iexact Hmem
      simp only [gcBlk]; iempintro
    isplitr; · ipureintro; exact hok.fn hf
    iexists _; iframe Hfn
    rw [fnReg]; iexists c
    isplitr
    · ipureintro
      refine ⟨fun h => by rw [h] at hmb; simp at hmb, by omega, by omega⟩
    iframe B0 B1 Hreg
  · unfold objAt
    isplitl []; · ipureintro; exact hp
    iframe Htyi Hro

end heap

end SafeJIT.X86.Sep
