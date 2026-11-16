import SafeJITX86.Sep.HeapLemmas
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges
import SafeJITX86.BridgeMemAlu10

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
  [0x48, 0x8b, 0x05, 0xe1, 0xd3, 0x01, 0x00, 0x48, 0x89, 0x47, 0xf8, 0x48, 0x89, 0x3d, 0xd6, 0xd3,
   0x01, 0x00, 0x48, 0x83, 0x05, 0xa6, 0xd3, 0x01, 0x00, 0x01, 0xc3]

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

end heap

end SafeJIT.X86.Sep
