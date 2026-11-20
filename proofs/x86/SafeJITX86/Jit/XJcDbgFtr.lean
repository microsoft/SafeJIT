import SafeJITX86.Jit.XJcDbgBase

set_option linter.unusedSectionVars false

/-! # `jit_compile`'s `trace_jit` line of a failed compilation (`xjc_ftr`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
spec_holds xjc_ftr := by
  iintro #HC #HRo #Ho Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_ftt_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hc2 := xjd_ft_code $$ Ht
  ihave #O := xjd_ro 12 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 12)]
  generalize hG : g .GPR = G0 at *
  xstep Hc with O (v := ob.getD 12 0)
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hb
  case isFalse =>
    iapply K $$ %f [] Hs HW
    ipureintro; exact ⟨hcfg, hrip, by rw [hgpr]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  clear hzf hsf hpf hcf hof
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0, hsn⟩, #Hn, #Hs'⟩ := xjd_objAt_name $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xjd_ro_ft)) $$ HC
  rw [show (2056#64 : BitVec 64) = BitVec.ofNat 64 (8 * 257) from rfl]
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := 257) (by omega) (by omega)).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  xstep Hc2 with Hnb (v := nm)
  all_goals try (rw [h14]; mside)
  xstep Hc2 with Hpb (v := pe)
  all_goals try mside
  xstep Hc2
  xstep Hc2
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40be4f#64 := ⟨_, rfl⟩
  xstep Hc2 with Hr writes (bytesOf 8 ra)
  all_goals try (rw [hS])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; rfl
  have q6 : (f .GPR)[6]! = 0x4124f0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hA : xjdFtA.length = 24 := by decide +kernel
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := 257) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard) (pf := pm)
    (fs := xjdFt) (args := [nm]) (ss := [⟨nm, .discard, pn, s⟩]) hcfg hrip q4 hal
    (by omega) (by omega) q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_ft_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    (xjd_ft_fmt nm pn s hnm h0 hpn) (by rw [hA]; omega)
  rw [q6] at M
  ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
  · simp only [strsAt]; iframe Hs'
  iapply M $$ HC Hpe Hs HW HB HSs Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - - Hr
  rw [hra] at hrip1
  have k : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => (hk1 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have k4 : (f1 .GPR)[4]! = G0[4]! := by rw [h41, hS]; bv_omega
  clear hgpr hk1 h41
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc2
  iapply K $$ %f [] [Hs Hr] HW
  · ipureintro
    refine ⟨hcfg, hrip, ?_⟩
    rw [hgpr]
    exact ⟨k4, k 5 (by decide), k 12 (by decide), k 15 (by decide)⟩
  iapply (xjd_stk_ra (S := S) (K := 257) (by omega) (by omega)).2
  iframe Hs; iapply xjd_slot $$ Hr

end SafeJIT.X86.Sep
