import SafeJIT.X86.Jit.XCpDbgBase

set_option linter.unusedSectionVars false

/-! # `compile_pass`'s `trace_jit` line of a failed compilation (`xcp_ftr`) -/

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
spec_holds xcp_ftr := by
  iintro #HC #HRo #Ho Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hc := xcd_ft_code $$ Ht
  ihave #O := xcd_ro 12 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 12)]
  generalize hG : g .GPR = G0 at *
  xstep Hc with O (v := ob.getD 12 0)
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hb
  case isTrue =>
    iapply K $$ %f [] Hs HW
    ipureintro; exact ⟨hcfg, hrip, by rw [hgpr]; exact hS⟩
  clear hzf hsf hpf hcf hof
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0, hsn⟩, #Hn, #Hs'⟩ := xcd_objAt_name $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xcd_ro_ft)) $$ HC
  rw [show (2056#64 : BitVec 64) = BitVec.ofNat 64 (8 * 257) from rfl]
  ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := 257) (by omega) (by omega)).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
  xstep Hc with Hnb (v := nm)
  all_goals try (rw [h5]; mside)
  xstep Hc with Hpb (v := pe)
  all_goals try mside
  xstep Hc
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x411a1c#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [hS])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; rfl
  have q6 : (f .GPR)[6]! = 0x419c4c#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hA : xcdFtA.length = 24 := by decide +kernel
  have M := xcd_fprintf (E := E) (Φ := Φ) (K := 257) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard) (pf := pm)
    (fs := xcdFt) (args := [nm]) (ss := [⟨nm, .discard, pn, s⟩]) hcfg hrip q4 hal
    (by omega) (by omega) q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xcd_ft_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    (xcd_ft_fmt nm pn s hnm h0 hpn) (by rw [hA]; omega)
  rw [q6] at M
  ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
  · simp only [strsAt]; iframe Hs'
  iapply M $$ HC Hpe Hs HW HB HSs Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  clear hk1 h41
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  iapply K $$ %f [] Hs HW
  ipureintro
  exact ⟨hcfg, hrip, by rw [hgpr]; exact k4⟩

end SafeJIT.X86.Sep
