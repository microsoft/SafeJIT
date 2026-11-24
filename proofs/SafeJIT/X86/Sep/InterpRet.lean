/-
The interpreter's epilogue at `0x405995` (`RETURN`, and the return from the JIT): return RAX
from `vm_call_body`.
-/
import SafeJIT.X86.Sep.InterpOps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_ret {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x405995#64)
    (h4 : (f .GPR)[4]! = A.S - 120) :
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ valOk (HG := HG1) (f .GPR)[0]! -∗ slots A.a A.m -∗
      vbFr (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hR : (f .GPR)[0]! = r
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Hv Hm Hfr
  unfold vbFr vbSaved
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, ⟨S3, S5, S12, S13, S14, S15⟩, Hst,
    ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  unfold cdIs
  rw [ptsN_eq_bytes 4 cdA, ptsN_eq_bytes 8 (A.S - 0x30), ptsN_eq_bytes 8 (A.S - 0x28),
    ptsN_eq_bytes 8 (A.S - 0x20), ptsN_eq_bytes 8 (A.S - 0x18), ptsN_eq_bytes 8 (A.S - 0x10),
    ptsN_eq_bytes 8 (A.S - 8)]
  have hsub : BitVec.ofNat 32 (A.d + 1) - 1#32 = BitVec.ofNat 32 A.d := by
    have := hfx.d; bv_omega
  xstep Hc with HD writes (bytesOf 4 (BitVec.ofNat 32 A.d)) (v := BitVec.ofNat 32 (A.d + 1))
  all_goals vc_side (try rw [show (4444960#64 : Addr) = cdA from rfl])
  all_goals vc_side (try rw [hsub])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with S3 (v := A.Gr[3]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 : BitVec 64) = A.S - 0x30 by bv_omega])
  all_goals try mside
  xstep Hc with S5 (v := A.Gr[5]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 : BitVec 64) = A.S - 0x28 by bv_omega])
  all_goals try mside
  xstep Hc with S12 (v := A.Gr[12]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 : BitVec 64) = A.S - 0x20 by bv_omega])
  all_goals try mside
  xstep Hc with S13 (v := A.Gr[13]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 : BitVec 64) = A.S - 0x18 by bv_omega])
  all_goals try mside
  xstep Hc with S14 (v := A.Gr[14]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 0x10 by bv_omega])
  all_goals try mside
  xstep Hc with S15 (v := A.Gr[15]!)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = A.S - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := A.ra)
  all_goals try (rw [h4, show (A.S - 120 + 72#64 + 8 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = A.S by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hfx.pr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet A.Gr A.S A.ra f := by
    refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    · rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h0 : (f .GPR)[0]! = r := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hR]
  simp only [← ptsN_eq_bytes] at *
  ihave S3 := slots_of_ptsN $$ S3
  ihave S5 := slots_of_ptsN $$ S5
  ihave S12 := slots_of_ptsN $$ S12
  ihave S13 := slots_of_ptsN $$ S13
  ihave S14 := slots_of_ptsN $$ S14
  ihave S15 := slots_of_ptsN $$ S15
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hf := slots_of_ptsN $$ Hf
  ihave Hp := slots_of_ptsN $$ Hp
  ihave H50 := slots_of_ptsN $$ H50
  have hW := hfx.sl
  have hF : 15 ≤ vcW A.nj A.d := by unfold vcW vcF; omega
  have hal := hfx.al
  ihave Fr := slots_cat (vcW A.nj A.d - 15) 1 (by bv_omega) $$ Hst Ha
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1) 1 (by bv_omega) $$ Fr Hf
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1) 2 (by bv_omega) $$ Fr H68
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2) 1 (by bv_omega) $$ Fr Hp
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1) 1 (by bv_omega) $$ Fr H50
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1) 3 (by bv_omega) $$ Fr H48
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3) 1 (by bv_omega) $$ Fr S3
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1) 1 (by bv_omega) $$ Fr S5
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1 + 1) 1 (by bv_omega) $$ Fr S12
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S13
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S14
  ihave Fr := slots_cat (vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1 + 1 + 1 + 1 + 1) 1 (by bv_omega) $$ Fr S15
  rw [show vcW A.nj A.d - 15 + 1 + 1 + 2 + 1 + 1 + 3 + 1 + 1 + 1 + 1 + 1 + 1 = vcW A.nj A.d by omega]
  iapply K $$ %f %hret [Hv Hm Ht Hrs Fr HW HGl HJ HD] Hra
  unfold vcQ vmWorld cdIs
  iexists HG1
  rw [h0]
  iframe
  iexact Hv

set_option maxHeartbeats 8000000 in
theorem vb_return {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.RETURN := by
  vb_pre 0x405990#64
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hsm hpop
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Hok⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  rw [ptsN_eq_bytes 8 (A.a + _) v]
  have hal := hfx.fx.al
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Ht (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  simp only [← ptsN_eq_bytes]
  ihave Hv := vstk_slots (HG := HG1) $$ Hv
  ihave Ht := slots_of_ptsN $$ Ht
  ihave Hv := slots_cat (ls ++ st).length 1 (by simp) $$ Hv Ht
  ihave Hv := slots_cat ((ls ++ st).length + 1) n (by simp; bv_omega) $$ Hv Hsl
  rw [show (ls ++ st).length + 1 + n = A.m by simp; omega]
  have h0 : (f .GPR)[0]! = v := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have h4' : (f .GPR)[4]! = A.S - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  iapply vb_ret (HG0 := HG0) (HG1 := HG1) hfx hcfg hrip h4' $$ Hc [Hok] Hv Hfr
  rw [h0]; iexact Hok

end SafeJIT.X86.Sep
