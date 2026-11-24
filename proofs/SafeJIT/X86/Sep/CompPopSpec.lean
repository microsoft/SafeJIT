/-
`emit_pop` on x86: the top-level `spec_holds emit_pop_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompPopMain

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds emit_pop_spec := by
  replace hrip : f .RIP = 0x402010#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x402010#64 popCode := cCtx_rt.trans (rtCtx_text.trans pop_code)
  have hTM : cCtx pm fa fn ⊢ codeAt 0x40acf0#64 mmoveCode := cCtx_rt.trans (rtCtx_text.trans mmove_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave #Hm := hTM $$ HC
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 24) 231 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S1⟩, Hs2⟩ := slots_succ.1 $$ Hs3
  ihave Hs2 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w1, S2⟩, Hs1⟩ := slots_succ.1 $$ Hs2
  ihave Hs1 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs1
  ihave ⟨⟨%w2, S3⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 24) w0, ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 8) w2]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c + 128#64)]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc])
  all_goals try (simp only [hc])
  all_goals try mside
  ihave ⟨%pc, %pd, %pt, %cap, %hok, HU⟩ := emAt_open $$ HE
  ihave ⟨Hlo, KU⟩ := xpp_emAtU_lastOp $$ HU
  rw [ptsN_eq_bytes 4 (s + 24680#64)]
  xstep Hc with Hlo (v := BitVec.ofInt 32 e.lastOp)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try pside
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have h3 : (f .GPR)[3]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have h0 : (f .GPR)[0]! = BitVec.signExtend 64 (BitVec.ofInt 32 e.lastOp) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG0 : f .GPR = G0 at *
  ihave HU := KU $$ Hlo
  ihave S1 := ptsN_of_bytes (n := 8) $$ S1
  ihave S2 := ptsN_of_bytes (n := 8) $$ S2
  ihave S3 := ptsN_of_bytes (n := 8) $$ S3
  have hn1' : e.lastOp = -1 → ¬ e.P1 := by rintro h ⟨l', hl', -⟩; omega
  have hn2' : e.lastOp = -1 → ¬ e.P2 := by rintro h ⟨p', -, hl', -⟩; omega
  rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl, -⟩ | ⟨l, hl, hll, hld, hls⟩
  · rw [hl, xcs_sext_m1] at h0
    have hc0 : gpr32 f 0 = -1#32 := by rw [gpr32, hG0, h0]; decide
    xstep Hc
    xstep Hc
    rw [hc0, if_pos (by decide)] at hrip
    have hc0' : gpr32 f 0 = -1#32 := by rw [gpr32, hgpr, h0]; decide
    xstep Hc
    xstep Hc
    rw [hc0', if_pos (by decide)] at hrip
    ihave HE := emAt_close hok $$ HU
    rw [xemitPop_pop (hn1' hl) (hn2' hl)]
    try rw [← ptsN_eq_bytes 8 (c + 128#64) s]
    iapply xpp_tail' hpr' hcfg hrip (by intro i _; rw [hgpr]) h4 h7 hr hal hsl hs1
      $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  have hl16 : l < 2 ^ 16 := by have := hok.1.2.2.2.1; omega
  have hb16 : e.barrier < 2 ^ 16 := hok.1.2.2.2.2.2.2
  rw [hl, xcs_sext_ofNat32 hl16] at h0
  have hc0 : gpr32 f 0 = BitVec.ofNat 32 l := by
    rw [gpr32, hG0, h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [hc0] at hrip
  by_cases hl2 : l ≤ 2
  · rw [if_pos ((xpp_sle (b := 2) hl16 (by decide)).2 hl2)] at hrip
    have hc0' : gpr32 f 0 = BitVec.ofNat 32 l := by
      rw [gpr32, hgpr, h0]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    xstep Hc
    have hmsb : (BitVec.ofNat 32 l).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega
    rw [hc0', hmsb, if_neg (by decide)] at hrip
    xstep Hc
    have hn1 : ¬ e.P1 := by rintro ⟨l', hl', h3', -⟩; omega
    xpp_go2
  rw [if_neg (fun h => hl2 ((xpp_sle (b := 2) hl16 (by decide)).1 h))] at hrip
  xstep Hc
  have hc5 : gpr32 f 5 = BitVec.ofNat 32 (l - 2) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h0]
    exact xpp_lm2 (by omega) hl16
  ihave ⟨Hbar, KU⟩ := xpp_emAtU_barrier $$ HU
  rw [ptsN_eq_bytes 4 (s + 24688#64)]
  xstep Hc with Hbar (v := BitVec.ofNat 32 e.barrier)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
  all_goals try (simp only [h3])
  all_goals try pside
  ihave HU := KU $$ Hbar
  xstep Hc
  rw [hc5] at hrip
  by_cases hbl : l - 2 ≤ e.barrier
  · rw [if_pos ((xpp_sle (by omega) hb16).2 hbl)] at hrip
    have hn1 : ¬ e.P1 := by rintro ⟨l', hl', -, hb', -⟩; omega
    xpp_go2
  rw [if_neg (fun h => hbl ((xpp_sle (by omega) hb16).1 h))] at hrip
  try rw [← ptsN_eq_bytes 8 (c + 128#64) s]
  iapply xpp_m3 hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h0]; exact xpp_lm2' (by omega) hl16)
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by simp)))
    hal hsl hs1 hI hok hl hl16 (by omega) (by omega) $$ Hc Hm HC HΦ HV Hs HW S1 S2 S3 Hfs HU Hra K

end main

end SafeJIT.X86.Sep
