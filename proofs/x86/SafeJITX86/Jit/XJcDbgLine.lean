import SafeJITX86.Jit.XJcDbgIns

set_option linter.unusedSectionVars false

/-! # `dump_jit`: an instruction's line (`0x40cc39` … `0x40cd84`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [SafeJIT.Holds fputc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40cd65` → `0x40cd84`: the line's newline; reload `start` (`r10d`), the code length (`eax`)
and `pc` (`r11`). -/
theorem xjd_nl {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe p : Addr} {fi : FnInfo}
    {K pc e : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cd65#64) (h4 : (f .GPR)[4]! = S) (h11 : (f .GPR)[11]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = pe) (h15 : (f .GPR)[15]! = p) (hL : fi.fc.len ≤ 65535)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40cd84#64 ∧ (f' .GPR)[4]! = S ∧
          (f' .GPR)[0]! = BitVec.ofNat 64 fi.fc.len ∧ (f' .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 e ∧
          (f' .GPR)[11]! = BitVec.ofNat 64 pc ∧
          (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = (f .GPR)[14]! ∧ (f' .GPR)[15]! = p⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe #Ho He H8 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave ⟨-, #O40, -, -⟩ := xjd_objAt_f $$ Ho
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  ihave ⟨%w, H8⟩ := xjd_unslot $$ H8
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try rw [h4]
  all_goals try rw [h11]
  all_goals try mside
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40cd77#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  iapply xjd_fputc (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    hcfg hrip q4 hK (by omega) q6 $$ HC Hpe Hs HW Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW
  rw [hra] at hrip1
  have ks : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => (hk1 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g13 := (ks 13 (by decide)).trans h13
  have g14 := ks 14 (by decide)
  have g15 := (ks 15 (by decide)).trans h15
  clear hgpr hk1 h41 ks q4 q6
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [g4]; pside)
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g15]; pside)
  all_goals try (rw [g15]; pside)
  xstep Hc with H8 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g4]; mside)
  all_goals try (rw [g4]; mside)
  ihave H8 := xjd_slot $$ H8
  iapply K $$ %f [] He H8 Hs HW
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  refine ⟨hcfg, hrip, g4, xjd_zx _ (by omega), ?_, by trivial, g13, g14, g15⟩
  apply BitVec.eq_of_toNat_eq; simp; try omega

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds xh_strategy_spec.Stmt] [SafeJIT.Holds disasm_insn_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40cc39` → `0x40cd84`: the line of the instruction `pc < len` (`r11 = pc`): `"  ;"`,
`disasm_insn`, the type feedback and strategy if the instruction collects feedback, `'\n'`. -/
theorem xjd_ins {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe p : Addr} {fi : FnInfo}
    {K nj pc e : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cc39#64) (h4 : (f .GPR)[4]! = S) (h11 : (f .GPR)[11]! = BitVec.ofNat 64 pc)
    (h13 : (f .GPR)[13]! = pe) (h15 : (f .GPR)[15]! = p) (hpc : pc < fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hd : 0 ≤ fi.fc.depthAt pc)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40cd84#64 ∧ (f' .GPR)[4]! = S ∧
          (f' .GPR)[0]! = BitVec.ofNat 64 fi.fc.len ∧ (f' .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 e ∧
          (f' .GPR)[11]! = BitVec.ofNat 64 pc ∧
          (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = (f .GPR)[14]! ∧ (f' .GPR)[15]! = p⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hpe #Ho He H8 H18 Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨#O32, -, -, #Hcode⟩ := xjd_objAt_f $$ Ho
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xjd_ro_semi)) $$ HC
  generalize hG : f .GPR = G0 at *
  have b11 : gpr32 f 11 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hG, h11]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [b11, xjd_zx pc (by omega)] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%w, H8⟩ := xjd_unslot $$ H8
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try rw [h4]
  all_goals try rw [h11]
  all_goals try mside
  -- fwrite("  ;", 1, 3, stderr)
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40cc58#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q1 : (f .GPR)[1]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  have q7 : (f .GPR)[7]! = 0x41251c#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hlen : (sb "  ;").length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide
  have M := xjd_fwrite (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dq := .discard) (pb := pm) (bs := sb "  ;") hcfg hrip q4 hK (by omega) q1 hlen hpm
  rw [q7] at M
  iapply M $$ HC Hpe Hs HW HB Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW -
  rw [hra] at hrip1
  have ks : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! ∨ i = 5 := fun i hi => by
    rw [hk1 i hi, hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inr rfl | exact Or.inl (by simp (disch := decide) only [vector_set!_getElem!_ne])
  have g5 : (f1 .GPR)[5]! = BitVec.ofNat 64 pc := by
    rw [hk1 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g13 : (f1 .GPR)[13]! = pe := ((ks 13 (by decide)).resolve_right (by decide)).trans h13
  have g14 : (f1 .GPR)[14]! = G0[14]! := (ks 14 (by decide)).resolve_right (by decide)
  have g15 : (f1 .GPR)[15]! = p := ((ks 15 (by decide)).resolve_right (by decide)).trans h15
  clear hgpr hk1 h41 ks q1 q4 q7 hlen M
  generalize hG1 : f1 .GPR = G1 at *
  -- disasm_insn(stderr, fn, pc)
  have b5 : gpr32 f1 5 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hG1, g5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [b5] at hgpr
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40cc65#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [g4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; rfl
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g13
  have q6 : (f .GPR)[6]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g15
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  iapply xjd_disasm (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (nj := nj)
    (fi := fi) hcfg hrip q4 hal hK hKd q7 q6 q2 hpc hd $$ HC HΦ Hpe Ho Hs HW Hg Hj Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs HW Hg Hj
  rw [hra] at hrip2
  have ks : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => (hk2 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have c4 : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have c5 := (ks 5 (by decide)).trans g5
  have c13 := (ks 13 (by decide)).trans g13
  have c14 := (ks 14 (by decide)).trans g14
  have c15 := (ks 15 (by decide)).trans g15
  clear hgpr hk2 h42 ks q2 q4 q6 q7 g4 g5 g13 g14 g15 b5
  generalize hG2 : f2 .GPR = G2 at *
  -- the opcode
  xstep Hc with O32 (v := fi.codeP)
  all_goals try (rw [c15]; mside)
  xstep Hc with H8 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [c4]; mside)
  all_goals try (rw [c4]; mside)
  xstep Hc with Hcode (v := fi.fc.code.getD pc 0)
  · exact (huser pc hpc).canonical
  · exact hdat.load1 hpc
  · simpa using hdat.readable hfit rfl (n := 1) (off := pc) hpc
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c4
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c5
  have r11 : (f .GPR)[11]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c13
  have r14 : (f .GPR)[14]! = G0[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c14
  have r15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c15
  clear hgpr c4 c5 c13 c14 c15
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  case isTrue =>
    ihave H8 := xjd_slot $$ H8
    iapply xjd_nl (E := E) (Φ := Φ) (pm := pm) (fi := fi) (K := K) (e := e) hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, r11]) (by rw [hgpr, r13]) (by rw [hgpr, r15]) hL hal hK hK1
      $$ HC Hpe Ho He H8 Hs HW
    iintro %f' %⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩ He H8 Hs HW
    iapply K $$ %f' [] He H8 H18 Hs HW Hg Hj
    ipureintro; rw [hgpr, r14] at h14'
    exact ⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩
  clear hzf hsf hpf hcf hof hb
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%b0, %l7, %hl7, H8a, H8b⟩ := xjd_w2b $$ H8
  obtain ⟨y, hy9⟩ : ∃ y : BitVec 8, (f .GPR)[9]!.setWidth 8 = y := ⟨_, rfl⟩
  rw [hgpr] at hy9
  simp (disch := decide) only [vector_set!_getElem!_self] at hy9
  xstep Hc with H8a writes (bytesOf 1 y)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [r4])
  all_goals try rw [r4]
  all_goals try rw [hy9]
  all_goals try xjd_side1
  have s4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r4
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r5
  have s11 : (f .GPR)[11]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r11
  have s13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r13
  have s14 : (f .GPR)[14]! = G0[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r14
  have s15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r15
  clear hgpr
  xstep Hc
  have hR : f .RIP = 0x40cd65#64 ∨ f .RIP = 0x40cc9b#64 := by
    rw [hrip]; repeat' split
    all_goals simp
  clear hrip
  rcases hR with hrip | hrip
  · ihave ⟨%w8, H8⟩ := xjd_b2w hl7 $$ [H8a H8b]
    · isplitl [H8a]
      · iexact H8a
      · iexact H8b
    ihave H8 := xjd_slot $$ H8
    iapply xjd_nl (E := E) (Φ := Φ) (pm := pm) (fi := fi) (K := K) (e := e) hcfg hrip
      (by rw [hgpr, s4]) (by rw [hgpr, s11]) (by rw [hgpr, s13]) (by rw [hgpr, s15]) hL hal hK hK1
      $$ HC Hpe Ho He H8 Hs HW
    iintro %f' %⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩ He H8 Hs HW
    iapply K $$ %f' [] He H8 H18 Hs HW Hg Hj
    ipureintro; rw [hgpr, s14] at h14'
    exact ⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩
  iapply xjd_fbk (E := E) (Φ := Φ) (pm := pm) (fi := fi) (K := K) hcfg hrip
    (by rw [hgpr, s4]) (by rw [hgpr, s13]) (by rw [hgpr, s5]) (by rw [hgpr, s11]) (by rw [hgpr, s15])
    hpc hL hl7 hal hK hK1 $$ HC HΦ Hpe Ho H8a H8b H18 Hs HW
  iintro %f4 %⟨hc4, hr4, h44, h114, h134, h144, h154⟩ H8 H18 Hs HW
  iapply xjd_nl (E := E) (Φ := Φ) (pm := pm) (fi := fi) (K := K) (e := e) hc4 hr4
    h44 h114 h134 h154 hL hal hK hK1 $$ HC Hpe Ho He H8 Hs HW
  iintro %f' %⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩ He H8 Hs HW
  iapply K $$ %f' [] He H8 H18 Hs HW Hg Hj
  ipureintro; rw [h144, hgpr, s14] at h14'
  exact ⟨hc', hr', h4', h0', h10', h11', h13', h14', h15'⟩

end SafeJIT.X86.Sep
