import SafeJITX86.Jit.XJcDbgRow

set_option linter.unusedSectionVars false

/-! # `dump_jit`: an instruction's line (`0x40cc39` … `0x40cd84`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem xjd_nmA (j : Nat) (hj : j < 5) :
    BitVec.ofNat 64 j <<< 3#2 + 4274560#64 = 0x413980#64 + BitVec.ofNat 64 (8 * j) := by
  have h : ∀ x : BitVec 64, x < 8#64 → x <<< 3#2 + 4274560#64 = 0x413980#64 + x * 8#64 := by
    intro x; bv_decide
  rw [h _ (by rw [BitVec.lt_def]; simp; omega)]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xjd_ne5 (j : Nat) (hj : j < 5) :
    BitVec.ofBool (BitVec.ofNat 64 j + 1#64 - 5#64 == 0) = 0#1 ↔ j + 1 ≠ 5 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

omit G HG in
theorem xjd_sep (c : Prop) [Decidable c] : ∃ (A : Addr) (s : List Byte),
    (if c then (0x412119#64 : Addr) else 0x412397#64) = A ∧ RoHas A (s ++ [0]) ∧ 0 ∉ s ∧ A ≠ 0 ∧
      s.length ≤ 1 := by
  split
  · exact ⟨_, _, rfl, xjd_ro_com, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, xjd_ro_emp, by decide, by decide, by decide⟩

variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40ccf0` → `0x40cd21`: the name of the feedback bit `j`, if set in `ebx` (`r12 = j`). -/
theorem xjd_fb1 {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe : Addr} {K j : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ccf0#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j) (hj : j < 5)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40cd21#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = (f .GPR)[5]! ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 j ∧
          (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = (f .GPR)[14]! ∧ (f' .GPR)[15]! = (f .GPR)[15]!⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HT := (rtCtx_ro.trans (xjd_tbl xjd_ro_nm j (by simp [xjdNm]; omega))) $$ HC
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  case isTrue =>
    iapply K $$ %f [] Hs HW
    ipureintro; rw [hgpr]; exact ⟨hcfg, hrip, h4, rfl, h12, h13, rfl, rfl⟩
  clear hzf hsf hpf hcf hof hb
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with HT (v := xjdNm.getD j 0)
  all_goals try rw [h12, xjd_nmA j hj]
  · have := (huser 0 (by simp)).canonical
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact hdat.loadW hfit
  · have := hdat.readable hfit hpm (n := 8) (off := 0) (by simp)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  obtain ⟨A, s1, hA, hs1, h01, hA0, hs1l⟩ := xjd_sep (BitVec.ofBool (BitVec.setWidth 8 G0[9]! == 0) = 1#1)
  rw [hA] at hgpr
  obtain ⟨hns, hn0, -, hnz⟩ := xjd_ro_nmS j hj
  ihave #HS1 := (rtCtx_ro.trans (roImg_bytes hs1)) $$ HC
  ihave #HS2 := (rtCtx_ro.trans (roImg_bytes hns)) $$ HC
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xjd_ro_ss)) $$ HC
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40cd1e#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x41252d#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  have q2 : (f .GPR)[2]! = A := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q1 : (f .GPR)[1]! = xjdNm.getD j 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xjd_ss_fmt A (xjdNm.getD j 0) pm pm s1 (xjdNmS.getD j []) hA0 hnz hpm hpm h01 hn0
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dqf := .discard) (pf := pm) (fs := xjdSsF) (args := [A, xjdNm.getD j 0])
    (ss := [⟨A, .discard, pm, s1⟩, ⟨xjdNm.getD j 0, .discard, pm, xjdNmS.getD j []⟩])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_ss_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2)
      (by rw [hR.2.1 3 (by decide) (by decide)]; exact q1))
    hV (by have := (xjd_ro_nmS j hj).2.2.1; omega)
  rw [q6] at M
  iapply M $$ HC Hpe Hs HW HF [] Hr
  · simp only [strsAt]; iframe HS1; iframe HS2
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have ks : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => (hk1 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  clear hgpr hk1 h41
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  iapply K $$ %f [] Hs HW
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne]
  exact ⟨hcfg, hrip, k4, ks 5 (by decide), (ks 12 (by decide)).trans h12, (ks 13 (by decide)).trans h13,
    ks 14 (by decide), ks 15 (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40cd21` → `0x40cd2b`: the feedback bits `j + 1 … 4` (`r12 = j`). -/
theorem xjd_fbI {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe : Addr} {K j : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cd21#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j) (hj : j < 5)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40cd2b#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = (f .GPR)[5]! ∧
          (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = (f .GPR)[14]! ∧ (f' .GPR)[15]! = (f .GPR)[15]!⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, 5 - j = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f j with
  | ind n IH =>
  iintro #HC #Hpe Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [h12, xjd_ne5 j hj] at hb
  case isFalse =>
    iapply K $$ %f [] Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, h4, by trivial, h13, by trivial, by trivial⟩
  clear hzf hsf hpf hcf hof
  have g12 : (f .GPR)[12]! = BitVec.ofNat 64 (j + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h12]; bv_omega
  have g4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  iapply xjd_fb1 (j := j + 1) hcfg hrip g4 g13 g12 (by omega) hal hK hK1 $$ HC Hpe Hs HW
  iintro %f1 %⟨hc1, hr1, h41, h51, h121, h131, h141, h151⟩ Hs HW
  iapply IH _ (by omega : 5 - (j + 1) < n) (f := f1) (j := j + 1) hc1 hr1 h41 h131 h121 (by omega) rfl
    $$ HC Hpe Hs HW
  iintro %f2 %⟨hc2, hr2, h42, h52, h132, h142, h152⟩ Hs HW
  iapply K $$ %f2 [] Hs HW
  ipureintro
  rw [h51, h141, h151, hgpr] at *
  simp (disch := decide) only [vector_set!_getElem!_ne] at h52 h142 h152
  exact ⟨hc2, hr2, h42, h52, h132, h142, h152⟩

end SafeJIT.X86.Sep
