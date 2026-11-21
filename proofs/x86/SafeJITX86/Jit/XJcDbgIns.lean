import SafeJITX86.Jit.XJcDbgRow

set_option linter.unusedSectionVars false

/-! # `dump_jit`: an instruction's line (`0x410139` … `0x410284`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem xjd_nmA (j : Nat) (hj : j < 5) :
    BitVec.ofNat 64 j <<< 3#2 + 4299680#64 = 0x419ba0#64 + BitVec.ofNat 64 (8 * j) := by
  have h : ∀ x : BitVec 64, x < 8#64 → x <<< 3#2 + 4299680#64 = 0x419ba0#64 + x * 8#64 := by
    intro x; bv_decide
  rw [h _ (by rw [BitVec.lt_def]; simp; omega)]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xjd_ne5 (j : Nat) (hj : j < 5) :
    BitVec.ofBool (BitVec.ofNat 64 j + 1#64 - 5#64 == 0) = 0#1 ↔ j + 1 ≠ 5 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

omit G HG in
theorem xjd_sep (c : Prop) [Decidable c] : ∃ (A : Addr) (s : List Byte),
    (if c then (0x4197f9#64 : Addr) else 0x4197f8#64) = A ∧ RoHas A (s ++ [0]) ∧ 0 ∉ s ∧ A ≠ 0 ∧
      s.length ≤ 1 := by
  split
  · exact ⟨_, _, rfl, xjd_ro_com, by decide, by decide, by decide⟩
  · exact ⟨_, _, rfl, xjd_ro_emp, by decide, by decide, by decide⟩

omit G HG in
theorem xjd_stA (t : Nat) (ht : t ≤ 5) :
    BitVec.ofNat 64 t <<< 3#2 + 4299808#64 = 0x419c20#64 + BitVec.ofNat 64 (8 * t) := by
  have h : ∀ x : BitVec 64, x < 8#64 → x <<< 3#2 + 4299808#64 = 0x419c20#64 + x * 8#64 := by
    intro x; bv_decide
  rw [h _ (by rw [BitVec.lt_def]; simp; omega)]
  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xjd_cltq {x : BitVec 64} {t : Nat} (ht : t ≤ 5) (h : x.setWidth 32 = BitVec.ofNat 32 t) :
    BitVec.signExtend 64 (x.setWidth 32) = BitVec.ofNat 64 t := by
  rw [h, BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option hygiene false in
/-- `pside` for a one-byte access. -/
macro "xjd_side1" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (n := 1) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (off := 0) (n := 1) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)

/-- A word as its low byte and the 7 bytes above it. -/
theorem xjd_w2b {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ ∃ (b : BitVec 8) (l : List Byte),
    ⌜l.length = 7⌝ ∗ bytesAt a rwPerm (bytesOf 1 b) ∗ bytesAt (a + 1#64) rwPerm l := by
  obtain ⟨b, hb⟩ := bytesOf_surj (n := 1) (bs := (bytesOf 8 w).take 1) (by simp)
  have e : bytesOf 8 w = bytesOf 1 b ++ (bytesOf 8 w).drop 1 := by rw [hb, List.take_append_drop]
  have e1 : a + BitVec.ofNat 64 (bytesOf 1 b).length = a + 1#64 := by simp
  iintro H
  rw [e]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  rw [e1]
  iexists b, (bytesOf 8 w).drop 1
  iframe H1 H2
  ipureintro; simp

theorem xjd_b2w {a : Addr} {b : BitVec 8} {l : List Byte} (hl : l.length = 7) :
    bytesAt a rwPerm (bytesOf 1 b) ∗ bytesAt (a + 1#64) rwPerm l ⊢
      ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  have e : a + 1#64 = a + BitVec.ofNat 64 (bytesOf 1 b).length := by simp
  rw [e]
  iintro ⟨H1, H2⟩
  ihave H := (bytesQ_append (bytesOf 1 b) l a).2 $$ [H1 H2]
  · iframe H1; iexact H2
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bytesOf 1 b ++ l) (by simp [hl])
  rw [← hw]
  iexists w; iexact H

/-- The fields of a function `dump_jit` reads. -/
theorem xjd_objAt_f {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ bytesQ (p + 32#64) .discard rwPerm (bytesOf 8 fi.codeP) ∗
      bytesQ (p + 40#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 fi.fc.len)) ∗
      bytesQ (p + 80#64) .discard rwPerm (bytesOf 8 fi.fbP) ∗ bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold objAt objRo objRest fnRo
  simp only [ptsN_eq_bytes]
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, H40, -, -, -, -, H80, Hc, -⟩, -⟩
  iframe H32 H40 H80 Hc

variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4101f0` → `0x410221`: the name of the feedback bit `j`, if set in `ebx` (`r12 = j`). -/
theorem xjd_fb1 {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe : Addr} {K j : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4101f0#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j) (hj : j < 5)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410221#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = (f .GPR)[5]! ∧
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
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x41021e#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x4198b1#64 := by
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
/-- `0x410221` → `0x41022b`: the feedback bits `j + 1 … 4` (`r12 = j`). -/
theorem xjd_fbI {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe : Addr} {K j : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410221#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 j) (hj : j < 5)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x41022b#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = (f .GPR)[5]! ∧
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

variable [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds xh_strategy_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x41019b` → `0x410265`: the type feedback of the instruction `pc` and its strategy
(`r11 = rbp = pc`, `r15 = p`; the low byte of `0x8(%rsp)` was just stored). -/
theorem xjd_fbk {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pe p : Addr} {fi : FnInfo}
    {K pc : Nat} {b : BitVec 8} {l7 : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x41019b#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h11 : (f .GPR)[11]! = BitVec.ofNat 64 pc)
    (h15 : (f .GPR)[15]! = p) (hpc : pc < fi.fc.len) (hL : fi.fc.len ≤ 65535) (hl7 : l7.length = 7)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 1 b) -∗ bytesAt (S + 8#64 + 1#64) rwPerm l7 -∗
      slots (S + 0x18#64) 1 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410265#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[11]! = BitVec.ofNat 64 pc ∧
          (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = (f .GPR)[14]! ∧ (f' .GPR)[15]! = p⌝ -∗
        slots (S + 8#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hpe #Ho H8a H8b H18 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨#O32, -, #O80, #Hcode⟩ := xjd_objAt_f $$ Ho
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xjd_ro_fbk)) $$ HC
  generalize hG : f .GPR = G0 at *
  ihave ⟨%w18, H18⟩ := xjd_unslot $$ H18
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with H18 writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try rw [h4]
  all_goals try rw [h11]
  all_goals try mside
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x4101b7#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q1 : (f .GPR)[1]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  have q7 : (f .GPR)[7]! = 0x4198a4#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hlen : (sb "   feedback=").length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide
  have M := xjd_fwrite (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dq := .discard) (pb := pm) (bs := sb "   feedback=") hcfg hrip q4 hK (by omega) q1 hlen hpm
  rw [q7] at M
  iapply M $$ HC Hpe Hs HW HB Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW -
  rw [hra] at hrip1
  have ks : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => (hk1 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g5 := (ks 5 (by decide)).trans h5
  have g13 := (ks 13 (by decide)).trans h13
  have g14 := ks 14 (by decide)
  have g15 := (ks 15 (by decide)).trans h15
  clear hgpr hk1 h41 ks q1 q4 q7 hlen M
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with H18 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [g4]; mside)
  xstep Hc with O80 (v := fi.fbP)
  all_goals try (rw [g15]; mside)
  xstep Hc
  xstep Hc
  ihave ⟨%fb, %hfb, HFb, HWc⟩ := xjd_rtWorld_fb $$ Ho HW
  xstep Hc with HFb (v := fb.getD pc 0)
  · exact (huser pc (by omega)).canonical
  · exact hdat.load1 (by omega)
  · simpa using hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  ihave HW := HWc $$ HFb
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x4101d2#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [g4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; rfl
  have q6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g13
  iapply xjd_fputc (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    hcfg hrip q4 hK (by omega) q6 $$ HC Hpe Hs HW Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs HW
  rw [hra] at hrip2
  have ks : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = G1[i]! := fun i hi hi' => (hk2 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have g5' := (ks 5 (by decide) (by decide)).trans g5
  have g13' := (ks 13 (by decide) (by decide)).trans g13
  have g14' := (ks 14 (by decide) (by decide)).trans g14
  have g15' := (ks 15 (by decide) (by decide)).trans g15
  clear hgpr hk2 h42 ks q4 q6 g4 g5 g13 g14 g15
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with H18 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [g4']; mside)
  xstep Hc with H8a (v := b)
  all_goals try (rw [g4']; xjd_side1)
  xstep Hc
  xstep Hc
  ihave H8 : (∃ w : BitVec 64, bytesAt (S + 8#64) rwPerm (bytesOf 8 w)) $$ [H8a H8b]
  · iapply xjd_b2w hl7; isplitl [H8a]
    · iexact H8a
    · iexact H8b
  ihave ⟨%w8, H8⟩ := H8
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try rw [g4']
  all_goals try mside
  xstep Hc
  have e4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4'
  have e5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5'
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_self]); try rfl
  have e13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13'
  have e14 : (f .GPR)[14]! = G0[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g14'
  have e15 : (f .GPR)[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g15'
  iapply xjd_fb1 (E := E) (Φ := Φ) (pm := pm) (K := K) (j := 0) hcfg hrip e4 e13 e12 (by decide)
    hal hK hK1 $$ HC Hpe Hs HW
  iintro %f3 %⟨hcfg3, hrip3, h43, h53, h123, h133, h143, h153⟩ Hs HW
  iapply xjd_fbI (E := E) (Φ := Φ) (pm := pm) (K := K) (j := 0) hcfg3 hrip3 h43 h133 h123 (by decide)
    hal hK hK1 $$ HC Hpe Hs HW
  iintro %f4 %⟨hcfg4, hrip4, h44, h54, h134, h144, h154⟩ Hs HW
  rw [h53, e5] at h54
  rw [h143, e14] at h144
  rw [h153, e15] at h154
  clear hgpr e4 e5 e12 e13 e14 e15 h43 h53 h123 h133 h143 h153 hcfg3 hrip3
  clear g4' g5' g13' g14' g15'
  generalize hG4 : f4 .GPR = Gb at *
  -- fputc('}')
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410238#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (rw [h44])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h44])
  all_goals try (subst hra2; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h44]; rfl
  have q6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h134
  iapply xjd_fputc (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra2)
    hcfg hrip q4 hK (by omega) q6 $$ HC Hpe Hs HW Hr
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs HW
  rw [hra2] at hrip5
  have ks5 : ∀ i ∈ calleeSaved, i ≠ 3 → (f5 .GPR)[i]! = Gb[i]! := fun i hi hi' => (hk5 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f5 .GPR)[4]! = S := by rw [h45]; bv_omega
  have g5 := (ks5 5 (by decide) (by decide)).trans h54
  have g13 := (ks5 13 (by decide) (by decide)).trans h134
  have g14 := (ks5 14 (by decide) (by decide)).trans h144
  have g15 := (ks5 15 (by decide) (by decide)).trans h154
  clear hgpr hk5 h45 ks5 q4 q6 h44 h54 h134 h144 h154
  generalize hG5 : f5 .GPR = Gc at *
  -- strategy(fb, code, pc)
  xstep Hc with O80 (v := fi.fbP)
  all_goals try (rw [g15]; mside)
  xstep Hc with O32 (v := fi.codeP)
  all_goals try (rw [g15]; mside)
  have b5 : gpr32 f 5 = BitVec.ofNat 32 pc := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  ihave ⟨%fb', %hfb', HFb, HWc⟩ := xjd_rtWorld_fb $$ Ho HW
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410247#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (rw [g4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g4])
  all_goals try (subst hra3; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; rfl
  have q6 : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [b5]; apply BitVec.eq_of_toNat_eq; simp
  iapply xjd_strat (E := E) (Φ := Φ) (pm := pm) (S := S) (ra := ra3) (fi := fi) (fb := fb') (pc := pc)
    hcfg hrip q4 hal (by omega) q7 q6 q2 hpc hfb' (by omega) $$ HC HΦ Hcode HFb Hr
  iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, ⟨t, ht, ht0⟩, hko6⟩ HFb Hr
  rw [hra3] at hrip6
  ihave HW := HWc $$ HFb
  ihave Hr := xjd_slot $$ Hr
  ihave Hs : slots (S - BitVec.ofNat 64 (8 * K)) K $$ [Hs Hr]
  · iapply (xjd_stk_ra (S := S) (K := K) (by omega) hK).2
    isplitl [Hs]
    · iexact Hs
    · iexact Hr
  have ks6 : ∀ i ∈ calleeSaved, i ≠ 3 → (f6 .GPR)[i]! = Gc[i]! := fun i hi hi' => (hk6 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4' : (f6 .GPR)[4]! = S := by rw [h46]; bv_omega
  have g13' := (ks6 13 (by decide) (by decide)).trans g13
  have g14' := (ks6 14 (by decide) (by decide)).trans g14
  have g15' := (ks6 15 (by decide) (by decide)).trans g15
  clear hgpr hk6 h46 ks6 hko6 q2 q4 q6 q7 g4 g5 g13 g14 g15
  generalize hG6 : f6 .GPR = Gd at *
  -- fprintf(stderr, " -> %s", strategy_names[t])
  ihave #HT := (rtCtx_ro.trans (xjd_tbl xjd_ro_st t (by simp [xjdSt]; omega))) $$ HC
  obtain ⟨hsS, hs0, hsl, hsz⟩ := xjd_ro_stS t (by omega)
  ihave #HS1 := (rtCtx_ro.trans (roImg_bytes hsS)) $$ HC
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xjd_ro_ar)) $$ HC
  xstep Hc
  xstep Hc
  have c0 : BitVec.signExtend 64 (gpr32 f 0) = BitVec.ofNat 64 t := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact xjd_cltq ht ht0
  xstep Hc
  xstep Hc with HT (v := xjdSt.getD t 0)
  all_goals try rw [c0, xjd_stA t ht]
  · have := (huser 0 (by simp)).canonical
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact hdat.loadW hfit
  · have := hdat.readable hfit hpm (n := 8) (off := 0) (by simp)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x410260#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra4)
  all_goals try (rw [g4'])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g4'])
  all_goals try (subst hra4; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4']; rfl
  have q6 : (f .GPR)[6]! = 0x4198b6#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g13'
  have q2 : (f .GPR)[2]! = xjdSt.getD t 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xjd_ar_fmt (xjdSt.getD t 0) pm (xjdStS.getD t []) hsz hpm hs0
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra4)
    (dqf := .discard) (pf := pm) (fs := xjdArF) (args := [xjdSt.getD t 0])
    (ss := [⟨xjdSt.getD t 0, .discard, pm, xjdStS.getD t []⟩])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_ar_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    hV (by omega)
  rw [q6] at M
  iapply M $$ HC Hpe Hs HW HF [] Hr
  · simp only [strsAt]; iframe HS1
  iintro %f7 %⟨hcfg7, hrip7, h47, hk7⟩ Hs HW - -
  rw [hra4] at hrip7
  have ks7 : ∀ i ∈ calleeSaved, i ≠ 3 → (f7 .GPR)[i]! = Gd[i]! := fun i hi hi' => (hk7 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have k4 : (f7 .GPR)[4]! = S := by rw [h47]; bv_omega
  have k13 := (ks7 13 (by decide) (by decide)).trans g13'
  have k14 := (ks7 14 (by decide) (by decide)).trans g14'
  have k15 := (ks7 15 (by decide) (by decide)).trans g15'
  clear hgpr hk7 h47 ks7 q2 q4 q6 q7 g4' g13' g14' g15' M
  generalize hG7 : f7 .GPR = Ge at *
  xstep Hc with H8 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [k4]; mside)
  ihave H8 := xjd_slot $$ H8
  ihave H18 : slots (S + 0x18#64) 1 $$ [H18]
  · iapply xjd_slot; iexact H18
  iapply K $$ %f [] H8 H18 Hs HW
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  exact ⟨hcfg, hrip, k4, by trivial, k13, k14, k15⟩

end SafeJIT.X86.Sep
