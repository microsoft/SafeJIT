import SafeJITX86.Jit.XJcEntA

/-! # The entry of `jit_compile`, part B

The four `xmalloc`s (`pc_map`, `stype`, `ssrc`, `ltype`) and `forget_all`
(`0x40e7af` → `0x40e819`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS]
variable [SafeJIT.Holds xmalloc_spec.Stmt] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds xh_forget_all_spec.Stmt]

/-- `xmalloc` entered from a `call` with the return address at `S - 8`. -/
theorem xje_xm {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra : Addr} {os : OS} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406160#64) (h4 : (f .GPR)[4]! = S - 8#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 136#64) 16 -∗ xjOs os -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = ra ∧ (g .GPR)[4]! = S ∧ ∀ i ∈ calleeSaved, (g .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        mblock (g .GPR)[0]! (xmSize (f .GPR)[7]!) (List.replicate (xmSize (f .GPR)[7]!) 0) -∗
        slots (S - 136#64) 16 -∗ xjOs os -∗ ptsN (S - 8#64) (.own 1) rwPerm 8 ra -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ Hm Hos HW K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  ihave #Hrt := (@SafeJIT.X86.Sep.rtCtx_rt G pm) $$ HC
  ihave %hpm := (@SafeJIT.X86.Sep.rtCtx_pm G pm) $$ HC
  unfold xjOs
  icases Hos with ⟨Hos, Hst, Her, HA⟩
  rw [bytesOf_qword]
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]) rfl hpm
  rw [h4, show S - 8#64 - 128 = S - 136#64 by bv_omega] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨HR, HA, Hm, Hos, Hst, Her⟩ HW
  rw [← bytesOf_qword, ← ptsN_eq_bytes]
  iapply K $$ %f2 %⟨hc2, hr2, by rw [h42]; bv_omega, hk2⟩ HR Hm [Hos Hst Her HA] HW
  iframe

set_option hygiene false in
macro "xjeq" : tactic => `(tactic| first | (xjnq) | (rw [hgpr]))

theorem xje_xms (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) : xmSize (BitVec.ofNat 64 n) = n := by
  unfold xmSize
  rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  simp; omega

theorem xje_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xje_cm (n : Nat) (hn : n ≤ 65535) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (if BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 then 1#32 else BitVec.ofNat 32 n))) =
    BitVec.ofNat 64 (max n 1) := by
  by_cases h : n = 0
  · subst h; decide
  · have h1 : (BitVec.ofNat 32 n == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h2
      have := congrArg BitVec.toNat h2; simp at this; omega
    rw [h1, if_neg (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
      xje_sx _ (by omega), show max n 1 = n by omega]

theorem xje_fnms1 {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜1 ≤ fi.fc.maxStack⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.2.2.2.2.2.2.2.2.1

theorem xje_fnms {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo; iintro ⟨-, -, -, H, -⟩; iexact H

theorem xje_fnnl {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo; iintro ⟨-, -, H, -⟩; iexact H

set_option maxHeartbeats 8000000 in
theorem xje_a1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S p : Addr} {os : OS} {pm : Perm}
    {fi : FnInfo} {i : Jit.JIn} (hfc : i.fc = fi.fc) (hcfg : Cfg g) (hrip : g .RIP = 0x40e7af#64) (h4 : (g .GPR)[4]! = S)
    (h14 : (g .GPR)[14]! = p) (h13 : (g .GPR)[13]! = 0x419bd0#64) (h15 : (g .GPR)[15]! = 0x419be8#64)
    (hS : S.toNat % 16 = 0) (hS2 : 2056 ≤ S.toNat) (hS3 : S.toNat + 504 < 2 ^ 64)
    (hl1 : 1 ≤ fi.fc.len) (hl2 : fi.fc.len ≤ 65535) (hms : fi.fc.maxStack ≤ 30001)
    (hnl : fi.fc.nlocals ≤ 65535) :
    ⊢ codeAt 0x40e780#64 xjeCA -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ xjOs os -∗
      ptsN (S + 0x60#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x68#64) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 0 -∗ ptsN (S + 0x74#64) (.own 1) rwPerm 4 0 -∗
      ptsN (S + 0x78#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x80#64) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 0x88#64) (.own 1) rwPerm 4 0 -∗ ptsN (S + 0x8c#64) (.own 1) rwPerm 4 0 -∗
      ptsN (S + 0x90#64) (.own 1) rwPerm 4 0 -∗ ptsN (S + 0x94#64) (.own 1) rwPerm 4 0 -∗
      bytesAt (S + 0x98#64) rwPerm (List.replicate 256 0) -∗
      ptsN (S + 0x198#64) (.own 1) rwPerm 4 0 -∗ ptsN (S + 0x19c#64) (.own 1) rwPerm 4 0 -∗
      ptsN (S + 0x1a0#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x1a8#64) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 0x1b0#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x1b8#64) (.own 1) rwPerm 1 0 -∗
      (∀ g' pmp, ⌜Cfg g' ∧ g' .RIP = 0x40e819#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[14]! = p ∧
          (g' .GPR)[13]! = 0x419bd0#64 ∧ (g' .GPR)[15]! = 0x419be8#64 ∧ (g' .GPR)[3]! = 0#64 ∧
          (g' .GPR)[12]! = 0#64⌝ -∗
        slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ xjOs os -∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec Jit.forgetAll i (Jit.initState i)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hfn Hm Hr Hos P60 P68 P70 P74 P78 P80 P88 P8c P90 P94 P98 P198 P19c P1a0 P1a8 P1b0 P1b8 K
  ihave #Hl := xjn_fnlen $$ Hfn
  ihave #Hms := xje_fnms $$ Hfn
  ihave #Hnl := xje_fnnl $$ Hfn
  ihave %hms1 := xje_fnms1 $$ Hfn
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc with Hl (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [h14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  have a4 : (f .GPR)[4]! = S := by xjnq; exact h4
  have a14 : (f .GPR)[14]! = p := by xjnq; exact h14
  have a13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact h13
  have a15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact h15
  have a7 : (f .GPR)[7]! = BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.len) := by xjnq
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x60#64) 0]
  xstep Hc with P60 writes (bytesOf 8 p)
  all_goals try (rw [a4])
  all_goals try (rw [a14])
  all_goals try mside
  xstep Hc
  have b4 : (f .GPR)[4]! = S := by xjnq; exact a4
  have b14 : (f .GPR)[14]! = p := by xjnq; exact a14
  have b13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact a13
  have b15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact a15
  have b7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.len) := by
    xjnq; rw [a7]; exact xjn_rdi4 _ hl2
  clear hzf hsf hpf hcf hof hzmm hpost4
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e7c1#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [b4])
  all_goals try (rw [show G2[4]! - 8 = S - 8#64 by rw [b4]])
  all_goals try (subst hra1; mside)
  have M := xje_xm (E := E) (Φ := Φ) (S := S) (ra := ra1) (os := os) (pm := pm) hcfg (by rw [hrip]) (by xjnq; rw [b4]; rfl)
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.len) := by xjnq; exact b7
  rw [k7, xje_xms _ (by omega) (by omega)] at M
  iapply M $$ HC HΦ Hm Hos HW
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hpmp Hm Hos HW
  have cs : ∀ i ∈ calleeSaved, (g1 .GPR)[i]! = G2[i]! := by
    intro i hi; rw [hk1 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  rw [hra1] at hr1
  generalize hG3 : g1 .GPR = G3 at *
  have c4 : G3[4]! = S := h41
  have c14 : G3[14]! = p := (cs 14 (by decide)).trans b14
  have c13 : G3[13]! = 0x419bd0#64 := (cs 13 (by decide)).trans b13
  have c15 : G3[15]! = 0x419be8#64 := (cs 15 (by decide)).trans b15
  clear cs hk1 h41 hcfg hrip hgpr M k7 hra1 b4 b14 b13 b15 b7 hzf hsf hpf hcf hof hzmm
  generalize hpmp : G3[0]! = pmp at *
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  all_goals try (rw [c14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  have d4 : (f .GPR)[4]! = S := by (xjeq) <;> exact c4
  have d14 : (f .GPR)[14]! = p := by (xjeq) <;> exact c14
  have d13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact c13
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact c15
  have d0 : (f .GPR)[0]! = pmp := by (xjeq) <;> exact hpmp
  have d7 : (f .GPR)[7]! = BitVec.ofNat 64 fi.fc.maxStack := by
    xjnq; exact xje_sx _ (by omega)
  clear hzf hsf hpf hcf hof hzmm
  generalize hG4 : f .GPR = G4 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x78#64) 0]
  xstep Hc with P78 writes (bytesOf 8 pmp)
  all_goals try (rw [d4])
  all_goals try (rw [d0])
  all_goals try mside
  have e4 : (f .GPR)[4]! = S := by (xjeq) <;> exact d4
  have e14 : (f .GPR)[14]! = p := by (xjeq) <;> exact d14
  have e13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact d13
  have e15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact d15
  have e7 : (f .GPR)[7]! = BitVec.ofNat 64 fi.fc.maxStack := by (xjeq) <;> exact d7
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G5 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S - 8#64) ra1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e7cf#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [e4])
  all_goals try (rw [show G5[4]! - 8 = S - 8#64 by rw [e4]])
  all_goals try (subst hra2; mside)
  have M := xje_xm (E := E) (Φ := Φ) (S := S) (ra := ra2) (os := os) (pm := pm) hcfg (by rw [hrip]) (by xjnq; rw [e4]; rfl)
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 fi.fc.maxStack := by xjnq; exact e7
  rw [k7, xje_xms _ hms1 (by omega)] at M
  iapply M $$ HC HΦ Hm Hos HW
  iintro %g2 %⟨hc2, hr2, h42, hk2⟩ Hps Hm Hos HW
  have cs : ∀ i ∈ calleeSaved, (g2 .GPR)[i]! = G5[i]! := by
    intro i hi; rw [hk2 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  rw [hra2] at hr2
  generalize hG6 : g2 .GPR = G6 at *
  have c4 : G6[4]! = S := h42
  have c14 : G6[14]! = p := (cs 14 (by decide)).trans e14
  have c13 : G6[13]! = 0x419bd0#64 := (cs 13 (by decide)).trans e13
  have c15 : G6[15]! = 0x419be8#64 := (cs 15 (by decide)).trans e15
  clear cs hk2 h42 hcfg hrip hgpr M k7 hra2 e4 e14 e13 e15 e7 hzf hsf hpf hcf hof hzmm
  generalize hps : G6[0]! = ps at *
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  all_goals try (rw [c14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  have d4 : (f .GPR)[4]! = S := by (xjeq) <;> exact c4
  have d14 : (f .GPR)[14]! = p := by (xjeq) <;> exact c14
  have d13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact c13
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact c15
  have d0 : (f .GPR)[0]! = ps := by (xjeq) <;> exact hps
  have d7 : (f .GPR)[7]! = BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.maxStack) := by xjnq
  clear hzf hsf hpf hcf hof hzmm
  generalize hG7 : f .GPR = G7 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1a0#64) 0]
  xstep Hc with P1a0 writes (bytesOf 8 ps)
  all_goals try (rw [d4])
  all_goals try (rw [d0])
  all_goals try mside
  xstep Hc
  have e4 : (f .GPR)[4]! = S := by (xjeq) <;> exact d4
  have e14 : (f .GPR)[14]! = p := by (xjeq) <;> exact d14
  have e13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact d13
  have e15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact d15
  have e7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.maxStack) := by
    xjnq; rw [d7]; exact xjn_rdi4 _ (by omega)
  clear hzf hsf hpf hcf hof hzmm hpost4
  generalize hG8 : f .GPR = G8 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S - 8#64) ra2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e7e4#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra3)
  all_goals try (rw [e4])
  all_goals try (rw [show G8[4]! - 8 = S - 8#64 by rw [e4]])
  all_goals try (subst hra3; mside)
  have M := xje_xm (E := E) (Φ := Φ) (S := S) (ra := ra3) (os := os) (pm := pm) hcfg (by rw [hrip]) (by xjnq; rw [e4]; rfl)
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.maxStack) := by xjnq; exact e7
  rw [k7, xje_xms _ (by omega) (by omega)] at M
  iapply M $$ HC HΦ Hm Hos HW
  iintro %g3 %⟨hc3, hr3, h43, hk3⟩ Hpq Hm Hos HW
  have cs : ∀ i ∈ calleeSaved, (g3 .GPR)[i]! = G8[i]! := by
    intro i hi; rw [hk3 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  rw [hra3] at hr3
  generalize hG9 : g3 .GPR = G9 at *
  have c4 : G9[4]! = S := h43
  have c14 : G9[14]! = p := (cs 14 (by decide)).trans e14
  have c13 : G9[13]! = 0x419bd0#64 := (cs 13 (by decide)).trans e13
  have c15 : G9[15]! = 0x419be8#64 := (cs 15 (by decide)).trans e15
  clear cs hk3 h43 hcfg hrip hgpr M k7 hra3 e4 e14 e13 e15 e7 hzf hsf hpf hcf hof hzmm
  generalize hpq : G9[0]! = pq at *
  xstep Hc
  have d4 : (f .GPR)[4]! = S := by (xjeq) <;> exact c4
  have d14 : (f .GPR)[14]! = p := by (xjeq) <;> exact c14
  have d13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact c13
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact c15
  have d0 : (f .GPR)[0]! = pq := by (xjeq) <;> exact hpq
  have d2 : (f .GPR)[2]! = 1#64 := by xjnq
  clear hzf hsf hpf hcf hof hzmm
  generalize hG10 : f .GPR = G10 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1a8#64) 0]
  xstep Hc with P1a8 writes (bytesOf 8 pq)
  all_goals try (rw [d4])
  all_goals try (rw [d0])
  all_goals try mside
  rw [ptsN_eq_bytes 4 (p + 20#64) (BitVec.ofNat 32 fi.fc.nlocals)]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [d14]; pside)
  rw [← ptsN_eq_bytes 4 (p + 20#64) (BitVec.ofNat 32 fi.fc.nlocals)]
  have t0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.nlocals := by
    unfold gpr32; xjnq; apply BitVec.eq_of_toNat_eq; simp
  have t2 : gpr32 f 2 = 1#32 := by unfold gpr32; xjnq; rw [d2]; rfl
  have t4 : (f .GPR)[4]! = S := by (xjeq) <;> exact d4
  have t14 : (f .GPR)[14]! = p := by (xjeq) <;> exact d14
  have t13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact d13
  have t15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact d15
  clear hzf hsf hpf hcf hof hzmm
  generalize hG11 : f .GPR = G11 at *
  clear hgpr
  xstep Hc
  have u0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.nlocals := by
    unfold gpr32 at t0 ⊢; (xjeq) <;> rw [hG11] at t0 <;> exact t0
  have u2 : gpr32 f 2 = 1#32 := by
    unfold gpr32 at t2 ⊢; (xjeq) <;> rw [hG11] at t2 <;> exact t2
  xstep Hc
  have v0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.nlocals == 0) = 1#1 then 1#32 else BitVec.ofNat 32 fi.fc.nlocals) := by
    xjnq; rw [t0, u0, u2]
  have v4 : (f .GPR)[4]! = S := by (xjeq) <;> first | exact t4 | (rw [hG11]; exact t4)
  have v14 : (f .GPR)[14]! = p := by (xjeq) <;> first | exact t14 | (rw [hG11]; exact t14)
  have v13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> first | exact t13 | (rw [hG11]; exact t13)
  have v15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> first | exact t15 | (rw [hG11]; exact t15)
  clear hzf hsf hpf hcf hof hzmm u0 u2 t0 t2
  generalize hG12 : f .GPR = G12 at *
  clear hgpr
  xstep Hc
  xstep Hc
  have x0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.nlocals == 0) = 1#1 then 1#32 else BitVec.ofNat 32 fi.fc.nlocals) := by
    xjnq; exact v0
  xstep Hc
  have w4 : (f .GPR)[4]! = S := by xjnq; exact v4
  have w14 : (f .GPR)[14]! = p := by xjnq; exact v14
  have w13 : (f .GPR)[13]! = 0x419bd0#64 := by xjnq; exact v13
  have w15 : (f .GPR)[15]! = 0x419be8#64 := by xjnq; exact v15
  have w3 : (f .GPR)[3]! = 0#64 := by xjnq
  have w12 : (f .GPR)[12]! = 0#64 := by xjnq
  have w7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.nlocals 1) := by
    xjnq; unfold gpr32; rw [x0]; exact xje_cm _ hnl
  clear hzf hsf hpf hcf hof hzmm x0 v0 v4 v14 v13 v15
  generalize hG13 : f .GPR = G13 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S - 8#64) ra3]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40e807#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra4)
  all_goals try (rw [w4])
  all_goals try (rw [show G13[4]! - 8 = S - 8#64 by rw [w4]])
  all_goals try (subst hra4; mside)
  have M := xje_xm (E := E) (Φ := Φ) (S := S) (ra := ra4) (os := os) (pm := pm) hcfg (by rw [hrip]) (by xjnq; rw [w4]; rfl)
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.nlocals 1) := by xjnq; exact w7
  rw [k7, xje_xms _ (by omega) (by omega)] at M
  iapply M $$ HC HΦ Hm Hos HW
  iintro %g4 %⟨hc4, hr4, h44, hk4⟩ Hpl Hm Hos HW
  have cs : ∀ i ∈ calleeSaved, (g4 .GPR)[i]! = G13[i]! := by
    intro i hi; rw [hk4 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  rw [hra4] at hr4
  generalize hG14 : g4 .GPR = G14 at *
  have c4 : G14[4]! = S := h44
  have c14 : G14[14]! = p := (cs 14 (by decide)).trans w14
  have c13 : G14[13]! = 0x419bd0#64 := (cs 13 (by decide)).trans w13
  have c15 : G14[15]! = 0x419be8#64 := (cs 15 (by decide)).trans w15
  have c3 : G14[3]! = 0#64 := (cs 3 (by decide)).trans w3
  have c12 : G14[12]! = 0#64 := (cs 12 (by decide)).trans w12
  clear cs hk4 h44 hcfg hrip hgpr M k7 hra4 w4 w14 w13 w15 w3 w12 w7 hzf hsf hpf hcf hof hzmm
  generalize hpl : G14[0]! = pl at *
  xstep Hc
  have d4 : (f .GPR)[4]! = S := by (xjeq) <;> exact c4
  have d14 : (f .GPR)[14]! = p := by (xjeq) <;> exact c14
  have d13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact c13
  have d15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact c15
  have d3 : (f .GPR)[3]! = 0#64 := by (xjeq) <;> exact c3
  have d12 : (f .GPR)[12]! = 0#64 := by (xjeq) <;> exact c12
  have d0 : (f .GPR)[0]! = pl := by (xjeq) <;> exact hpl
  have d7 : (f .GPR)[7]! = S + 0x60#64 := by xjnq; rw [c4]
  clear hzf hsf hpf hcf hof hzmm
  generalize hG15 : f .GPR = G15 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x1b0#64) 0]
  xstep Hc with P1b0 writes (bytesOf 8 pl)
  all_goals try (rw [d4])
  all_goals try (rw [d0])
  all_goals try mside
  ihave P1b0 := xjn_pb8 $$ P1b0
  ihave P1a8 := xjn_pb8 $$ P1a8
  ihave P1a0 := xjn_pb8 $$ P1a0
  ihave P78 := xjn_pb8 $$ P78
  ihave P60 := xjn_pb8 $$ P60
  ihave HJ : xjSt (S + 0x60#64) pmp (Jit.initState i) $$ [P68 P70 P74 P78 Hpmp P80 P88 P8c P90 P94 P98 P198 P19c P1a0 P1a8 P1b0 Hps Hpq Hpl P1b8]
  · iapply (xje_init (i := i) (by rw [hfc]; exact hms) (by rw [hfc]; exact hnl))
    rw [hfc]
    iframe
  have e4 : (f .GPR)[4]! = S := by (xjeq) <;> exact d4
  have e14 : (f .GPR)[14]! = p := by (xjeq) <;> exact d14
  have e13 : (f .GPR)[13]! = 0x419bd0#64 := by (xjeq) <;> exact d13
  have e15 : (f .GPR)[15]! = 0x419be8#64 := by (xjeq) <;> exact d15
  have e3 : (f .GPR)[3]! = 0#64 := by (xjeq) <;> exact d3
  have e12 : (f .GPR)[12]! = 0#64 := by (xjeq) <;> exact d12
  have e7 : (f .GPR)[7]! = S + 0x60#64 := by (xjeq) <;> exact d7
  clear hzf hsf hpf hcf hof hzmm
  generalize hG16 : f .GPR = G16 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S - 8#64) ra4]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40e819#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra5)
  all_goals try (rw [e4])
  all_goals try (rw [show G16[4]! - 8 = S - 8#64 by rw [e4]])
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword]
  have k4 : (f .GPR)[4]! = S - 8#64 := by xjnq; rw [e4]; rfl
  have M := xh_forget_all_spec (E := E) (Φ := Φ) (ra := ra5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := S + 0x60#64) (p := p) (pmp := pmp) (dq := .own 1) (fi := fi) (i := i) (s := Jit.initState i)
    hcfg (by rw [hrip]) rfl (by rw [k4]; bv_omega) (by rw [k4]; bv_omega) (by xjnq; exact e7) hfc
    (by simp [Jit.initState, hfc]) (by simp [Jit.initState, hfc])
  rw [k4, show S - 8#64 - 48 = S - 56#64 by bv_omega] at M
  ihave ⟨Hm0, Hm1⟩ := (slots_split (b := S - 56#64) 10 6 (by bv_omega)).1 $$ Hm
  iapply M $$ HC HΦ Hfn Hm1 P60 HJ HW
  iintro %g5 %⟨hc5, hr5, h45, hk5⟩ ⟨Hm1, P60, HJ⟩ HW
  have cs : ∀ i ∈ calleeSaved, (g5 .GPR)[i]! = G16[i]! := by
    intro i hi; rw [hk5 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjns
  rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8#64) ra5]
  ihave Hr := xjn_ps $$ HW
  ihave Hm := slots_cat 10 6 (by bv_omega) $$ Hm0 Hm1
  iapply K $$ %g5 %pmp %⟨hc5, by rw [hr5, hra5], by rw [h45]; bv_omega, (cs 14 (by decide)).trans e14,
    (cs 13 (by decide)).trans e13, (cs 15 (by decide)).trans e15, (cs 3 (by decide)).trans e3,
    (cs 12 (by decide)).trans e12⟩ Hm Hr Hos P60 HJ

end SafeJIT.X86.Sep
