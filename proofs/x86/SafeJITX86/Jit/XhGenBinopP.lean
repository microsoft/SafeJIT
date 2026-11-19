/-
`gen_binop`: the prologue and dispatch (`0x40a3d0`–`0x40a415`), the epilogue and the tail call
of `jump_to_pc_if`.
-/
import SafeJITX86.Jit.XhGenBinopBase
import SafeJITX86.Jit.XhGenBinopStrat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- The saved callee-saved registers and the pad slot of the frame. -/
def xgboSv (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[15]!) ∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[14]!) ∗
    bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[13]!) ∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[12]!) ∗
    bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[5]!) ∗ bytesAt (sp - 48) rwPerm (bytesOf 8 Gr[3]!))

/-- The dispatch on the strategy. -/
def xgboDisp (st : Nat) : BitVec 64 :=
  if st = 1 then 0x40a610#64 else if st = 2 then 0x40a520#64 else 0x40a415#64

theorem xgbo_st_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 16 := by
  unfold Jit.strategy; dsimp only; repeat' split
  all_goals decide

theorem xgbo_lo {x : BitVec 64} {d k : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 d) (hk : k ≤ d) (hk' : k < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofNat 64 (2 ^ 64 - k)))) =
      BitVec.ofNat 32 (d - k) := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢
  have := x.isLt
  omega

theorem xgbo_w32 (x : BitVec 64) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem xgbo_eq1 : ∀ st, st < 16 → ((BitVec.ofBool (BitVec.ofNat 32 st - 1#32 == 0) = 1#1) ↔ st = 1) := by
  decide

theorem xgbo_eq2 : ∀ st, st < 16 → ((BitVec.ofBool (BitVec.ofNat 32 st - 2#32 == 0) = 1#1) ↔ st = 2) := by
  decide

theorem xgbo_s0 {a : Addr} : ⊢ slots a 0 := by simp only [slots]; exact .rfl

theorem xgbo_s1 {a : Addr} {w : BitVec 64} : ⊢ ptsN a (.own 1) rwPerm 8 w -∗ slots a 1 := by
  iintro H
  iapply slots_succ.2
  isplitl [H]
  · iexists w; iexact H
  · iapply xgbo_s0

theorem xgbo_sv_mk {sp : Addr} {Gr : Vector (BitVec 64) 16} :
    ⊢ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[15]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[14]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[13]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[12]!) -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[5]!) -∗ bytesAt (sp - 48) rwPerm (bytesOf 8 Gr[3]!) -∗
      xgboSv sp Gr := by
  iintro H1 H2 H3 H4 H5 H6
  unfold xgboSv
  iframe

set_option maxHeartbeats 8000000 in
theorem xgbo_pro {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j p : Addr} {dq dqf : DFrac}
    {fi : FnInfo} {fb : List Byte} {i : Jit.JIn} {pc op d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a3d0#64) (hG : f .GPR = Gr) (h4 : Gr[4]! = sp) (h7 : Gr[7]! = j)
    (h6 : Gr[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h2 : Gr[2]!.setWidth 32 = BitVec.ofNat 32 op) (h1 : Gr[1]!.setWidth 32 = BitVec.ofNat 32 d)
    (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hpc : pc < fi.fc.len) (hpf : pc < fb.length) (hpc' : pc < 2 ^ 31)
    (hd : 2 ≤ d) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (sp - 56) 7 -∗
      xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ bytesQ fi.fbP dqf rwPerm fb -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = xgboDisp (Jit.strategy i pc) ∧ (f' .GPR)[8]! = p ∧
          (f' .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2) ∧
          (f' .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1) ∧
          (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op ∧
          (f' .GPR)[13]!.setWidth 32 = Gr[8]!.setWidth 32 ∧ (f' .GPR)[14]!.setWidth 32 = Gr[9]!.setWidth 32⌝ -∗
        xgboSv sp Gr -∗ slots (sp - 56) 1 -∗ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗
        bytesQ fi.fbP dqf rwPerm fb -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn Hs Hp Pj Hfb K
  have hpc2 : pc < i.fc.code.length := by rw [hfc]; exact hpc
  have hpf2 : pc < i.fb.length := by rw [hfb]; exact hpf
  ihave ⟨⟨%w0, P0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, P1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, P2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, P3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, P4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, P5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 56 + 8 = sp - 48 by bv_omega, show sp - 48 + 8 = sp - 40 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 8) w6, ptsN_eq_bytes 8 (sp - 16) w5, ptsN_eq_bytes 8 (sp - 24) w4,
    ptsN_eq_bytes 8 (sp - 32) w3, ptsN_eq_bytes 8 (sp - 40) w2, ptsN_eq_bytes 8 (sp - 48) w1]
  xstep Hc with P6 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [h4, show sp - 8 = sp - 8 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [h4, show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  all_goals try pside
  have g9 : gpr32 f 9 = Gr[9]!.setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [g9] at hgpr
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [h4, show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  all_goals try pside
  have g8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [g8] at hgpr
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [h4, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [h4, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  all_goals try pside
  have g2 : gpr32 f 2 = Gr[2]!.setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [g2] at hgpr
  have g6 : gpr32 f 6 = Gr[6]!.setWidth 32 := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [g6] at hgpr
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [h4, show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 j]
  xstep Hc with Pj (v := p)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
  all_goals try mside
  unfold fnRo
  icases Hfn with ⟨%hfwf, -, -, -, #Pcp, -, -, -, -, -, #Pfbp, #Pcode, -⟩
  rw [ptsN_eq_bytes 8 (p + 32#64)]
  xstep Hc with Pcp (v := fi.codeP)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (p + 80#64)]
  xstep Hc with Pfbp (v := fi.fbP)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  ihave ⟨-, ⟨%wr, Pr⟩, Kp⟩ := xgbo_call 0 (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  try rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1 + 0)) = sp - 64 by simp; bv_omega]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have r4 : G1[4]! = sp - 56 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40a403#64 := ⟨_, rfl⟩
  xstep Hc with Pr writes (bytesOf 8 ra)
  all_goals try (rw [r4, show sp - 56 - 8 = sp - 64 by bv_omega])
  all_goals try (subst hra; mside)
  rw [bytesOf_qword ra]
  have M := xgbo_strat (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (dqc := .discard) (dqf := dqf) (pm := pm) (i := i) (pc := pc)
    hcfg hrip rfl (by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
      simp) hpc2 hpf2 hpc'
  have m4 : (f .GPR)[4]! = sp - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, r4]; bv_omega
  have m7 : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m6 : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [m4, m7, m6, hfc, hfb] at M
  iapply M $$ HR HΦ Pcode Hfb Pr
  iintro %f2 %⟨hcfg2, hrip2, n4, hcs⟩ ⟨%⟨hst, h8⟩, -, Hfb⟩ Pr
  have q : ∀ k ∈ calleeSaved, k ≠ 4 → (f2 .GPR)[k]! = G1[k]! := by
    intro k hk h4k; rw [hcs k hk, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4k)]
  have q3 : (f2 .GPR)[3]! = j := by
    rw [q 3 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [q 5 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xgbo_w32, h2]
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [q 12 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xgbo_lo (k := 2) h1 hd (by decide)
  have q15 : (f2 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [q 15 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xgbo_lo (k := 1) h1 (by omega) (by decide)
  have q13 : (f2 .GPR)[13]!.setWidth 32 = Gr[8]!.setWidth 32 := by
    rw [q 13 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xgbo_w32]
  have q14 : (f2 .GPR)[14]!.setWidth 32 = Gr[9]!.setWidth 32 := by
    rw [q 14 (by decide) (by decide), e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xgbo_w32]
  have q8 : (f2 .GPR)[8]! = p := by
    rw [h8, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q4 : (f2 .GPR)[4]! = sp - 56 := by rw [n4]; bv_omega
  have q0 : gpr32 f2 0 = BitVec.ofNat 32 (Jit.strategy i pc) := hst
  have hslt := xgbo_st_lt i pc
  clear hcs h8 n4 q M hgpr e1 hst
  generalize Jit.strategy i pc = st at *
  generalize hG2 : f2 .GPR = G2 at *
  subst hra
  ihave Sv := xgbo_sv_mk $$ P6 P5 P4 P3 P2 P1
  ihave S0 := xgbo_s0 (a := sp - 64)
  ihave S1 := xeb_slot $$ Pr
  ihave Hp := Kp $$ S0 S1
  ihave P0 := xgbo_s1 $$ P0
  xstep Hc
  xstep Hc
  rw [q0] at hrip
  split at hrip
  · rename_i hc
    have h1 : st = 1 := (xgbo_eq1 st hslt).1 hc
    iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, q4]; simp, by rw [hgpr, q3]⟩, by rw [hrip, h1]; rfl, by rw [hgpr, q8],
      by rw [hgpr, q12], by rw [hgpr, q15], by rw [hgpr, q5], by rw [hgpr, q13], by rw [hgpr, q14]⟩ Sv P0 Hp Pj Hfb
  · rename_i hc
    have h1 : st ≠ 1 := fun e => hc ((xgbo_eq1 st hslt).2 e)
    have q0' : gpr32 f 0 = BitVec.ofNat 32 st := by
      unfold gpr32 at q0 ⊢; rw [hgpr, ← hG2]; exact q0
    xstep Hc
    xstep Hc
    rw [q0'] at hrip
    split at hrip
    · rename_i hc2
      have h2 : st = 2 := (xgbo_eq2 st hslt).1 hc2
      iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, q4]; simp, by rw [hgpr, q3]⟩, by rw [hrip, h2]; rfl, by rw [hgpr, q8],
        by rw [hgpr, q12], by rw [hgpr, q15], by rw [hgpr, q5], by rw [hgpr, q13], by rw [hgpr, q14]⟩ Sv P0 Hp Pj Hfb
    · rename_i hc2
      have h2 : st ≠ 2 := fun e => hc2 ((xgbo_eq2 st hslt).2 e)
      iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, q4]; simp, by rw [hgpr, q3]⟩, by rw [hrip]; simp [xgboDisp, h1, h2], by rw [hgpr, q8],
        by rw [hgpr, q12], by rw [hgpr, q15], by rw [hgpr, q5], by rw [hgpr, q13], by rw [hgpr, q14]⟩ Sv P0 Hp Pj Hfb
