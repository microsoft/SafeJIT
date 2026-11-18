/-
`gen_binop`, integer path: the operand loads `LOAD RAX, [rbx + (nl + d - 2) * 8]` and
`LOAD RCX, [rbx + (nl + d - 1) * 8]` (`0x40a610` to the second `call emit` at `0x40a666`).
-/
import SafeJITX86.Jit.XhGenBinopN
import SafeJITX86.Jit.Intf.XGen

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The first operand load, `0x40a610` up to `call emit` (`0x40a635`). -/
theorem xgbi15_la {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a610#64) (h8 : (f .GPR)[8]! = p)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [] s -∗
      (∀ f' w, ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a635#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x8b#32 ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8)⌝ -∗
        xgboF sp j p pmp dq os [3#64, w] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #Pnl ⟨Hp, Pj, Hos, HS⟩ K
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [h8])
  all_goals try xgbo_side
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx0, hx12] at hgpr
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx0'] at hgpr
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4 : G2[4]! = sp - 56 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g0' : G2[0]! = wd := by rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4' : G3[4]! = sp - 56 - 8 := by rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → (f .GPR)[i]! = G2[i]! := by
    intro i hi; rw [hgpr, e3]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x8b#32 := by
    rw [rr 1 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [rr 8 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw'⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The second operand load, `0x40a63a` up to `call emit` (`0x40a666`). -/
theorem xgbi15_lb {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a63a#64) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f' w, ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40a666#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x8b#32 ∧ (f' .GPR)[8]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8)⌝ -∗
        xgboF sp j p pmp dq os [3#64, w, va, vd] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #Pnl ⟨Hp, Pj, Hos, HS⟩ K
  rw [ptsN_eq_bytes 8 j, ← h3]
  xstep Hc with Pj (v := p)
  all_goals try mside
  rw [h3]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g0 : G1[0]! = p := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [g0])
  all_goals try xgbo_side
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  xstep Hc
  rw [hx2, hx15] at hgpr
  have hx2' : gpr32 f 2 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx2'] at hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx0] at hgpr
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4 : G2[4]! = sp - 72 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g0' : G2[0]! = wd := by rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([va, vd].length + 1)) = sp - 72 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4' : G3[4]! = sp - 72 - 8 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd, va, vd].length + 1)) = sp - 72 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → (f .GPR)[i]! = G2[i]! := by
    intro i hi; rw [hgpr, e3]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x8b#32 := by
    rw [rr 1 (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 1#32 := by
    rw [rr 8 (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw'⟩
  iframe

theorem xgbi15_w32h (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by bv_decide

set_option hygiene false in
macro "xgbi15_cl2" : tactic => `(tactic| ((try clear hzf); (try clear hsf); (try clear hpf); (try clear hcf); (try clear hof)))

section gi
variable [SafeJIT.Holds xh_guard_int_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `add rsp, 0x20` and the two `guard_int` calls (`0x40a66b` to `0x40a68c`). -/
theorem xgbi15_gi {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {k1 k2 : Nat} {a b c e : BitVec 64}
    (hR : xgboR sp j 4 f) (hrip : f .RIP = 0x40a66b#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k1) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 k2)
    (hk1 : k1 < s.stype.length) (hk2 : k2 < (Jit.jexec (Jit.guardInt 0 (k1 : Int)) i s).2.stype.length)
    (hl1 : s.buf.length + 1024 < 2 ^ 29)
    (hl2 : (Jit.jexec (Jit.guardInt 0 (k1 : Int)) i s).2.buf.length + 1024 < 2 ^ 29)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [a, b, c, e] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a68c#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        xgboF sp j p pmp dq os []
          (Jit.jexec (Jit.guardInt 1 (k2 : Int)) i (Jit.jexec (Jit.guardInt 0 (k1 : Int)) i s).2).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 88 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  xstep Hc
  xgbi15_cl2
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k1 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx12] at hgpr
  xstep Hc
  xgbi15_cl2
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg1 : ∀ k, k ≠ 2 → k ≠ 4 → k ≠ 6 → k ≠ 7 → G1[k]! = G0[k]! := by
    intro k a b c d; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g4 : G1[4]! = sp - 56 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have g3 : G1[3]! = j := by rw [hg1 3 (by decide) (by decide) (by decide) (by decide), h3]
  have g7 : G1[7]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have g6 : G1[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have g2 : G1[2]!.setWidth 32 = BitVec.ofNat 32 k1 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xgbi15_w32h _
  iapply xgbo_cl (l := []) (a := 0x40a677#64) (t := 0x409550#64) 44 (by simp [xgboCS])
    ⟨hcfg, by rw [hG1, g4]; simp, by rw [hG1, g3]⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2'⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
  have M := xh_guard_int_spec (E := E) (Φ := Φ) (ra := 0x40a677#64 + 5#64) (dq' := .own 1) (pm' := rwPerm)
    (os := os) (pm := pm) (j := j) (pmp := pmp) (i := i) (s := s) (r := 0) (k := k1) hcfg2 hrip2 rfl
    (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2' 7 (by decide), hG1, g7]) (by rw [hk2' 6 (by decide), hG1, g6])
    (by rw [hk2' 2 (by decide), hG1, g2]) (by decide) hk1 hl1
  rw [show BitVec.ofNat 64 (8 * 44) = 352#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HS Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, HS⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  clear M
  simp only [BitVec.reduceAdd] at hrip3
  have hks : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2' i this.1, hG1, hg1 i this.2.2.1 this.1 this.2.2.2 this.2.1]
  generalize hG3 : f3 .GPR = G3 at *
  have q4 : G3[4]! = sp - 56 := by rw [h43, h42]; bv_omega
  have hx15 : gpr32 f3 15 = BitVec.ofNat 32 k2 := by
    simp only [gpr32, hG3, hks 15 (by decide)]; exact h15
  xstep Hc
  rw [hx15] at hgpr
  xstep Hc
  xgbi15_cl2
  xstep Hc
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have hg4 : ∀ k, k ≠ 2 → k ≠ 6 → k ≠ 7 → G4[k]! = G3[k]! := by
    intro k a b c; rw [e4]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g4' : G4[4]! = sp - 56 := by rw [hg4 4 (by decide) (by decide) (by decide), q4]
  have g3' : G4[3]! = j := by rw [hg4 3 (by decide) (by decide) (by decide), hks 3 (by decide), h3]
  have g7' : G4[7]! = j := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hks 3 (by decide), h3]
  have g6' : G4[6]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have g2' : G4[2]!.setWidth 32 = BitVec.ofNat 32 k2 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xgbi15_w32h _
  iapply xgbo_cl (l := []) (a := 0x40a687#64) (t := 0x409550#64) 44 (by simp [xgboCS])
    ⟨hcfg, by rw [hG4, g4']; simp, by rw [hG4, g3']⟩ hrip (by simp) $$ Hc Hp
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h45
  have M := xh_guard_int_spec (E := E) (Φ := Φ) (ra := 0x40a687#64 + 5#64) (dq' := .own 1) (pm' := rwPerm)
    (os := os) (pm := pm) (j := j) (pmp := pmp) (i := i) (s := (Jit.jexec (Jit.guardInt 0 (k1 : Int)) i s).2)
    (r := 1) (k := k2) hcfg5 hrip5 rfl
    (by rw [h45]; bv_omega) (by rw [h45]; bv_omega)
    (by rw [hk5 7 (by decide), hG4, g7']) (by rw [hk5 6 (by decide), hG4, g6'])
    (by rw [hk5 2 (by decide), hG4, g2']) (by decide) hk2 hl2
  rw [show BitVec.ofNat 64 (8 * 44) = 352#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HS Hra
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ ⟨Hs, Hos, HS⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  clear M
  simp only [BitVec.reduceAdd] at hrip6
  have hks' : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hk6 i hi, hk5 i this.1, hG4, hg4 i this.2.2.1 this.2.2.2 this.2.1, hks i hi]
  iapply K $$ %f6 %⟨⟨hcfg6, by rw [h46, h45]; simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero]; bv_omega, by rw [hks' 3 (by decide), h3]⟩,
    hrip6, hks'⟩
  iframe

end gi

end SafeJIT.X86.Sep
