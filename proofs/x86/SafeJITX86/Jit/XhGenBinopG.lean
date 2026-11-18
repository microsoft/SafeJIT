/-
`gen_binop`: the generic path (`0x40a415`): `LI rdi, op`, loads of the operands, the helper call,
and the result store or fused compare-and-branch.
-/
import SafeJITX86.Jit.XhGenBinopT
import SafeJITX86.Jit.XhGenBinopE
import SafeJITX86.Jit.XBinGen

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
macro "xgbo_side" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `movsxd rdx, ebp; mov esi, 7; mov rdi, rbx; call LI`. -/
theorem xgbo_li [SafeJIT.Holds li_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac}
    {os : OS} {s : Jit.JS} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a415#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (hop : op < 2 ^ 31) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a425#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ Jit.liB 7 op } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 op := by simp only [gpr32]; rw [hG]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hg : ∀ i, i ≠ 2 → i ≠ 6 → i ≠ 7 → G2[i]! = G0[i]! := by
    intro i h2 h6 h7; rw [e2, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_cl (l := []) (a := 0x40a420#64) (t := 0x408dd0#64) 38 (by simp [xgboCS])
    ⟨hcfg, by rw [hG2, hg 4 (by decide) (by decide) (by decide), h4]; simp,
      by rw [hG2, hg 3 (by decide) (by decide) (by decide), h3]⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
  have M := li_spec (os := os) (E := E) (Φ := Φ) (ra := 0x40a420#64 + 5#64) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := s.buf) (d := 7) (v := op) hcfg2 hrip2 rfl
    (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide), hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3)
    (by rw [hk2 6 (by decide), hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hk2 2 (by decide), hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]
        rw [cs_sext_ofNat hop]; rfl)
    (by decide) (by omega) (by omega) hl
  rw [show BitVec.ofNat 64 (8 * 38) = 304#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  ihave HS := Kb $$ HB
  have hk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2 i this.1, hG2, hg i this.2.1 this.2.2.1 this.2.2.2]
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; simp; bv_omega, by rw [hk 3 (by decide), h3]⟩, hrip3, hk⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The first operand load `LOAD RSI, [rbx + (nl + k) * 8]`: `mov rax, [rbx]; …; push rax; push 3`
up to `call emit` (`0x40a451`). -/
theorem xgbo_ld1a {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a425#64) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [] s -∗
      (∀ f' w, ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a451#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x8b#32 ∧ (f' .GPR)[8]!.setWidth 32 = 6#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8)⌝ -∗
        xgboF sp j p pmp dq os [3#64, w] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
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
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx2, hx12] at hgpr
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
    rw [rr 2 (by decide), e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x8b#32 := by
    rw [rr 1 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 6#32 := by
    rw [rr 8 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw'⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The second operand load `LOAD RDX, [rbx + (nl + k) * 8]` (`0x40a456` to `call emit` at `0x40a480`). -/
theorem xgbo_ld2a {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a456#64) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f' w, ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40a480#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x8b#32 ∧ (f' .GPR)[8]!.setWidth 32 = 2#32 ∧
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
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  xstep Hc
  rw [hx1, hx15] at hgpr
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx1'] at hgpr
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4 : G2[4]! = sp - 72 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g1 : G2[1]! = wd := by rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([va, vd].length + 1)) = sp - 72 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g1])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  xstep Hc
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4' : G3[4]! = sp - 72 - 8 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd, va, vd].length + 1)) = sp - 72 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → i ≠ 1 → (f .GPR)[i]! = G2[i]! := by
    intro i hi hi1; rw [hgpr, e3]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide) (by decide), e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1 this.2.2.2.2.2.2.1, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x8b#32 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 2#32 := by
    rw [rr 8 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw'⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `add rsp, 0x20` and the helper call's set-up (`0x40a485` to `call emit` at `0x40a4a5`). -/
theorem xgbo_hca {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {l : List (BitVec 64)}
    (hR : xgboR sp j 4 f) (hrip : f .RIP = 0x40a485#64) (hl : l.length = 4) (hal : sp.toNat % 16 = 8)
    (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os l s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a4a5#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0xff#32 ∧ (f' .GPR)[8]!.setWidth 32 = 2#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8⌝ -∗
        xgboF sp j p pmp dq os [13#64, 0#64] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 88 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  match l, hl with
  | [a, b, c, d], _ =>
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 56 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 56 - 8 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 13#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(13#64) Hw
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → i ≠ 1 → (f .GPR)[i]! = G2[i]! := by
    intro i hi hi1; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1 this.2.2.2.2.2.1, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 0#32 := by
    rw [rr 2 (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0xff#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 2#32 := by
    rw [rr 8 (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `pop rdi; pop r8` after the helper call's `emit` (`0x40a4aa`). -/
theorem xgbo_hcb {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a4aa#64) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a4ad#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        xgboF sp j p pmp dq os [] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([vd].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := va)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %va Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 64 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := vd)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %vd Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 8 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply K $$ %f %⟨⟨hcfg, r4, by rw [rk 3 (by decide), h3]⟩, hrip, rk⟩
  iframe

theorem xgbo_liB_len (d : Nat) (v : Int) : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB
  split
  · split <;> simp [SafeJIT.X86.Jit.le32]
  split
  · have := xp_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]
    simp [SafeJIT.X86.Jit.le32]; omega
  · simp [SafeJIT.X86.Jit.le32]

/-- The bytes appended by the generic path's helper call (`LI rdi, op; LOAD rsi; LOAD rdx; call`). -/
def xgboPreB (op nl k1 k2 : Nat) : List Byte :=
  Jit.liB 7 op ++ Jit.emitB 0 1 0x8b 6 true 3 (((nl + k1) * 8 : Nat) : Int) ++
    Jit.emitB 0 1 0x8b 2 true 3 (((nl + k2) * 8 : Nat) : Int) ++ Jit.emitB 0 0 0xff 2 true 13 0

set_option maxHeartbeats 8000000 in
/-- The generic path's helper call, `0x40a415` to `0x40a4ad`. -/
theorem xgbo_pre [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac}
    {os : OS} {s : Jit.JS} {op nl k1 k2 : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a415#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k1) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 k2)
    (hop : op < 2 ^ 31) (hk1 : nl + k1 < 2 ^ 20) (hk2 : nl + k2 < 2 ^ 20)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a4ad#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ xgboPreB op nl k1 k2 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L1 := xgbo_liB_len 7 op
  have L2 := xp_emitB_len 0 1 0x8b 6 true 3 (((nl + k1) * 8 : Nat) : Int)
  have L3 := xp_emitB_len 0 1 0x8b 2 true 3 (((nl + k2) * 8 : Nat) : Int)
  iintro #Hc #HR #HΦ #Pnl HF K
  iapply xgbo_li hR hrip h5 hop hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f1 %⟨hR1, hrip1, hc1⟩ HF
  iapply xgbo_ld1a (nl := nl) (k := k1) hR1 hrip1 (by rw [hc1 12 (by decide)]; exact h12) hk1 hal hsl $$ Hc Pnl HF
  iintro %f2 %w1 %⟨hR2, hrip2, hc2, r7, r6, r2, r1, r8, r9, hw⟩ HF
  iapply xgbo_ec (l := []) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 6) (mem := true) (rm := 3)
    (disp := (((nl + k1) * 8 : Nat) : Int)) (by simp [xgboES]) hR2 hrip2 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp only [List.length_append] at *; omega) $$ Hc HR HΦ HF
  iintro %f3 %⟨hR3, hrip3, hc3⟩ HF
  iapply xgbo_ld2a (nl := nl) (k := k2) hR3 (by rw [hrip3]; rfl)
    (by rw [hc3 15 (by decide), hc2 15 (by decide), hc1 15 (by decide)]; exact h15) hk2 hal hsl $$ Hc Pnl HF
  iintro %f4 %w2 %⟨hR4, hrip4, hc4, r7, r6, r2, r1, r8, r9, hw⟩ HF
  iapply xgbo_ec (l := [3#64, w1]) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 2) (mem := true) (rm := 3)
    (disp := (((nl + k2) * 8 : Nat) : Int)) (by simp [xgboES]) hR4 hrip4 (Or.inr rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp only [List.length_append] at *; omega) $$ Hc HR HΦ HF
  iintro %f5 %⟨hR5, hrip5, hc5⟩ HF
  iapply xgbo_hca hR5 (by rw [hrip5]; rfl) rfl hal hsl $$ Hc HF
  iintro %f6 %⟨hR6, hrip6, hc6, r7, r6, r2, r1, r8, r9⟩ HF
  have L4 := xp_emitB_len 0 0 0xff 2 true 13 0
  iapply xgbo_ec (l := []) (pfx := 0) (w := 0) (opc := 0xff) (reg := 2) (mem := true) (rm := 13)
    (disp := 0) (by simp [xgboES]) hR6 hrip6 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp only [List.length_append] at *; omega) $$ Hc HR HΦ HF
  iintro %f7 %⟨hR7, hrip7, hc7⟩ HF
  iapply xgbo_hcb hR7 (by rw [hrip7]; rfl) hal hsl $$ Hc HF
  iintro %f8 %⟨hR8, hrip8, hc8⟩ HF
  have hk : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hc8 i hi, hc7 i hi, hc6 i hi, hc5 i hi, hc4 i hi, hc3 i hi, hc2 i hi, hc1 i hi]
  iapply K $$ %f8 %⟨hR8, hrip8, hk⟩
  simp only [xgboPreB, List.append_assoc]
  iexact HF

set_option maxHeartbeats 8000000 in
/-- The unfused result store's set-up: `cmp r13d, -1; jne …; …; push rax; push 3` (`0x40a4ad` to the
`call emit` at `0x40a4ee`). -/
theorem xgbo_una {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a4ad#64) (h13 : (f .GPR)[13]!.setWidth 32 = 0xffffffff#32)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hop : op < 2 ^ 31) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [] s -∗
      (∀ f' w, ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a4ee#64 ∧
          (∀ i ∈ [3, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x89#32 ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 k ∧
          (f' .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (if Jit.isCompare op then 3 else 0)⌝ -∗
        xgboF sp j p pmp dq os [3#64, w] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #Pnl ⟨Hp, Pj, Hos, HS⟩ K
  have hx13 : gpr32 f 13 = 0xffffffff#32 := by simp only [gpr32]; rw [hG]; exact h13
  xstep Hc
  xstep Hc
  rw [hx13] at hrip
  replace hrip : f .RIP = 0x40a4b7#64 := by rw [hrip]; decide
  clear hzf hsf hpf hcf hof
  rw [ptsN_eq_bytes 8 j, ← h3]
  xstep Hc with Pj (v := p)
  all_goals try (rw [hgpr])
  all_goals try mside
  rw [h3]
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hx5' : gpr32 f 5 = BitVec.ofNat 32 op - 19#32 := by
    simp only [gpr32]; rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx5'] at hcf
  clear hzf hsf hpf hof
  xstep Hc
  have g0 : G1[0]! = p := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [g0])
  all_goals try xgbo_side
  have hx5'' : gpr32 f 5 = BitVec.ofNat 32 op - 19#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  clear hzf hsf hpf hcf hof
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hb : gpr32 f 5 = 0#32 - (BitVec.ofBool ((BitVec.ofNat 32 op - 19#32).usubOverflow 8#32)).setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hb] at hgpr
  clear hzf hsf hpf hcf hof
  have hx7 : gpr32 f 7 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  xstep Hc
  rw [hx7, hx12] at hgpr
  clear hzf hsf hpf hcf hof
  have hx12' : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  xstep Hc
  rw [hx12', cs_sext_ofNat (by omega)] at hgpr
  have hx7' : gpr32 f 7 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx7'] at hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx0] at hgpr
  clear hzf hsf hpf hcf hof
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4 : G3[4]! = sp - 56 := by
    rw [e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g0' : G3[0]! = wd := by rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4' : G4[4]! = sp - 56 - 8 := by rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → (f .GPR)[i]! = G3[i]! := by
    intro i hi; rw [hgpr, e4]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ [3, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 ∧ i ≠ 5 ∧ i ≠ 12 := by
      simp at hi; omega
    rw [rr i this.1, e3, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x89#32 := by
    rw [rr 1 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [rr 8 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by
    rw [rr 12 (by decide), e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hB : (BitVec.ofNat 32 op - 19#32).usubOverflow 8#32 = Jit.isCompare op := by
    simp only [BitVec.usubOverflow, Jit.isCompare, Jit.Op.LT, Sep.Op.SNE]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h; bv_omega
    · intro h; bv_omega
  have r5 : (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (if Jit.isCompare op then 3 else 0) := by
    rw [rr 5 (by decide), e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hB]; cases Jit.isCompare op <;> rfl
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw', r12, r5⟩
  iframe
