/-
`gen_binop`, `S_INT` compare operators, unfused: `set_bool` (`0x40a6ca` to `0x40ae8a`) and the set-up
of the result store's `emit` (`0x40ae8a` to `call emit` at `0x40aeb6`), and the pops after it.
-/
import SafeJITX86.Jit.XhGenBinopIC1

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
/-- The result store's set-up: `mov rax, [rbx]; …; push rax; push 3` (`0x40ae8a` to the `call emit` at
`0x40aeb6`). -/
theorem xgbic14_sa {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40ae8a#64) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [] s -∗
      (∀ f' w, ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40aeb6#64 ∧
          (∀ i ∈ [3, 5, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x89#32 ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 k⌝ -∗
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
  all_goals try (rw [hG])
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
  clear hzf hsf hpf hcf hof
  have hx12' : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx12', cs_sext_ofNat (by omega)] at hgpr
  have hx2' : gpr32 f 2 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx2'] at hgpr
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
    rw [e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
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
    rw [rr 3 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ [3, 5, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 9 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 7 ∧ i ≠ 12 := by
      simp at hi; omega
    rw [rr i this.1, e3, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x89#32 := by
    rw [rr 1 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [rr 8 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by
    rw [rr 12 (by decide), e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9, rw', r12⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `cmp r13d, -1; je; mov esi, ebp; mov rdi, rbx; call set_bool` (`0x40a6ca` to `0x40ae8a`). -/
theorem xgbic14_sb [SafeJIT.Holds set_bool_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac}
    {os : OS} {s : Jit.JS} {c : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a6ca#64) (h13 : (f .GPR)[13]!.setWidth 32 = 0xffffffff#32)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 c) (hc : c < 16)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40ae8a#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ Jit.setBoolB c } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  have hx13 : gpr32 f 13 = 0xffffffff#32 := by simp only [gpr32]; rw [hG]; exact h13
  xstep Hc
  xstep Hc
  rw [hx13] at hrip
  replace hrip : f .RIP = 0x40ae80#64 := by rw [hrip]; decide
  clear hzf hsf hpf hcf hof
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hg : ∀ i, i ≠ 6 → i ≠ 7 → G2[i]! = G0[i]! := by
    intro i h6 h7; rw [e2]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_cl (l := []) (a := 0x40ae85#64) (t := 0x409270#64) 36 (by simp [xgboCS])
    ⟨hcfg, by rw [hG2, hg 4 (by decide) (by decide), h4]; simp,
      by rw [hG2, hg 3 (by decide) (by decide), h3]⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
  have M := set_bool_spec (os := os) (E := E) (Φ := Φ) (ra := 0x40ae85#64 + 5#64) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (j := j) (bs := s.buf) (cc := c) hcfg2 hrip2 rfl
    (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide), hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact h3)
    (by rw [hk2 6 (by decide), hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
    hc hl
  rw [show BitVec.ofNat 64 (8 * 36) = 288#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  ihave HS := Kb $$ HB
  have hk : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2 i this.1, hG2, hg i this.2.1 this.2.2]
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; simp; bv_omega, by rw [hk 3 (by decide), h3]⟩, hrip3, hk⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `pop rcx; pop rsi; jmp` after the store's `call emit` (`0x40aed6` to `0x40a50f`). -/
theorem xgbic14_pc {f : Regs} {sp j : Addr} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40aed6#64) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a50f#64⌝ -∗ xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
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
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have r3 : (f .GPR)[3]! = j := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip⟩
  iexact Hp

end SafeJIT.X86.Sep
