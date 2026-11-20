/-
`gen_binop`, integer path, DIV: `branch_fwd(j, CC_NE)` at `0x40df94` and the set-up of the following
`emit` (`mov ebp, eax`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `mov esi, 5; mov rdi, rbx; call branch_fwd` (`0x40df8c` → `0x40df99`). -/
theorem xgbi10_bf {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {v1 v2 : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40df8c#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [v1, v2] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40df99#64 ∧ (∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (s.buf.length + 2)⌝ -∗
        xgboF sp j p pmp dq os [v1, v2] { s with buf := s.buf ++ Jit.branchFwdB (some 5) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg1 : ∀ k, k ≠ 6 → k ≠ 7 → G1[k]! = G0[k]! := by
    intro k h6 h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_cl (l := [v1, v2]) (a := 0x40df94#64) (t := 0x40ba50#64) 24 (by simp [xgboCS])
    ⟨hcfg, by rw [hG1, hg1 4 (by decide) (by decide), h4]; rfl, by rw [hG1, hg1 3 (by decide) (by decide), h3]⟩
    hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul,
    BitVec.ofNat_eq_ofNat] at h42
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := 0x40df94#64 + 5#64) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := j) (bs := s.buf) (cc := some 5) hcfg2 hrip2 rfl (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by rw [hk2 6 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by intro c' hc'; cases hc'; decide) hl
  rw [show BitVec.ofNat 64 (8 * 24) = 192#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hax, Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  clear M
  simp only [BitVec.reduceAdd] at hrip3
  have hk : ∀ k ∈ calleeSaved, (f3 .GPR)[k]! = G0[k]! := by
    intro k hk
    have : k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 7 := by simp [calleeSaved] at hk; omega
    rw [hk3 k hk, hk2 k this.1, hG1, hg1 k this.2.1 this.2.2]
  have hbl : (s.buf ++ Jit.branchFwdB (some 5)).length - 4 = s.buf.length + 2 := by
    simp [Jit.branchFwdB, Jit.le32]
  rw [hbl] at hax
  ihave HS := Kb $$ HB
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; bv_omega, by rw [hk 3 (by decide), h3]⟩, hrip3, hk, hax⟩
  iframe

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40df99` → `call emit` at `0x40dfb7` → `0x40dfbc`. -/
theorem xgbi10_eB2 {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40df99#64) {nz : Nat}
    (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 nz)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40dfbc#64 ∧ (∀ k ∈ calleeSaved, k ≠ 5 → (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 nz⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [0#64, 0#64]) { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 2) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [0#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 1#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([0#64, 0#64] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 nz := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← h0]; apply BitVec.eq_of_toNat_eq; simp
  have rk : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide) (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := [0#64, 0#64]) (va := 1#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x85) (reg := 1)
    (rm := 1) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk h5 => by rw [hk' k hk, rk k hk h5],
    by rw [hk' 5 (by decide), r5]⟩
  iframe

end

end SafeJIT.X86.Sep
