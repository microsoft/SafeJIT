/-
`gen_binop`, integer path, `USHR` (`0x40e15e`): the argument set-up of the two emits
(`SHR eax, cl`; `TEST eax, eax`) and the `movslq nguards; add rsp, 0x20` before the inlined
`deopt_if(S)`.
-/
import SafeJITX86.Jit.XhGenBinopI0
import SafeJITX86.Jit.XhGenBinopE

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
/-- `push 0; xor r9d, r9d; mov r8d, 5; mov ecx, 0xd3; push 0; xor edx, edx; xor esi, esi; mov rdi, rbx`
(`0x40e15e` to the `call emit` at `0x40e177`). -/
theorem xgbi14_a {f : Regs} {sp j : Addr}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e15e#64) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e177#64 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xd3 ∧ (f' .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 5 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 56 - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rfl
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have rr : ∀ i, i ≠ 4 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = G1[i]! := by
    intro i a b c d; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1 this.2.1 this.2.2.1 this.2.2.2.1, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1, e1]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xd3 := by
    rw [rr 1 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 5 := by
    rw [rr 8 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [rr 9 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `push 0; xor r9d, r9d; xor r8d, r8d; push 0; mov ecx, 0x85; xor edx, edx; xor esi, esi; mov rdi, rbx`
(`0x40e17c` to the `call emit` at `0x40e192`). -/
theorem xgbi14_b {f : Regs} {sp j : Addr}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40e17c#64) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [0#64, 0#64] -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40e192#64 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 ∧ (f' .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [0#64, 0#64, 0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64, 0#64].length + 1)) = sp - 72 - 8 by simp only [List.length_cons, List.length_nil]; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 72 - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, 0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64, 0#64, 0#64].length + 1)) = sp - 72 - 8 - 8 by simp only [List.length_cons, List.length_nil]; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have rr : ∀ i, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = G1[i]! := by
    intro i a b c d e; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1, e1]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [rr 8 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [rr 9 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `movslq rbp, [rbx + 0x138]; add rsp, 0x20` (`0x40e197` to `0x40e1a2`). -/
theorem xgbi14_c {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {l : List (BitVec 64)}
    (hR : xgboR sp j 4 f) (hrip : f .RIP = 0x40e197#64) (hn : l.length = 4) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboF sp j p pmp dq os l s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40e1a2#64 ∧ (f' .GPR)[5]! = BitVec.ofNat 64 s.guards.length ∧
          (∀ i ∈ calleeSaved, i ≠ 5 → (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        xgboF sp j p pmp dq os [] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hgl, Gn, Kg⟩ := xgbi15_gn $$ HS
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try mside
  all_goals try pside
  have hsx := cs_sext_ofNat (a := s.guards.length) (by omega)
  rw [hsx] at hgpr
  ihave HS := Kg $$ Gn
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 56 - BitVec.ofNat 64 (8 * 4) := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  xstep Hc
  rcases l with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, l⟩⟩⟩⟩⟩ <;> simp at hn
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have rk : ∀ i, i ≠ 4 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i a b; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
  iapply K $$ %f %⟨⟨hcfg, r4, by rw [rk 3 (by decide) (by decide), h3]⟩, hrip, r5,
    fun i hi h5 => rk i (by simp [calleeSaved] at hi; omega) h5⟩
  iframe

end SafeJIT.X86.Sep
