/-
`gen_binop`, `S_DOUBLE` compare branch: the stack drops, the `r13` branches, the fused tail and the store set-up.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7A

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
/-- `add rsp, 0x20` at `0x40e42f` (or `0x40e4e0; jmp 0x40e433`). -/
theorem xgbd7_add {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {wa wb wc wd : BitVec 64}
    (hR : xgboR sp j 4 f) (hrip : f .RIP = 0x40e42f#64 ∨ f .RIP = 0x40e4e0#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [wa, wb, wc, wd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40e433#64 ∧ xgbd7V V f'⌝ -∗ xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 88 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave Hp := xgbo_drop (l := [wb, wc, wd]) (by simp) $$ Hp
  ihave Hp := xgbo_drop (l := [wc, wd]) (by simp) $$ Hp
  ihave Hp := xgbo_drop (l := [wd]) (by simp) $$ Hp
  ihave Hp := xgbo_drop (l := []) (by simp) $$ Hp
  rcases hrip with hrip | hrip
  · xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv⟩
    iexact Hp
  · xstep Hc
    xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv⟩
    iexact Hp

set_option maxHeartbeats 8000000 in
/-- `0x40e44e`: `pop rax; pop rdx; cmp r13d, -1; je 0x40e5b0`. -/
theorem xgbd7_p1 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40e44e#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧
          f' .RIP = (if V[13]!.setWidth 32 = 0xffffffff#32 then 0x40e5b0#64 else 0x40e45a#64) ∧
          xgbd7V V f'⌝ -∗ xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  have h13 := hV 13 (by simp)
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
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have rr : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → G2[i]! = G0[i]! := by
    intro i h0 h2 h4'; rw [e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r4 : G2[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have hx13 : gpr32 f 13 = V[13]!.setWidth 32 := by
    simp only [gpr32]; rw [hG2, rr 13 (by decide) (by decide) (by decide), h13]
  xstep Hc
  rw [hx13] at hzf hsf hcf hof
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by rw [hgpr]; exact r4, by rw [hgpr, rr 3 (by decide) (by decide) (by decide)]; exact h3⟩,
    by rw [hrip]; (repeat' split) <;> (first | rfl | (exfalso; bv_decide)),
    fun i hi => by
      rw [hgpr, rr i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)]; exact hV i hi⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
/-- `0x40e585`: `pop r9; pop r10; cmp r13d, -1; jne 0x40e45a; cmp r15d, 0x18; jne 0x40e5b0`, then the
set-up of `ALUI(j, OR, 0, RAX, 1)` up to its call at `0x40e5ab`. -/
theorem xgbd7_p2 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40e585#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧
          f' .RIP = (if V[13]!.setWidth 32 = 0xffffffff#32 then
            (if V[15]!.setWidth 32 = 0x18#32 then 0x40e5ab#64 else 0x40e5b0#64) else 0x40e45a#64) ∧
          xgbd7V V f' ∧
          (f' .RIP = 0x40e5ab#64 → (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 ∧
            (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 ∧ (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 ∧
            (f' .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 1)⌝ -∗ xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  have h13 := hV 13 (by simp)
  have h15 := hV 15 (by simp)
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
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have rr : ∀ i, i ≠ 9 → i ≠ 10 → i ≠ 4 → G2[i]! = G0[i]! := by
    intro i h0 h2 h4'; rw [e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g4' : G2[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have g3 : G2[3]! = j := by rw [rr 3 (by decide) (by decide) (by decide)]; exact h3
  have gV : ∀ i ∈ [3, 12, 13, 14, 15], G2[i]! = V[i]! := fun i hi => by
    rw [rr i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)]; exact hV i hi
  have hx13 : gpr32 f 13 = V[13]!.setWidth 32 := by
    simp only [gpr32]; rw [hG2, rr 13 (by decide) (by decide) (by decide), h13]
  xstep Hc
  rw [hx13] at hzf hsf hcf hof
  xstep Hc
  split at hrip
  · iapply K $$ %f %⟨⟨hcfg, by rw [hgpr]; exact g4', by rw [hgpr]; exact g3⟩,
      by rw [hrip]; (repeat' split) <;> (first | rfl | (exfalso; bv_decide)),
      fun i hi => by rw [hgpr]; exact gV i hi, fun h => by rw [hrip] at h; exact absurd h (by decide)⟩
    iexact Hp
  have hx15 : gpr32 f 15 = V[15]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr, rr 15 (by decide) (by decide) (by decide), h15]
  xstep Hc
  rw [hx15] at hzf hsf hcf hof
  xstep Hc
  split at hrip
  · iapply K $$ %f %⟨⟨hcfg, by rw [hgpr]; exact g4', by rw [hgpr]; exact g3⟩,
      by rw [hrip]; (repeat' split) <;> (first | rfl | (exfalso; bv_decide)),
      fun i hi => by rw [hgpr]; exact gV i hi, fun h => by rw [hrip] at h; exact absurd h (by decide)⟩
    iexact Hp
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hv : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = V[i]! := by
    intro i hi; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; apply gV; simp)
  iapply K $$ %f %⟨⟨hcfg, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4',
      by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3⟩,
    by rw [hrip]; (repeat' split) <;> (first | rfl | (exfalso; bv_decide)), hv,
    fun _ => ⟨by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3,
      by xgr, by xgr, by xgr, by xgr⟩⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
/-- The fused tail `0x40e475`: `cmp r13d, 0x23; sete dl; cmp r15d, 0x18; sete al; cmp al, dl;
setne sil; jmp 0x40dc19; movzx esi, sil; mov edx, r14d; mov rdi, rbx; add rsp, 0x18; add esi, 4`. -/
theorem xgbd7_fb {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64} {o t : Nat} {ng : Prop}
    [Decidable ng]
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40e475#64) (hV : xgbd7V V f)
    (h13 : V[13]!.setWidth 32 = BitVec.ofNat 32 o) (ho : o = 34 ∨ o = 35)
    (h14 : V[14]!.setWidth 32 = BitVec.ofNat 32 t) (hng : V[15]!.setWidth 32 = 0x18#32 ↔ ng) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40dc2a#64 ∧ (f' .GPR)[4]! = sp - 48 ∧ (f' .GPR)[7]! = j ∧
          (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if (o = 35) ≠ ng then 5 else 4) ∧
          (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t⌝ -∗
        xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  unfold xgbd7V at hV
  have g13 := hV 13 (by simp)
  have g14 := hV 14 (by simp)
  have g15 := hV 15 (by simp)
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 o := by simp only [gpr32]; rw [hG, g13]; exact h13
  xstep Hc
  rw [hx13] at hzf
  clear hsf hpf hcf hof
  xstep Hc
  have hz : (if BitVec.ofBool (BitVec.ofNat 32 o - 35#32 == 0) = 1#1 then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if o = 35 then 1 else 0) := by rcases ho with rfl | rfl <;> decide
  rw [hz] at hgpr
  clear hzf
  have hx15 : gpr32 f 15 = V[15]!.setWidth 32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g15]
  xstep Hc
  rw [hx15] at hzf
  clear hsf hpf hcf hof
  xstep Hc
  clear hzf
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e6 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have hx6 : G6[6]!.setWidth 32 = BitVec.ofNat 32 (if (o = 35) ≠ ng then 1 else 0) := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hy := hng
    generalize hc : (if (o = 35) ≠ ng then 1 else 0) = c
    rcases ho with rfl | rfl <;> by_cases hn : ng <;> simp only [hn, iff_true, iff_false] at hy <;>
      simp [hn] at hc <;> subst hc <;> bv_decide
  have g64 : G6[4]! = sp - 72 := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; bv_omega
  have g63 : G6[3]! = j := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have hx14 : gpr32 f 14 = BitVec.ofNat 32 t := by
    simp only [gpr32]; rw [hG6, e6]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g14]; exact h14
  xstep Hc
  rw [hx14] at hgpr
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hx6' : gpr32 f 6 = BitVec.ofNat 32 (if (o = 35) ≠ ng then 1 else 0) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hx6
  xstep Hc
  rw [hx6'] at hgpr
  clear hzf hsf hpf hcf hof
  have r4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g64]; bv_omega
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g63
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if (o = 35) ≠ ng then 5 else 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split <;> rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  iapply K $$ %f %⟨hcfg, hrip, r4, r7, r6, r2⟩
  iexact Hp

end SafeJIT.X86.Sep
