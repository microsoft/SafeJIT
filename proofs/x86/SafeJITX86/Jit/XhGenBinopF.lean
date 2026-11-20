/-
`gen_binop`: the generic path's fused compare-and-branch (`0x40dbf0` to the tail call of
`jump_to_pc_if`).
-/
import SafeJITX86.Jit.XhGenBinopU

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
/-- `cmp r13d, -1; jne 0x40dbf0; push 0; …; push 0; …` up to the `call emit` of `CMP rax, r15` at
`0x40dc0c`. -/
theorem xgbo_fa {f : Regs} {sp j : Addr} {o : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40d9ad#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o)
    (ho : o = 34 ∨ o = 35) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc0c#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x39#32 ∧ (f' .GPR)[8]!.setWidth 32 = 15#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 o := by simp only [gpr32]; rw [hG]; exact h13
  xstep Hc
  xstep Hc
  rw [hx13] at hrip
  replace hrip : f .RIP = 0x40dbf0#64 := by rw [hrip]; rcases ho with rfl | rfl <;> decide
  clear hzf hsf hpf hcf hof
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try (rw [hgpr])
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 56 - 8 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; rfl
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 56 - 8 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 7 → (f .GPR)[i]! = G2[i]! := by
    intro i h1 h2 h3 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide) (by decide) (by decide) (by decide), e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [rr i this.1 this.2.1 this.2.2.1 this.2.2.2.1, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide) (by decide) (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x39#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 15#32 := by
    rw [rr 8 (by decide) (by decide) (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [rr 9 (by decide) (by decide) (by decide) (by decide), e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
/-- After the `CMP` emit: `cmp r13d, 0x23; sete sil; …; add rsp, 0x18; add esi, 4` (`0x40dc11` to
`0x40dc2a`), setting up `jump_to_pc_if(j, cc, target)`. -/
theorem xgbo_fb {f : Regs} {sp j : Addr} {o t : Nat}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40dc11#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o)
    (ho : o = 34 ∨ o = 35) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [0#64, 0#64] -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40dc2a#64 ∧ (f' .GPR)[4]! = sp - 48 ∧ (f' .GPR)[7]! = j ∧
          (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if o = 35 then 5 else 4) ∧
          (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t⌝ -∗
        xgboPool sp [] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 o := by simp only [gpr32]; rw [hG]; exact h13
  xstep Hc
  rw [hx13] at hzf
  clear hsf hpf hcf hof
  xstep Hc
  have hz : (if BitVec.ofBool (BitVec.ofNat 32 o - 35#32 == 0) = 1#1 then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if o = 35 then 1 else 0) := by rcases ho with rfl | rfl <;> decide
  rw [hz] at hgpr
  clear hzf
  xstep Hc
  have hs : ∀ q : BitVec 64, BitVec.setWidth 64 (BitVec.setWidth 8
      (q &&& ~~~255#64 ||| BitVec.ofNat 64 (if o = 35 then 1 else 0))) = BitVec.ofNat 64 (if o = 35 then 1 else 0) := by
    intro q; split <;> bv_decide
  rw [hs] at hgpr
  have hx14 : gpr32 f 14 = BitVec.ofNat 32 t := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  xstep Hc
  rw [hx14] at hgpr
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 (if o = 35 then 1 else 0) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split <;> rfl
  xstep Hc
  rw [hx6] at hgpr
  clear hzf hsf hpf hcf hof
  have r4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if o = 35 then 5 else 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split <;> rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  iapply K $$ %f %⟨hcfg, hrip, r4, r7, r6, r2⟩
  iexact Hp

/-- The emitted `CMP rax, r15` of the fused branch. -/
abbrev xgboCmpB : List Byte := Jit.emitB 0 1 0x39 15 false 0 0

set_option maxHeartbeats 8000000 in
/-- The fused compare-and-branch: `ALU CMP 1 RAX R_FALSE; jumpToPcIf cc t` (`0x40d9ad` onwards, taking
the `jne` to `0x40dbf0`). -/
theorem xgbo_fu [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {i : Jit.JIn} {s : Jit.JS} {o t : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40d9ad#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o)
    (ho : o = 34 ∨ o = 35) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1040 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        (Jit.jexec (Jit.jumpToPcIf (some (if o = 35 then 5 else 4)) t) i
          { s with buf := s.buf ++ xgboCmpB }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L := xp_emitB_len 0 1 0x39 15 false 0 0
  iintro #Hc #HR #HΦ HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbo_fa hR hrip h13 ho hal hsl $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hc1, r7, r6, r2, r1, r8, r9⟩ Hp
  iapply xgbo_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x39) (reg := 15)
    (mem := false) (rm := 0) (disp := 0) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbo_fb (o := o) (t := t) hR2 (by rw [hrip2]; rfl)
    (by rw [hc2 13 (by decide), hc1 13 (by decide)]; exact h13) ho
    (by rw [hc2 14 (by decide), hc1 14 (by decide)]; exact h14) $$ Hc Hp
  iintro %f3 %⟨hcfg3, hrip3, h43, r73, r63, r23⟩ Hp
  iapply xgbo_jt (c := if o = 35 then 5 else 4) (t := t) (i := i) (s := { s with buf := s.buf ++ xgboCmpB }) hcfg3 hrip3 h43 r73 r63 r23 hal hsl hpr'
    (by split <;> omega) ht ht' hF (by simp only [List.length_append, xgboCmpB]; omega) $$ Hc HR HΦ [Hp Pj Hos HS] Fr K
  unfold xgboF; iframe
