/-
`gen_binop`, `S_INT` compare operators: the condition code (`0x40db8c`, from `CSWTCH_63` at
`0x419b80`) and the set-up of the `CMP rax, rcx` emit (to `call emit` at `0x40dbc2`), and the pops
after it.
-/
import SafeJITX86.Jit.XhGenBinopI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `CSWTCH_63`: the condition codes of `LT` … `SEQ`. -/
def xgbic14Tab : List Nat := [0xc, 0xe, 0xf, 0xd, 4, 5, 4]

theorem xgbic14_tab_has : ∀ a, a < 7 →
    RoHas (BitVec.ofNat 64 (0x419b80 + 4 * a)) (bytesOf 4 (BitVec.ofNat 32 (xgbic14Tab.getD a 0))) := by
  decide +kernel

theorem xgbic14_tab {pm : Perm} {a : Nat} (h : a < 7) [G : EngineGS] :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419b80 + 4 * a)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (xgbic14Tab.getD a 0))) :=
  rtCtx_ro.trans (roImg_bytes (xgbic14_tab_has a h))

theorem xgbic14_cc : ∀ op, Jit.isCompare op = true →
    Jit.compareCc op = if op = 26 then 5 else xgbic14Tab.getD (op - 19) 0 := by
  intro op h
  simp only [Jit.isCompare, Jit.Op.LT, Sep.Op.SNE, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have : op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xgbic14_cc_lt (op : Nat) : Jit.compareCc op < 16 := by
  unfold Jit.compareCc; repeat' split
  all_goals decide

theorem xgbic14_ja : ∀ a, a < 8 → ¬(BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow 7#32) = 0#1 ∧
    BitVec.ofBool (BitVec.ofNat 32 a - 7#32 == 0) = 0#1) := by decide

theorem xgbic14_je7 : (BitVec.ofBool (BitVec.ofNat 32 7 - 7#32 == 0) = 1#1) := by decide

theorem xgbic14_je : ∀ a, a < 7 → ¬(BitVec.ofBool (BitVec.ofNat 32 a - 7#32 == 0) = 1#1) := by decide

theorem xgbic14_lea0 : ∀ k, k < 8 → BitVec.ofNat 32 (k + 19) + BitVec.setWidth 32 18446744073709551597#64 =
    BitVec.ofNat 32 (k + 19 - 19) := by decide

theorem xgbic14_lea (x : BitVec 64) (op : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : 19 ≤ op) (h2 : op ≤ 26) :
    (((x + 18446744073709551597#64).setWidth 32).setWidth 64).setWidth 32 = BitVec.ofNat 32 (op - 19) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
    BitVec.setWidth_add _ _ (by decide), h]
  obtain ⟨k, rfl⟩ : ∃ k, op = k + 19 := ⟨op - 19, by omega⟩
  exact xgbic14_lea0 k (by omega)

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xgbic14_ad0 : ∀ a, a < 8 → BitVec.setWidth 64 (BitVec.ofNat 32 a) <<< 2#2 + 4274528#64 =
    BitVec.ofNat 64 (4274528 + 4 * a) := by decide

theorem xgbic14_ad (x : BitVec 64) (op : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : 19 ≤ op) (h2 : op ≤ 26) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551597#64)) <<< 2#2 + 4274528#64 =
      BitVec.ofNat 64 (4274528 + 4 * (op - 19)) := by
  have := xgbic14_lea x op h h1 h2
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at this
  rw [this]; exact xgbic14_ad0 _ (by omega)

set_option maxHeartbeats 8000000 in
/-- `push 0; mov r8d, 1; mov rdi, rbx; xor r9d, r9d; push 0; mov ecx, 0x39; mov edx, 1; xor esi, esi`
(`0x40dba6` to `call emit` at `0x40dbc2`). -/
theorem xgbic14_a2 {f : Regs} {sp j : Addr}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dba6#64) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dbc2#64 ∧
          (∀ i ∈ [3, 5, 12, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x39#32 ∧ (f' .GPR)[8]!.setWidth 32 = 1#32 ∧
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
  have rr : ∀ i, i ≠ 4 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G1[i]! := by
    intro i a b c d; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have rk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp at hi; omega
    rw [rr i this.1 this.2.1 this.2.2.1 this.2.2.2.1, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x39#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 1#32 := by
    rw [rr 8 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [rr 9 (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_decide
  iapply K $$ %f %⟨⟨hcfg, r4, r3⟩, hrip, rk, r7, r6, r2, r1, r8, r9⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- `lea eax, [rbp - 19]; cmp eax, 7; ja; mov ebp, 5; je; mov ebp, [CSWTCH_63 + 4 rax]; push 0; …;
push 0; …` up to the `call emit` of `CMP rax, rcx` at `0x40dbc2`. -/
theorem xgbic14_a {f : Regs} {pm : Perm} {sp j : Addr} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40db8c#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (hc : Jit.isCompare op = true) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dbc2#64 ∧
          (∀ i ∈ [3, 12, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc op) ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x39#32 ∧ (f' .GPR)[8]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  have hcc := xgbic14_cc op hc
  have hop : 19 ≤ op ∧ op ≤ 26 := by
    simp only [Jit.isCompare, Jit.Op.LT, Sep.Op.SNE, decide_eq_true_eq, Bool.and_eq_true] at hc; omega
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR Hp K
  ihave %hpr := rtCtx_pm $$ HR
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (op - 19) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xgbic14_lea _ _ h5 hop.1 hop.2
  xstep Hc
  rw [hx0] at hzf hcf
  clear hsf hpf hof
  xstep Hc
  rw [if_neg (xgbic14_ja _ (by omega))] at hrip
  xstep Hc
  xstep Hc
  by_cases h26 : op = 26
  · subst h26
    rw [if_pos (by decide)] at hrip
    have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc 26) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; decide
    have rr : ∀ i, i ≠ 0 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
      intro i a b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    iapply xgbic14_a2 (E := E) (Φ := Φ) (f := f) (j := j)
      ⟨hcfg, by rw [rr 4 (by decide) (by decide)]; simpa using h4, by rw [rr 3 (by decide) (by decide)]; exact h3⟩
      hrip $$ Hc Hp
    iintro %f' %⟨hR', hrip', hk', h7', h6', h2', h1', h8', h9'⟩ Hp
    iapply K $$ %f' %⟨hR', hrip', ?_, by rw [hk' 5 (by simp)]; exact r5, h7', h6', h2', h1', h8', h9'⟩ Hp
    intro i hi
    have : i ≠ 0 ∧ i ≠ 5 := by simp at hi; omega
    rw [hk' i (by simp at hi ⊢; omega), rr i this.1 this.2]
  · rw [if_neg (xgbic14_je _ (by omega))] at hrip
    ihave #Hj := xgbic14_tab (pm := pm) (a := op - 19) (by omega) $$ HR
    xstep Hc with Hj (v := BitVec.ofNat 32 (xgbic14Tab.getD (op-19) 0))
    all_goals try (rw [xgbic14_ad _ _ h5 hop.1 hop.2])
    all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
    all_goals try (exact hdat.load4 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
    have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (Jit.compareCc op) := by
      rw [hgpr, hcc, if_neg h26]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    have rr : ∀ i, i ≠ 0 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
      intro i a b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    iapply xgbic14_a2 (E := E) (Φ := Φ) (f := f) (j := j)
      ⟨hcfg, by rw [rr 4 (by decide) (by decide)]; simpa using h4, by rw [rr 3 (by decide) (by decide)]; exact h3⟩
      hrip $$ Hc Hp
    iintro %f' %⟨hR', hrip', hk', h7', h6', h2', h1', h8', h9'⟩ Hp
    iapply K $$ %f' %⟨hR', hrip', ?_, by rw [hk' 5 (by simp)]; exact r5, h7', h6', h2', h1', h8', h9'⟩ Hp
    intro i hi
    have : i ≠ 0 ∧ i ≠ 5 := by simp at hi; omega
    rw [hk' i (by simp at hi ⊢; omega), rr i this.1 this.2]


theorem xgbic14_x1 : ∀ c, c < 16 → BitVec.ofNat 32 c ^^^ 1#32 = BitVec.ofNat 32 (c ^^^ 1) := by decide

theorem xgbic14_cmov {o c : Nat} (ho : o = 34 ∨ o = 35) :
    (if BitVec.ofBool (BitVec.ofNat 32 o - 35#32 == 0) = 0#1 then BitVec.ofNat 32 (c ^^^ 1) else BitVec.ofNat 32 c) =
      BitVec.ofNat 32 (if o = 35 then c else c ^^^ 1) := by
  rcases ho with rfl | rfl
  · rw [if_pos (by decide), if_neg (by decide)]
  · rw [if_neg (by decide), if_pos rfl]

set_option maxHeartbeats 8000000 in
/-- `pop rdi; pop r8` after the `CMP` emit (`0x40dbc7` to `0x40dbca`). -/
theorem xgbic14_pop {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40dbc7#64) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dbca#64 ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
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

set_option maxHeartbeats 8000000 in
/-- The fused branch's set-up: `cmp r13d, -1; je …; mov eax, ebp; mov edx, r14d; mov rdi, rbx; xor eax, 1;
cmp r13d, 0x23; cmovne ebp, eax; add rsp, 8; mov esi, ebp; jmp` (`0x40dbca` to `0x40dc2a`). -/
theorem xgbic14_fb {f : Regs} {sp j : Addr} {o t c : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dbca#64) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o)
    (ho : o = 34 ∨ o = 35) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 c) (hc : c < 16) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40dc2a#64 ∧ (f' .GPR)[4]! = sp - 48 ∧ (f' .GPR)[7]! = j ∧
          (f' .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if o = 35 then c else c ^^^ 1) ∧
          (f' .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  iintro #Hc K
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 o := by simp only [gpr32]; rw [hG]; exact h13
  xstep Hc
  rw [hx13] at hzf
  clear hsf hpf hcf hof
  xstep Hc
  rw [if_neg (by rcases ho with rfl | rfl <;> decide)] at hrip
  clear hzf
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  have hx14 : gpr32 f 14 = BitVec.ofNat 32 t := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  xstep Hc
  rw [hx14] at hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 c := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  xstep Hc
  rw [hx0] at hgpr
  clear hzf hsf hpf hcf hof
  have hx13' : gpr32 f 13 = BitVec.ofNat 32 o := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  xstep Hc
  rw [hx13'] at hzf
  clear hsf hpf hcf hof
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 (c ^^^ 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]; exact xgbic14_x1 c hc
  have hx5' : gpr32 f 5 = BitVec.ofNat 32 c := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hx0', hx5', xgbic14_cmov ho] at hgpr
  clear hzf
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hx5'' : gpr32 f 5 = BitVec.ofNat 32 (if o = 35 then c else c ^^^ 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  xstep Hc
  rw [hx5''] at hgpr
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (if o = 35 then c else c ^^^ 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 t := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  iapply K $$ %f %⟨hcfg, hrip, r4, r7, r6, r2⟩

end SafeJIT.X86.Sep
