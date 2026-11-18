/-
`gen_binop`, `S_DOUBLE` compare branch: the unfused result store (`0x40b0b0` to the epilogue).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7C
import SafeJITX86.Jit.XhGenBinopD7D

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
/-- The store's set-up `0x40b0d1` to `0x40b0fd` (`r12 = k`, pushes `(nl + k) * 8` and `3`). -/
theorem xgbd7_st {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40b0d1#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k) (hnl : nl + k < 2 ^ 20) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f' w, ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40b0fd#64 ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x89#32 ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 k⌝ -∗
        xgboF sp j p pmp dq os [3#64, w, va, vd] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp <;> bv_omega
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
  clear hzf hsf hpf hcf hof
  xstep Hc
  clear hzf hsf hpf hcf hof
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
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  xstep Hc
  rw [hx2, hx12] at hgpr
  clear hzf hsf hpf hcf hof
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hx12' : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  xstep Hc
  rw [hx12', cs_sext_ofNat (by omega)] at hgpr
  have hx2' : gpr32 f 2 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx2'] at hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx0] at hgpr
  clear hzf hsf hpf hcf hof
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4 : G3[4]! = sp - 72 := by
    rw [e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g0' : G3[0]! = wd := by rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([va, vd].length + 1)) = sp - 72 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4' : G4[4]! = sp - 72 - 8 := by rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd, va, vd].length + 1)) = sp - 72 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 4 → (f .GPR)[i]! = G3[i]! := by
    intro i hi; rw [hgpr, e4]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by
    rw [rr 3 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  have r7 : (f .GPR)[7]! = j := by
    rw [rr 7 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have r6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f .GPR)[1]!.setWidth 32 = 0x89#32 := by
    rw [rr 1 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [rr 8 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e3, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by
    rw [rr 12 (by decide), e3, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, r7, r6, r2, r1, r8, r9, rw', r12⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The unfused tail from `0x40b0b0`: `MOVZX`-to-`r15` emit, the store emit, the type update, the epilogue. -/
theorem xgbd7_ut [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {Gr : Vector (BitVec 64) 16}
    {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} {nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40b0b0#64) (hV : xgbd7V V f)
    (h12 : V[12]!.setWidth 32 = BitVec.ofNat 32 k) (hnl : nl + k < 2 ^ 20) (hk : k < s.stype.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        { s with buf := (s.buf ++ Jit.emitB 0 1 9 15 false 0 0) ++ xgboStB nl k,
                 stype := s.stype.set k 3, ssrc := s.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_sun hR hrip hV $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl)
    hal hsl hV1 hE1 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
  iapply xgbd7_st hR2 (by rw [hrip2]; rfl) (by rw [hV2 12 (by decide)]; exact h12) hnl $$ Hc Pnl HF
  iintro %f3 %w %⟨hR3, hrip3, r7, r6, r2, r1, r8, r9, hw, r12⟩ HF
  iapply xgbo_ec (s := { s with buf := s.buf ++ Jit.emitB 0 1 9 15 false 0 0 }) (l := [0#64, 0#64]) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (mem := true) (rm := 3)
    (disp := (((nl + k) * 8 : Nat) : Int)) (by simp [xgboES]) hR3 hrip3 (Or.inr rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
    (by have := xp_emitB_len 0 1 9 15 false 0 0; simp only [List.length_append]; omega) $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, hrip4, hc4⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  obtain ⟨hcfg4, h44, h34⟩ := hR4
  iapply xgbo_ty (a := 0x40b102#64) (T := 3) (dl := 32) (k := k)
    hcfg4 (by rw [hrip4]; rfl) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) h34
    (by rw [hc4 12 (by decide)]; exact r12) (by simpa using hk) (by decide) $$ Hc HS
  iintro %f5 %⟨hcfg, hrip, h45, hc5⟩ HS
  have h4 : (f5 .GPR)[4]! = sp - 56 := by rw [h45, h44]; simp <;> bv_omega
  have h3 : (f5 .GPR)[3]! = j := by rw [hc5 3 (by decide) (by decide), h34]
  generalize hG : f5 .GPR = G0 at *
  xstep Hc
  have r4 : (f5 .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by rw [hgpr, h4]; simp
  have r3 : (f5 .GPR)[3]! = j := by rw [hgpr, h3]
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  iapply xgbo_end ⟨hcfg, r4, r3⟩ (Or.inl hrip) hpr' $$ Hc [Hp Pj Hos HS] Fr K
  unfold xgboF
  iframe

set_option maxHeartbeats 8000000 in
/-- `call ALUI` at `0x40b0ab` (`ALUI(j, 6, 0, 0, 1)`, the negation's `xor eax, 1`). -/
theorem xgbd7_al [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
    {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40b0ab#64) (hV : xgbd7V V f)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 1)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40b0b0#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ aluI8B 6 0 0 1 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 := hR.2.2
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  iapply xgbo_cl (l := []) (t := 0x408d50#64) 34 (by simp [xgboCS]) hR hrip (by simp) $$ Hc Hp
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs Hra Kp
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  unfold xjOs
  icases Hos with ⟨W1, W2, W3, W4⟩
  have M := aluI8_os_spec (os := os) (E := E) (Φ := Φ) (ra := 0x40b0ab#64 + 5#64) (dq' := .own 1)
    (pm' := rwPerm) (pm := pm) (j := j) (bs := s.buf) (op := 6) (w := 0) (d := 0) (imm := 1)
    hcfg1 (by rw [hrip1]) rfl (by rw [h41]; simp; bv_omega) (by rw [h41]; simp; bv_omega)
    (by rw [hk1 7 (by decide)]; exact h7) (by rw [hk1 6 (by decide)]; exact h6)
    (by rw [hk1 2 (by decide)]; exact h2) (by rw [hk1 1 (by decide)]; exact h1)
    (by rw [hk1 8 (by decide)]; exact h8) (by decide) (by decide) (by decide) (by decide) (by decide) hl
  iapply M $$ HR HΦ Hs W1 W2 W3 W4 HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, W1, W2, W3, W4, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  ihave HS := Kb $$ %(s.buf ++ aluI8B 6 0 0 1) HB
  have hc : ∀ i ∈ [3, 12, 13, 14, 15], (f2 .GPR)[i]! = (f .GPR)[i]! := by
    intro i hi
    rw [hk2 i (by simp [calleeSaved] at hi ⊢; omega), hk1 i (by simp at hi; omega)]
  iapply K $$ %f2 %⟨⟨hcfg2, by rw [h42, h41]; simp; bv_omega, by rw [hc 3 (by decide), h3]⟩,
    by rw [hrip2]; rfl, fun i hi => by rw [hc i hi]; exact hV i hi⟩
  iframe

end SafeJIT.X86.Sep
