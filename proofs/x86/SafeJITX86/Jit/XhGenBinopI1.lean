/-
`gen_binop`, integer path: the arithmetic tail `box_int(j, RAX); storeStack RAX (d-2) AT_INT`
(`0x40dc91` to the epilogue).
-/
import SafeJITX86.Jit.XhGenBinopN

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
/-- `pop r12; pop r13; jmp 0x40da0f` (`0x40dce5`). -/
theorem xgbi15_pp {f : Regs} {sp j : Addr} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40dce5#64) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40da0f#64⌝ -∗ xgboPool sp [] -∗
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
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have r3 : (f .GPR)[3]! = j := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, r4], by rw [hgpr, r3]⟩, hrip⟩
  iexact Hp

set_option hygiene false in
macro "xgbi15_cl" : tactic => `(tactic| ((try clear hzf); (try clear hsf); (try clear hpf); (try clear hcf); (try clear hof)))

section tl
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- The arithmetic tail `box_int(j, RAX); storeStack RAX k AT_INT` and the epilogue (`0x40dc91`). -/
theorem xgbi15_tl {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac}
    {pm' : Perm} {os : OS} {s : Jit.JS} {nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dc91#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hk : k < s.stype.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        { s with buf := s.buf ++ Jit.boxIntB Jit.RAX ++ xgboStB nl k,
                 stype := s.stype.set k 1, ssrc := s.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg1 : ∀ i, i ≠ 7 → G1[i]! = G0[i]! := by
    intro i hi; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g4 : G1[4]! = sp - 56 := by rw [hg1 4 (by decide), h4]; rfl
  have g3 : G1[3]! = j := by rw [hg1 3 (by decide), h3]
  have g7 : G1[7]! = j := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
  iapply xgbo_cl (l := []) (a := 0x40dc94#64) (t := 0x40d700#64) 22 (by simp [xgboCS])
    ⟨hcfg, by rw [hG1, g4]; simp, by rw [hG1, g3]⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  have M := box_int_spec (E := E) (Φ := Φ) (ra := 0x40dc94#64 + 5#64) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := j) (bs := s.buf) hcfg2 hrip2 rfl (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide), hG1, g7]) (by omega)
  rw [show BitVec.ofNat 64 (8 * 22) = 176#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  ihave HS := Kb $$ %(s.buf ++ Jit.boxIntB Jit.RAX) HB
  clear M
  simp only [BitVec.reduceAdd] at hrip3
  have hks : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2 i this.1, hG1, hg1 i this.2]
  generalize hG3 : f3 .GPR = G3 at *
  have q3 : G3[3]! = j := by rw [hks 3 (by decide), h3]
  have q12 : G3[12]! = G0[12]! := hks 12 (by decide)
  have q4 : G3[4]! = sp - 56 := by rw [h43, h42]; bv_omega
  rw [ptsN_eq_bytes 8 j, ← q3]
  xstep Hc with Pj (v := p)
  all_goals try (rw [hgpr])
  all_goals try mside
  rw [q3]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xgbi15_cl
  have e4 := hgpr
  generalize hG4 : f3 .GPR = G4 at *
  have g0 : G4[0]! = p := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [g0])
  all_goals try xgbo_side
  have hx6 : gpr32 f3 6 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have hx12 : gpr32 f3 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [q12]; exact h12
  xstep Hc
  rw [hx6, hx12] at hgpr
  xgbi15_cl
  have hx12' : gpr32 f3 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [q12]; exact h12
  xstep Hc
  rw [hx12', cs_sext_ofNat (by omega)] at hgpr
  have hx6' : gpr32 f3 6 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx6'] at hgpr
  xstep Hc
  xgbi15_cl
  have hx0 : gpr32 f3 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx0] at hgpr
  xgbi15_cl
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e5 := hgpr
  generalize hG5 : f3 .GPR = G5 at *
  have g4' : G5[4]! = sp - 56 := by
    rw [e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have g0' : G5[0]! = wd := by rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4'])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e6 := hgpr
  generalize hG6 : f3 .GPR = G6 at *
  have g4'' : G6[4]! = sp - 56 - 8 := by rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, g4']
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 3#64)
  all_goals try (rw [g4''])
  all_goals try mside
  ihave Hp := Kp $$ %(3#64) Hw
  have r4 : (f3 .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4'']; bv_omega
  have rr : ∀ i, i ≠ 4 → (f3 .GPR)[i]! = G5[i]! := by
    intro i hi; rw [hgpr, e6]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f3 .GPR)[3]! = j := by
    rw [rr 3 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q3
  have r7 : (f3 .GPR)[7]! = j := by
    rw [rr 7 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact q3
  have r6 : (f3 .GPR)[6]!.setWidth 32 = 0#32 := by
    rw [rr 6 (by decide), e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r2 : (f3 .GPR)[2]!.setWidth 32 = 1#32 := by
    rw [rr 2 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r1 : (f3 .GPR)[1]!.setWidth 32 = 0x89#32 := by
    rw [rr 1 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r8 : (f3 .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [rr 8 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f3 .GPR)[9]!.setWidth 8 = 1#8 := by
    rw [rr 9 (by decide), e5, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r12 : (f3 .GPR)[12]! = BitVec.ofNat 64 k := by
    rw [rr 12 (by decide), e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  have hbl : (Jit.boxIntB Jit.RAX).length ≤ 16 := by decide
  iapply xgbo_ec (s := { s with buf := s.buf ++ Jit.boxIntB Jit.RAX }) (va := 3#64) (vd := wd) (l := []) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (mem := true) (rm := 3)
    (disp := (((nl + k) * 8 : Nat) : Int)) (by simp [xgboES]) ⟨hcfg, r4, r3⟩ hrip (Or.inl rfl) hal hsl r7 r6 r2 r1
    r8 r9 rfl (by rw [BitVec.ofInt_natCast]; exact rw') (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp only [List.length_append]; omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; rw [ptsN_eq_bytes 8 j]; iframe
  iintro %f7 %⟨hR7, hrip7, hc7⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  obtain ⟨hcfg7, h47, h37⟩ := hR7
  iapply xgbo_ty (a := 0x40dcca#64) (T := 1) (dl := 0) (k := k) hcfg7 (by rw [hrip7]; rfl)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) h37
    (by rw [hc7 12 (by decide)]; exact r12) (by simpa using hk) (by decide) $$ Hc HS
  iintro %f8 %⟨hcfg8, hrip8, h48, hc8⟩ HS
  iapply xgbi15_pp (j := j) ⟨hcfg8, by rw [h48, h47]; simp, by rw [hc8 3 (by decide) (by decide), h37]⟩
    hrip8 hal hsl $$ Hc Hp
  iintro %f9 %⟨hR9, hrip9⟩ Hp
  iapply xgbo_end hR9 (Or.inl hrip9) hpr' $$ Hc [Hp Pj Hos HS] Fr K
  unfold xgboF
  iframe

end tl

end SafeJIT.X86.Sep
