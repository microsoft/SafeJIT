/-
`gen_binop`, `S_DOUBLE` path, arithmetic: `canon_nan`, the result store and the epilogue
(`0x40a5a7` to `0x40a5ff`), and the whole arithmetic branch from `0x40a53d`.
-/
import SafeJITX86.Jit.XhGenBinopDA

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
/-- `mov rdi, rbx; call canon_nan` (`0x40a5a7` to `0x40a5af`), two qwords pushed. -/
theorem xgbd_ar_cn [SafeJIT.Holds canon_nan_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a5a7#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a5af#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ Jit.canonNanB Jit.RAX } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg : ∀ i, i ≠ 7 → G1[i]! = G0[i]! := by
    intro i h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_cl (l := [0#64, 0#64]) (a := 0x40a5aa#64) (t := 0x4090f0#64) 42 (by simp [xgboCS])
    ⟨hcfg, by rw [hG1, hg 4 (by decide), h4]; rfl, by rw [hG1, hg 3 (by decide), h3]⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_cons, List.length_nil] at h42
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  have M := canon_nan_spec (os := os) (E := E) (Φ := Φ) (ra := 0x40a5aa#64 + 5#64) (dq' := .own 1)
    (pm' := rwPerm) (pm := pm) (j := j) (bs := s.buf)
    hcfg2 hrip2 rfl (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3) hl
  rw [show BitVec.ofNat 64 (8 * 42) = 336#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  ihave HS := Kb $$ HB
  have hk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2 i this.1, hG1, hg i this.2]
  simp only [BitVec.reduceAdd] at hrip3
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; simp; bv_omega, by rw [hk' 3 (by decide), h3]⟩, hrip3, hk'⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- The result store's set-up `mov rax, [rbx]; …; push rax; push 3` (`0x40a5af` to `call emit`
at `0x40a5db`), two qwords pushed. -/
theorem xgbd_ar_st {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {nl k : Nat}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a5af#64) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k)
    (hnl : nl + k < 2 ^ 20) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
      xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f' w, ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40a5db#64 ∧ (f' .GPR)[3]! = j ∧
          (f' .GPR)[7]! = j ∧ (f' .GPR)[6]!.setWidth 32 = 0#32 ∧ (f' .GPR)[2]!.setWidth 32 = 1#32 ∧
          (f' .GPR)[1]!.setWidth 32 = 0x89#32 ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 1#8 ∧ w.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 k⌝ -∗
        xgboF sp j p pmp dq os [3#64, w, 0#64, 0#64] s -∗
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
  clear hzf hsf hpf hcf hof
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g0 : G1[0]! = p := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [g0])
  all_goals try xgbo_side
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx6, hx12] at hgpr
  clear hzf hsf hpf hcf hof
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hx12' : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx12', cs_sext_ofNat (by omega)] at hgpr
  have hx6' : gpr32 f 6 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx6'] at hgpr
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx0] at hgpr
  clear hzf hsf hpf hcf hof
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g4 : G3[4]! = sp - 72 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e2]
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact h4
  have g0' : G3[0]! = wd := by rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64, 0#64].length + 1)) = sp - 72 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 wd)
  all_goals try (rw [g4])
  all_goals try (rw [g0'])
  all_goals try mside
  ihave Hp := Kp $$ %wd Hw
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4' : G4[4]! = sp - 72 - 8 := by rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [wd, 0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([wd, 0#64, 0#64].length + 1)) = sp - 72 - 8 - 8 by simp; bv_omega]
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
    rw [rr 6 (by decide), e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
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
  have rw' : wd.setWidth 32 = BitVec.ofNat 32 ((nl + k) * 8) := by
    subst hwd; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    rw [Nat.add_mul]
  iapply K $$ %f %wd %⟨⟨hcfg, r4, r3⟩, hrip, r3, r7, r6, r2, r1, r8, r9, rw', r12⟩
  iframe

theorem xgbd_canonNanB_len : (Jit.canonNanB Jit.RAX).length ≤ 40 := by
  have := xp_emitB_len 0 1 (Jit.ALU_CMP <<< 3 ||| 1) Jit.R_INTBOX false Jit.RAX 0
  have := xgbo_liB_len Jit.RAX Jit.CANON_NAN.toInt
  simp only [Jit.canonNanB, List.length_append, Jit.le32, List.length_cons, List.length_nil]
  omega

set_option maxHeartbeats 8000000 in
/-- The arithmetic branch of the double path: from the dispatch at `0x40a53d` (both operands
loaded) to the epilogue. -/
theorem xgbd_ar [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds canon_nan_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS} {op nl k : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a53d#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 k) (hop : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11)
    (hnl : nl + k < 2 ^ 20) (hk : k < s.stype.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        { s with buf := s.buf ++ xgbdArB op nl k, stype := s.stype.set k 2, ssrc := s.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hA := xp_emitB_len 0xf2 0 (xgbdOpc op) 0 false 1 0
  have hB := xp_emitB_len 0x66 1 0xf7e 0 false 0 0
  have hC := xgbd_canonNanB_len
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd_ar_ent hR hrip h5 hop hal hsl $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hk1, r1, r8, r9⟩ Hp
  iapply xgbd_ar_em (op := op) (s := s) hR1 hrip1 r1 r8 r9 hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hk2⟩ HF
  iapply xgbd_ar_cn hR2 hrip2 hal hsl (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
  iintro %f3 %⟨hR3, hrip3, hk3⟩ HF
  iapply xgbd_ar_st (nl := nl) (k := k) hR3 hrip3
    (by rw [hk3 12 (by decide), hk2 12 (by simp), hk1 12 (by simp)]; exact h12) hnl hal hsl $$ Hc Pnl HF
  iintro %f4 %w %⟨hR4, hrip4, r3, r7, r6, r2, r1, r8, r9, hw, r12⟩ HF
  iapply xgbo_ec (l := [0#64, 0#64]) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (mem := true) (rm := 3)
    (disp := (((nl + k) * 8 : Nat) : Int)) (by simp [xgboES]) hR4 hrip4 (Or.inr rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
  iintro %f5 %⟨⟨hcfg5, h45, h35⟩, hrip5, hc5⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbo_ty (a := 0x40a5e0#64) (T := 2) (dl := 32) (k := k) hcfg5 (by rw [hrip5]; rfl)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) h35 (by rw [hc5 12 (by decide)]; exact r12) (by simpa using hk)
    (by decide) $$ Hc HS
  iintro %f6 %⟨hcfg6, hrip6, h46, hc6⟩ HS
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  iapply xgbo_end (s := { s with buf := s.buf ++ xgbdArB op nl k, stype := s.stype.set k 2,
                                 ssrc := s.ssrc.set k (-1) })
    ⟨hcfg6, by rw [h46, h45]; simp; bv_omega, by rw [hc6 3 (by decide) (by decide), h35]⟩
    (Or.inr hrip6) hpr' $$ Hc [Hp Pj Hos HS] Fr K
  unfold xgboF
  simp only [xgbdArB, List.append_assoc]
  iframe

end SafeJIT.X86.Sep
