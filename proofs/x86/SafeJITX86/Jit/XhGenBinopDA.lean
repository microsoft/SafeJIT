/-
`gen_binop`, `S_DOUBLE` path, arithmetic: the dispatch at `0x40a53d` and the entries
pushing `emit`'s stacked arguments (`0x40a53d` to `0x40a574`).
-/
import SafeJITX86.Jit.XhGenBinopDL

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- An arithmetic entry `push 0; xor r9d, r9d; xor r8d, r8d; mov ecx, OPC; push 1`. -/
theorem xgbd_pp {f : Regs} {sp j : Addr} {a : BitVec 64} {c : Nat}
    (ha : (a, c) ∈ [(0x40a565#64, 0xf5c), (0x40a7f0#64, 0xf58), (0x40a808#64, 0xf59), (0x40a749#64, 0xf5e)])
    (hR : xgboR sp j 0 f) (hrip : f .RIP = a) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = a + 15#64 ∧
          (∀ i, i ≠ 1 → i ≠ 4 → i ≠ 8 → i ≠ 9 → (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 c ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [1#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 56 - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 56 - 8 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 1#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have rr : ∀ i, i ≠ 1 → i ≠ 4 → i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
    intro i h1 h4 h8 h9; rw [hgpr, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r8 : (f .GPR)[8]!.setWidth 32 = 0#32 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  iapply K $$ %f %⟨⟨hcfg, r4, by rw [rr 3 (by decide) (by decide) (by decide) (by decide), h3]⟩,
    by rw [hrip]; rfl, rr,
    by rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl,
    r8, r9⟩
  iexact Hp)

set_option maxHeartbeats 8000000 in
/-- The arithmetic dispatch: `0x40a53d` to the shared `emit` set-up at `0x40a574`. -/
theorem xgbd_ar_ent {f : Regs} {sp j : Addr} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a53d#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (hop : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11) (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a574#64 ∧
          (∀ i ∈ [3, 12], (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (xgbdOpc op) ∧ (f' .GPR)[8]!.setWidth 32 = 0#32 ∧
          (f' .GPR)[9]!.setWidth 8 = 0#8⌝ -∗
        xgboPool sp [1#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 op := by simp only [gpr32]; rw [hG]; exact h5
  iintro #Hc Hp K
  rcases hop with rfl | rfl | rfl | rfl
  · xstep Hc
    xstep Hc
    rw [hx5] at hrip hzf hsf hof
    replace hrip : f .RIP = 0x40a546#64 := by rw [hrip]; decide
    xstep Hc
    replace hrip : f .RIP = 0x40a54c#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    have hx5' : gpr32 f 5 = BitVec.ofNat 32 8 := by simp only [gpr32]; rw [hgpr]; exact h5
    xstep Hc
    xstep Hc
    rw [hx5'] at hrip
    replace hrip : f .RIP = 0x40a7f0#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    iapply xgbd_pp (a := 0x40a7f0#64) (c := 0xf58) (by simp) ⟨hcfg, by rw [hgpr, h4], by rw [hgpr, h3]⟩
      hrip hal hsl $$ Hc Hp
    iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2, r1, r8, r9⟩ Hp
    rw [hgpr] at hk2
    simp only [BitVec.reduceAdd] at hrip2
    generalize hG2 : f2 .GPR = G2 at *
    clear hgpr
    xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, h42], by rw [hgpr, h32]⟩, hrip,
      fun i hi => by rw [hgpr, hk2 i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega)], by rw [hgpr]; exact r1, by rw [hgpr]; exact r8, by rw [hgpr]; exact r9⟩
    iexact Hp
  · xstep Hc
    xstep Hc
    rw [hx5] at hrip hzf hsf hof
    replace hrip : f .RIP = 0x40a546#64 := by rw [hrip]; decide
    xstep Hc
    replace hrip : f .RIP = 0x40a54c#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    have hx5' : gpr32 f 5 = BitVec.ofNat 32 9 := by simp only [gpr32]; rw [hgpr]; exact h5
    xstep Hc
    xstep Hc
    rw [hx5'] at hrip
    replace hrip : f .RIP = 0x40a555#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    have hx5m : gpr32 f 5 = BitVec.ofNat 32 9 := by simp only [gpr32]; rw [hgpr]; exact h5
    xstep Hc
    rw [hx5m] at hgpr
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    clear hzf hsf hpf hcf hof
    have hx5'' : gpr32 f 5 = BitVec.ofNat 32 9 := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
    xstep Hc
    xstep Hc
    rw [hx5''] at hrip
    replace hrip : f .RIP = 0x40a565#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    have hg : ∀ i, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
      intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [e1]
      simp (disch := omega) only [vector_set!_getElem!_ne]
    iapply xgbd_pp (a := 0x40a565#64) (c := 0xf5c) (by simp)
      ⟨hcfg, by rw [hg 4 (by decide), h4], by rw [hg 3 (by decide), h3]⟩ hrip hal hsl $$ Hc Hp
    iintro %f2 %⟨hR2, hrip2, hk2, r1, r8, r9⟩ Hp
    iapply K $$ %f2 %⟨hR2, by rw [hrip2]; rfl,
      fun i hi => by rw [hk2 i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega), hg i (by simp at hi; omega)], r1, r8, r9⟩
    iexact Hp
  · xstep Hc
    xstep Hc
    rw [hx5] at hrip
    replace hrip : f .RIP = 0x40a808#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    iapply xgbd_pp (a := 0x40a808#64) (c := 0xf59) (by simp) ⟨hcfg, by rw [hgpr, h4], by rw [hgpr, h3]⟩
      hrip hal hsl $$ Hc Hp
    iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2, r1, r8, r9⟩ Hp
    rw [hgpr] at hk2
    simp only [BitVec.reduceAdd] at hrip2
    generalize hG2 : f2 .GPR = G2 at *
    clear hgpr
    xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, h42], by rw [hgpr, h32]⟩, hrip,
      fun i hi => by rw [hgpr, hk2 i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega)], by rw [hgpr]; exact r1, by rw [hgpr]; exact r8, by rw [hgpr]; exact r9⟩
    iexact Hp
  · xstep Hc
    xstep Hc
    rw [hx5] at hrip hzf hsf hof
    replace hrip : f .RIP = 0x40a546#64 := by rw [hrip]; decide
    xstep Hc
    replace hrip : f .RIP = 0x40a740#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    have hx5' : gpr32 f 5 = BitVec.ofNat 32 11 := by simp only [gpr32]; rw [hgpr]; exact h5
    xstep Hc
    xstep Hc
    rw [hx5'] at hrip
    replace hrip : f .RIP = 0x40a749#64 := by rw [hrip]; decide
    clear hzf hsf hpf hcf hof
    iapply xgbd_pp (a := 0x40a749#64) (c := 0xf5e) (by simp) ⟨hcfg, by rw [hgpr, h4], by rw [hgpr, h3]⟩
      hrip hal hsl $$ Hc Hp
    iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2, r1, r8, r9⟩ Hp
    rw [hgpr] at hk2
    simp only [BitVec.reduceAdd] at hrip2
    generalize hG2 : f2 .GPR = G2 at *
    clear hgpr
    xstep Hc
    iapply K $$ %f %⟨⟨hcfg, by rw [hgpr, h42], by rw [hgpr, h32]⟩, hrip,
      fun i hi => by rw [hgpr, hk2 i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega)], by rw [hgpr]; exact r1, by rw [hgpr]; exact r8, by rw [hgpr]; exact r9⟩
    iexact Hp

section q
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xgbd_opc_lt (op : Nat) : xgbdOpc op < 65536 := by
  unfold xgbdOpc; repeat' split
  all_goals decide

set_option maxHeartbeats 8000000 in
/-- The `SSE` operation and the `MOVQ rax, xmm0` (`0x40a574` to `0x40a5a7`). -/
theorem xgbd_ar_em [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {op : Nat}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a574#64)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (xgbdOpc op)) (h8 : (f .GPR)[8]!.setWidth 32 = 0#32)
    (h9 : (f .GPR)[9]!.setWidth 8 = 0#8)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [1#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40a5a7#64 ∧ ∀ i ∈ [3, 12], (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64]
          { s with buf := s.buf ++ Jit.emitB 0xf2 0 (xgbdOpc op) 0 false 1 0 ++ Jit.emitB 0x66 1 0xf7e 0 false 0 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ HF K
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg : ∀ i, i ≠ 2 → i ≠ 6 → i ≠ 7 → G1[i]! = G0[i]! := by
    intro i h2 h6 h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_ec (l := []) (pfx := 0xf2) (w := 0) (opc := xgbdOpc op) (reg := 0) (mem := false) (rm := 1)
    (disp := 0) (by simp [xgboES])
    ⟨hcfg, by rw [hG1, hg 4 (by decide) (by decide) (by decide), h4]; rfl, by rw [hG1, hg 3 (by decide) (by decide) (by decide), h3]⟩
    hrip (Or.inl rfl) hal hsl
    (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3)
    (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hG1, hg 1 (by decide) (by decide) (by decide)]; exact h1)
    (by rw [hG1, hg 8 (by decide) (by decide) (by decide)]; exact h8)
    (by rw [hG1, hg 9 (by decide) (by decide) (by decide)]; exact h9)
    rfl rfl (by decide) (by decide) (xgbd_opc_lt op) (by decide) (by decide) (by decide) (by decide) (by omega)
    $$ Hc HR HΦ HF
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ HF
  simp only [BitVec.reduceAdd] at hrip2
  rw [hG1] at hk2
  clear hrip hgpr e1 hcfg
  generalize hGa : f2 .GPR = Ga at *
  replace h42 : Ga[4]! = sp - 72 := by rw [h42]; simp; bv_omega
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := 1#64)
  all_goals try (rw [h42])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  have e1 := hgpr
  generalize hGb : f .GPR = Gb at *
  have g4 : Gb[4]! = sp - 64 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e2 := hgpr
  generalize hGc : f .GPR = Gc at *
  have g4' : Gc[4]! = sp - 56 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e3 := hgpr
  generalize hGd : f .GPR = Gd at *
  have g4'' : Gd[4]! = sp - 56 - 8 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, g4']
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 56 - 8 - 8 by simp; bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4''])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e4 := hgpr
  generalize hGe : f .GPR = Ge at *
  have g4e : Ge[4]! = sp - 56 - BitVec.ofNat 64 (8 * 2) := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, g4'']; bv_omega
  have hge : ∀ i, i ≠ 4 → i ≠ 5 → i ≠ 11 → Ge[i]! = Ga[i]! := by
    intro i h4 h5 h11; rw [e4, e3, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e5 := hgpr
  generalize hGf : f .GPR = Gf at *
  have hgf : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → Gf[i]! = Ge[i]! := by
    intro i h1 h2 h6 h7 h8 h9; rw [e5]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have g3 : Gf[3]! = j := by
    rw [hgf 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hge 3 (by decide) (by decide) (by decide), h32]
  iapply xgbo_ec (l := []) (pfx := 0x66) (w := 1) (opc := 0xf7e) (reg := 0) (mem := false) (rm := 0)
    (disp := 0) (s := { s with buf := s.buf ++ Jit.emitB 0xf2 0 (xgbdOpc op) 0 false 1 0 }) (va := 0#64) (vd := 0#64) (by simp [xgboES])
    ⟨hcfg, by rw [hGf, hgf 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g4e]; rfl,
      by rw [hGf, g3]⟩
    hrip (Or.inl rfl) hal hsl
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [hge 3 (by decide) (by decide) (by decide), h32])
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hGf, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by show (s.buf ++ Jit.emitB 0xf2 0 (xgbdOpc op) 0 false 1 0).length + 16 < 2 ^ 29
        rw [List.length_append]; have := xp_emitB_len 0xf2 0 (xgbdOpc op) 0 false 1 0; omega)
    $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f3 %⟨hR3, hrip3, hk3⟩ HF
  simp only [BitVec.reduceAdd] at hrip3
  rw [hGf] at hk3
  iapply K $$ %f3 %⟨hR3, hrip3, fun i hi => by
    have hc : i ∈ calleeSaved := by simp at hi; rcases hi with rfl | rfl <;> decide
    have : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 11 := by
      simp at hi; omega
    rw [hk3 i hc, hgf i this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2.1,
      hge i this.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.1 this.2.2.2.2.2.2.2.2, hk2 i hc,
      hg i this.2.1 this.2.2.1 this.2.2.2.1]⟩
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  simp only [List.append_assoc]
  iframe

end q

end SafeJIT.X86.Sep
