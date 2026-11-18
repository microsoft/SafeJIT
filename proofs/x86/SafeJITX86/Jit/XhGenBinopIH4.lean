/-
`gen_binop`, integer path, MUL/MOD: `branch_fwd(j, CC_NE)`, `add rsp, 0x20` and the shared ending
`0x40a9ef` (`emit(MOV RAX RDX)`, `pop r11; pop rbp; jmp 0x40a791`).
-/
import SafeJITX86.Jit.XhGenBinopIH3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `mov esi, 5; mov rdi, rbx; call branch_fwd` (start, call, return). -/
def xgbi11BF : List (BitVec 64 × BitVec 64 × BitVec 64) :=
  [(0x40adb0, 0x40adb8, 0x40adbd), (0x40a964, 0x40a96c, 0x40a971)]

/-- `add rsp, 0x20` (start, next). -/
def xgbi11AD : List (BitVec 64 × BitVec 64) := [(0x40addd, 0x40ade1), (0x40a960, 0x40a964)]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 16000000 in
theorem xgbi11_ad {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {a e : BitVec 64} {va vd vb vc : BitVec 64}
    (ha : (a, e) ∈ xgbi11AD) (hR : xgboR sp j 4 f) (hrip : f .RIP = a) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd, vb, vc] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = e ∧ ∀ k, k ≠ 4 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG0 : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  simp only [xgbi11AD, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  iapply K $$ %f %⟨⟨hcfg, by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; simp; bv_omega,
    by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]⟩,
    hrip,
    fun k k1 => by rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]⟩
  iframe)

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xgbi11_bf {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {l : List (BitVec 64)} {a c e : BitVec 64}
    (ha : (a, c, e) ∈ xgbi11BF) (hR : xgboR sp j l.length f) (hrip : f .RIP = a)
    (hn : l.length = 0 ∨ l.length = 2)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os l s -∗
      (∀ f', ⌜xgboR sp j l.length f' ∧ f' .RIP = e ∧ (∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (s.buf.length + 2)⌝ -∗
        xgboF sp j p pmp dq os l { s with buf := s.buf ++ Jit.branchFwdB (some 5) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  simp only [xgbi11BF, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩
  all_goals (
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg1 : ∀ k, k ≠ 6 → k ≠ 7 → G1[k]! = G0[k]! := by
    intro k h6 h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbo_cl (l := l) (a := c) (t := 0x408550#64) 24 (by rw [hc]; simp [xgboCS])
    ⟨hcfg, by rw [hG1, hg1 4 (by decide) (by decide), h4], by rw [hG1, hg1 3 (by decide) (by decide), h3]⟩
    (by rw [hrip, hc]; rfl) (by omega) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  have hA : (f2 .GPR)[4]!.toNat % 16 = 8 ∧ 200 ≤ (f2 .GPR)[4]!.toNat := by
    rw [h42]; rcases hn with hn | hn <;> simp only [hn, Nat.reduceAdd, Nat.reduceMul] <;> constructor <;> bv_omega
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := c + 5#64) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := j) (bs := s.buf) (cc := some 5) hcfg2 hrip2 rfl hA.1 hA.2
    (by rw [hk2 7 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by rw [hk2 6 (by decide), hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by intro c' hc'; cases hc'; decide) hl
  rw [show BitVec.ofNat 64 (8 * 24) = 192#64 by rfl]
  iapply M $$ HR HΦ Hs Hos HB Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hax, Hs, Hos, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  clear M
  rw [hc] at hrip3
  simp only [BitVec.reduceAdd] at hrip3
  have hk : ∀ k ∈ calleeSaved, (f3 .GPR)[k]! = G0[k]! := by
    intro k hk
    have : k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 7 := by simp [calleeSaved] at hk; omega
    rw [hk3 k hk, hk2 k this.1, hG1, hg1 k this.2.1 this.2.2]
  have hbl : (s.buf ++ Jit.branchFwdB (some 5)).length - 4 = s.buf.length + 2 := by
    simp [Jit.branchFwdB, Jit.le32]
  rw [hbl] at hax
  ihave HS := Kb $$ HB
  iapply K $$ %f3 %⟨⟨hcfg3, by
      rw [h43, h42]; rcases hn with hn | hn <;> simp only [hn, Nat.reduceAdd, Nat.reduceMul] <;> bv_omega,
    by rw [hk 3 (by decide), h3]⟩, hrip3, hk, hax⟩
  iframe)

end

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40a9ef`: `emit(MOV RAX RDX)`, `pop r11; pop rbp; jmp 0x40a791`. -/
theorem xgbi11_fin {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a9ef#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧
          ∀ k ∈ calleeSaved, k ≠ 5 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ Jit.emitB 0 1 0x89 2 false 0 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ HF K
  iapply (xgbi11_eb (l := []) (a := 0x40a9ef#64) (c := 0x40aa0b#64) (rm := 0) (w := 1) (opc := 0x89) (reg := 2)
    (mb := false) (by simp [xgbi11EB]) hR hrip (by simp) hal hsl hl) $$ Hc HR HΦ HF
  iintro %f1 %⟨⟨hcfg, h41, h31⟩, hrip, hk1, -⟩ HF
  simp only [BitVec.reduceAdd] at hrip
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  generalize hG1 : f1 .GPR = G1 at *
  have g4 : G1[4]! = sp - 72 := by rw [h41]; simp; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([0#64].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := BitVec.ofNat 64 0)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(BitVec.ofNat 64 0) Hw
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 64 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := 0#64)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by
      rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; simp; bv_omega,
    by rw [hgpr, e3, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h31]⟩,
    hrip,
    fun k hk k5 => by
      have : k ≠ 4 ∧ k ≠ 11 := by simp [calleeSaved] at hk; omega
      rw [hgpr, e3, e2]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk1 k hk k5⟩
  iframe

end

end SafeJIT.X86.Sep
