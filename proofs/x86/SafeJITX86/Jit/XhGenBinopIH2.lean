/-
`gen_binop`, integer path, MUL/DIV/MOD: loading `nguards` before an inlined `deopt_if`
(`movsxd r, [rbx+0x138]` with the pops or the `add rsp, 0x20` of the preceding `emit`s).
-/
import SafeJITX86.Jit.XhGenBinopIH1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbi11_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- `movsxd r, [rbx+0x138]; pop p1; pop p2` (start, `r`, `p1`, `p2`, the `cmp`). -/
def xgbi11GL : List (BitVec 64 × Nat × Nat × Nat × BitVec 64) :=
  [(0x40adff, 13, 14, 15, 0x40ae0a), (0x40a894, 5, 7, 8, 0x40a89e), (0x40a994, 13, 0, 2, 0x40a99d)]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem xgbi11_gl {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {a e : BitVec 64} {r p1 p2 : Nat} {va vd : BitVec 64}
    (ha : (a, r, p1, p2, e) ∈ xgbi11GL) (hR : xgboR sp j 2 f) (hrip : f .RIP = a) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = e ∧
          (∀ k, k ≠ r → k ≠ p1 → k ≠ p2 → k ≠ 4 → (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (f' .GPR)[r]! = BitVec.ofNat 64 s.guards.length⌝ -∗
        xgboF sp j p pmp dq os [] s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG0 : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hgl, Gn, Kg⟩ := xgbi15_gn $$ HS
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  simp only [xgbi11GL, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals (
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  ihave HS := Kg $$ Gn
  rw [xgbi11_sx _ (by omega)] at hgpr
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 72 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; simp; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([vd].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := va)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %va Hw
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 64 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := vd)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %vd Hw
  iapply K $$ %f %⟨⟨hcfg, by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; simp; bv_omega,
    by rw [hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]⟩,
    hrip,
    fun k k1 k2 k3 k4 => by rw [hgpr, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne],
    by rw [hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]⟩
  iframe)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
/-- MUL's first: `movsxd rbp, [rbx+0x138]; add rsp, 0x20`. -/
theorem xgbi11_gl4 {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {va vd vb vc : BitVec 64}
    (hR : xgboR sp j 4 f) (hrip : f .RIP = 0x40ad60#64) (hsl : 440 ≤ sp.toNat) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd, vb, vc] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40ad6b#64 ∧
          (∀ k, k ≠ 5 → k ≠ 4 → (f' .GPR)[k]! = (f .GPR)[k]!) ∧
          (f' .GPR)[5]! = BitVec.ofNat 64 s.guards.length⌝ -∗
        xgboF sp j p pmp dq os [] s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG0 : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hgl, Gn, Kg⟩ := xgbi15_gn $$ HS
  rw [ptsN_eq_bytes 4 (j + 312#64) (BitVec.ofNat 32 s.guards.length)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  ihave HS := Kg $$ Gn
  rw [xgbi11_sx _ (by omega)] at hgpr
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  iapply K $$ %f %⟨⟨hcfg, by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; simp; bv_omega,
    by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]⟩,
    hrip,
    fun k k1 k2 => by rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne],
    by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]⟩
  iframe

end SafeJIT.X86.Sep
