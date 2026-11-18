/-
`gen_binop`, integer path, DIV: the `deopt_if` sites after an `emit` (`movslq nguards`, drop the
stacked arguments, then `xgbi15_dc`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivC
import SafeJITX86.Jit.XhGenBinopI0

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The DIV `deopt_if` sites dropping four stacked arguments. -/
def xgbi10DA : List (BitVec 64 × BitVec 64 × Nat × Nat × BitVec 64 × BitVec 64) :=
  [(0x40aabc, 0x40aac7, 13, 8, 0x40aae3, 0x40aaf4),
   (0x40abb0, 0x40abbb, 5, 5, 0x40abd5, 0x40abe5),
   (0x40ac24, 0x40ac2f, 5, 5, 0x40ac49, 0x40a791)]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `movslq 0x138(rbx), r; add rsp, 0x20` and the `deopt_if` at a DIV site. -/
theorem xgbi10_dA {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {a0 a ca e : BitVec 64} {r c : Nat} {v1 v2 v3 v4 : BitVec 64}
    (ha : (a0, a, r, c, ca, e) ∈ xgbi10DA) (hR : xgboR sp j 4 f) (hrip : f .RIP = a0)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [v1, v2, v3, v4] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = e ∧ ∀ k ∈ calleeSaved, k ≠ r → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.deoptIf (some c)) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  have hDA : (a0, a, r, c, ca, e) ∈ xgbiDP ++ xgbiDA := by
    simp only [xgbi10DA, List.mem_cons, List.mem_nil_iff, _root_.or_false] at ha
    rcases ha with h | h | h <;> rw [h] <;> decide
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hgn, Gn, Kg⟩ := xgbi15_gn $$ HS
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  ihave Hp := xgbo_drop (by simp) $$ Hp
  rw [ptsN_eq_bytes 4 (j + 312#64)]
  simp only [xgbi10DA, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
    all_goals try (rw [h3])
    all_goals try pside
    xstep Hc
    ihave HS := Kg $$ Gn
    have hr : ∀ k, k ≠ 4 → k ≠ 13 → (f .GPR)[k]! = G0[k]! := by
      intro k k4 kr
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm kr)]
    have hrr : (f .GPR)[13]! = BitVec.ofNat 64 s.guards.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact xgbi10_sx _ (by omega)
    iapply (xgbi15_dc (i := i) hDA ⟨hcfg, by
       rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
       rw [h4]; apply BitVec.eq_of_toNat_eq; simp; bv_omega,
       by rw [hr 3 (by decide) (by decide), h3]⟩ hrip hrr hal hsl hl) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f' %⟨hR', hp', hk'⟩ HF
    unfold xgboF
    icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f' %⟨hR', hp', fun k hk hne => by
      rw [hk' k hk, hr k (by intro h; subst h; simp [calleeSaved] at hk) hne]⟩
    iframe
  · xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
    all_goals try (rw [h3])
    all_goals try pside
    xstep Hc
    ihave HS := Kg $$ Gn
    have hr : ∀ k, k ≠ 4 → k ≠ 5 → (f .GPR)[k]! = G0[k]! := by
      intro k k4 kr
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm kr)]
    have hrr : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact xgbi10_sx _ (by omega)
    iapply (xgbi15_dc (i := i) hDA ⟨hcfg, by
       rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
       rw [h4]; apply BitVec.eq_of_toNat_eq; simp; bv_omega,
       by rw [hr 3 (by decide) (by decide), h3]⟩ hrip hrr hal hsl hl) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f' %⟨hR', hp', hk'⟩ HF
    unfold xgboF
    icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f' %⟨hR', hp', fun k hk hne => by
      rw [hk' k hk, hr k (by intro h; subst h; simp [calleeSaved] at hk) hne]⟩
    iframe
  · xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
    all_goals try (rw [h3])
    all_goals try pside
    xstep Hc
    ihave HS := Kg $$ Gn
    have hr : ∀ k, k ≠ 4 → k ≠ 5 → (f .GPR)[k]! = G0[k]! := by
      intro k k4 kr
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm kr)]
    have hrr : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact xgbi10_sx _ (by omega)
    iapply (xgbi15_dc (i := i) hDA ⟨hcfg, by
       rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
       rw [h4]; apply BitVec.eq_of_toNat_eq; simp; bv_omega,
       by rw [hr 3 (by decide) (by decide), h3]⟩ hrip hrr hal hsl hl) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f' %⟨hR', hp', hk'⟩ HF
    unfold xgboF
    icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f' %⟨hR', hp', fun k hk hne => by
      rw [hk' k hk, hr k (by intro h; subst h; simp [calleeSaved] at hk) hne]⟩
    iframe

set_option maxHeartbeats 16000000 in
/-- `movslq 0x138(rbx), rbp; pop r9; pop r10` and the `deopt_if` at `0x40aa44`. -/
theorem xgbi10_dP {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {v1 v2 : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40aa39#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [v1, v2] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40aa6e#64 ∧ ∀ k ∈ calleeSaved, k ≠ 5 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.deoptIf (some 4)) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  have hDA : ((0x40aa39 : BitVec 64), (0x40aa44 : BitVec 64), 5, 4, (0x40aa5e : BitVec 64), (0x40aa6e : BitVec 64)) ∈
      xgbiDP ++ xgbiDA := by decide
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hgn, Gn, Kg⟩ := xgbi15_gn $$ HS
  rw [ptsN_eq_bytes 4 (j + 312#64)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  ihave HS := Kg $$ Gn
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 72 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [v2]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([v2].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := v1)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %v1 Hw
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 64 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := v2)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %v2 Hw
  have hr : ∀ k, k ≠ 4 → k ≠ 5 → k ≠ 9 → k ≠ 10 → (f .GPR)[k]! = G0[k]! := by
    intro k k4 k5 k9 k10
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k5)]
  have hrr : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xgbi10_sx _ (by omega)
  iapply (xgbi15_dc (i := i) hDA ⟨hcfg, by
     rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
     rw [g4']; simp; bv_omega,
     by rw [hr 3 (by decide) (by decide) (by decide) (by decide), h3]⟩ hrip hrr hal hsl hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk hne => by
    have : k ≠ 4 ∧ k ≠ 9 ∧ k ≠ 10 := by simp [calleeSaved] at hk; omega
    rw [hk' k hk, hr k this.1 hne this.2.1 this.2.2]⟩
  iframe

end SafeJIT.X86.Sep
