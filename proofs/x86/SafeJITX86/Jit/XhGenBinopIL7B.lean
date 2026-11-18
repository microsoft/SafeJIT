/-
`gen_binop`, integer path, arithmetic ops (L): the pops after the `call emit`s and
the load of `nguards` before the inlined `deopt_if` of ADD/SUB.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIL7A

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
/-- `pop r14; pop r15` (`0x40a78d`), falling through to the tail `0x40a791`. -/
theorem xgbi7_p2 {f : Regs} {sp j : Addr} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a78d#64) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧
          ∀ k, k ≠ 4 → k ≠ 14 → k ≠ 15 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗ xgboPool sp [] -∗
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
  have rk : ∀ k, k ≠ 4 → k ≠ 14 → k ≠ 15 → (f .GPR)[k]! = G0[k]! := by
    intro k a b c; rw [hgpr, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply K $$ %f %⟨⟨hcfg, r4, by rw [rk 3 (by decide) (by decide) (by decide), h3]⟩, hrip, rk⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
/-- `movslq 0x138(%rbx),%rbp; pop rax; pop rdx` (`0x40acef`), up to the inlined `deopt_if`'s `cmp`. -/
theorem xgbi7_ms {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40acef#64) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40acf8#64 ∧ (f' .GPR)[5]! = BitVec.ofNat 64 s.guards.length ∧
          ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; simp; bv_omega
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨%hg, Gn, Kg⟩ := xgbi15_gn $$ HS
  rw [ptsN_eq_bytes 4 (j + 312#64)]
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h3])
  all_goals try xgbo_side
  ihave HS := Kg $$ Gn
  have e0 := hgpr
  generalize hG0 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 72 := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g5 : G1[5]! = BitVec.ofNat 64 s.guards.length := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self]
    generalize s.guards.length = n at *
    have hm : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_signExtend, hm]; omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := [vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ([vd].length + 1)) = sp - 72 by simp; bv_omega]
  xstep Hc with Hw (v := va)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %va Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G2 at *
  have g4' : G2[4]! = sp - 64 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  ihave ⟨Hw, Kp⟩ := xgbo_pop (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 64 by simp; bv_omega]
  xstep Hc with Hw (v := vd)
  all_goals try (rw [g4'])
  all_goals try mside
  ihave Hp := Kp $$ %vd Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; bv_omega
  have rk : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → k ≠ 5 → (f .GPR)[k]! = G0[k]! := by
    intro k a b c d; rw [hgpr, e1, e0]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply K $$ %f %⟨⟨hcfg, r4, by rw [rk 3 (by decide) (by decide) (by decide) (by decide), h3]⟩, hrip,
    by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, g5], rk⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- From the `call emit` at `0x40a788` (BAND … SHR) to the tail `0x40a791`. -/
theorem xgbi7_lt [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    {V : Vector (BitVec 64) 16} {opc reg : Nat}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40a788#64) (hV : xgbd7V V f) (hE : xgbd7E f j 0 0 opc reg false)
    (hopc : opc < 65536) (hreg : reg < 16)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧ (f' .GPR)[12]! = V[12]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ Jit.emitB 0 0 opc reg false 0 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ HF K
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hR hrip
    (Or.inl rfl) hal hsl hV hE rfl rfl (by decide) (by decide) hopc hreg (by decide) hl $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbi7_p2 hR2 (by rw [hrip2]; rfl) $$ Hc Hp
  iintro %f3 %⟨hR3, hrip3, hk⟩ Hp
  iapply K $$ %f3 %⟨hR3, hrip3, by rw [hk 12 (by decide) (by decide) (by decide)]; exact hV2 12 (by simp)⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- From the `call emit` at `0x40acea` (ADD, SUB) through the inlined `deopt_if(CC_O)` to `0x40a791`. -/
theorem xgbi7_at [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
    {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    {V : Vector (BitVec 64) 16} {opc : Nat}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40acea#64) (hV : xgbd7V V f) (hE : xgbd7E f j 0 0 opc 1 false)
    (hopc : opc < 65536)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧ (f' .GPR)[12]! = V[12]!⌝ -∗
        xgboF sp j p pmp dq os []
          (Jit.jexec (Jit.deoptIf (some 0)) i { s with buf := s.buf ++ Jit.emitB 0 0 opc 1 false 0 0 }).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hL := xp_emitB_len 0 0 opc 1 false 0 0
  iintro #Hc #HR #HΦ HF K
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hR hrip
    (Or.inl rfl) hal hsl hV hE rfl rfl (by decide) (by decide) hopc (by decide) (by decide) (by omega)
    $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
  iapply xgbi7_ms hR2 (by rw [hrip2]; rfl) $$ Hc HF
  iintro %f3 %⟨hR3, hrip3, h5, hk⟩ HF
  iapply xgbi15_dc (a0 := 0x40acef#64) (a := 0x40acf8#64) (r := 5) (c := 0) (ca := 0x40ad0f#64)
    (e := 0x40a791#64) (by simp [xgbiDP, xgbiDA]) hR3 hrip3 h5 hal hsl
    (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, hrip4, hk4⟩ HF
  iapply K $$ %f4 %⟨hR4, hrip4, by
    rw [hk4 12 (by simp [calleeSaved]), hk 12 (by decide) (by decide) (by decide) (by decide)]
    exact hV2 12 (by simp)⟩ HF

end SafeJIT.X86.Sep
