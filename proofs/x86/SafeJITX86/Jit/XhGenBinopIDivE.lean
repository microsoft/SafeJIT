/-
`gen_binop`, integer path, DIV: the `call emit` sites with their set-up (`push`es and argument
registers).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40aa18` → `call emit` at `0x40aa34` → `0x40aa39`. -/
theorem xgbi10_eA {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40aa18#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40aa39#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: []) { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 0) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 1#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := []) (va := 1#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x85) (reg := 1)
    (rm := 1) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by rw [hk' k hk, rk k hk]⟩
  iframe

set_option maxHeartbeats 16000000 in
/-- `0x40aa6e` → `call emit` at `0x40aa87` → `0x40aa8c`. -/
theorem xgbi10_eB1 {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40aa6e#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40aa8c#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (0#64 :: 0#64 :: []) { s with buf := s.buf ++ Jit.emitB 0 1 0x85 0 false 0 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 0) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x85) (reg := 0)
    (rm := 0) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by rw [hk' k hk, rk k hk]⟩
  iframe

set_option maxHeartbeats 16000000 in
/-- `0x40ab8f` → `call emit` at `0x40abab` → `0x40abb0`. -/
theorem xgbi10_eF {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40ab8f#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [1#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40abb0#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (2#64 :: 0#64 :: [1#64, 0#64]) { s with buf := s.buf ++ Jit.emitB 0 1 0x85 2 false 2 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 2) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [1#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([1#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: [1#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [1#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 2#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(2#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([1#64, 0#64] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := [1#64, 0#64]) (va := 2#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x85) (reg := 2)
    (rm := 2) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by rw [hk' k hk, rk k hk]⟩
  iframe

set_option maxHeartbeats 16000000 in
/-- `0x40abe5` → `call emit` at `0x40ac01` → `0x40ac06`. -/
theorem xgbi10_eG1 {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40abe5#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40ac06#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (0#64 :: 0#64 :: []) { s with buf := s.buf ++ Jit.emitB 0 1 0x63 11 false 0 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 0) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x63 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x63) (reg := 11)
    (rm := 0) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by rw [hk' k hk, rk k hk]⟩
  iframe

set_option maxHeartbeats 16000000 in
/-- `0x40ac06` → `call emit` at `0x40ac1f` → `0x40ac24`. -/
theorem xgbi10_eG2 {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40ac06#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [0#64, 0#64] s -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40ac24#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (0xb#64 :: 0#64 :: [0#64, 0#64]) { s with buf := s.buf ++ Jit.emitB 0 1 0x39 0 false 0xb 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 2) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (rw [h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: [0#64, 0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [0#64, 0#64] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0xb#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(0xb#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([0#64, 0#64] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r3 : (f .GPR)[3]! = j := by rw [rk 3 (by decide), h3]
  have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x39 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  have r9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      first | rfl | exact h3 | bv_decide
  iapply (xgbo_ec (l := [0#64, 0#64]) (va := 0xb#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0x39) (reg := 0)
    (rm := 0xb) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, r3⟩ hrip (by simp) hal hsl r7 r6 r2 r1 r8 r9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by rw [hk' k hk, rk k hk]⟩
  iframe

end SafeJIT.X86.Sep
