/-
`gen_binop`, `S_DOUBLE` compare branch: the set-ups of the compare's `call emit`s.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7A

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
theorem xgbd7_s21a {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40aef0#64) (hV : xgbd7V V f) (h15 : V[15]! = 0x15#64) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40af0f#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x66 0 0xf2e 0 false⌝ -∗
        xgboPool sp [1#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64] : List (BitVec 64)).length + 1)) = sp - 56 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (1#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by intro i hi; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]) <;> first | (apply hV; simp) | (rw [h15]; try rfl), by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s21b {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40af14#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40af2a#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0xf97 0 false⌝ -∗
        xgboPool sp [0#64, 0#64, va, vd] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64, va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s19a {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40b150#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40b16c#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x66 0 0xf2e 1 false⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64] : List (BitVec 64)).length + 1)) = sp - 56 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s19b {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40b171#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40afdb#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0xf97 0 false⌝ -∗
        xgboPool sp [0#64, 0#64, va, vd] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64, va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s20a {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40afa4#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40afc0#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x66 0 0xf2e 1 false⌝ -∗
        xgboPool sp [0#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64] : List (BitVec 64)).length + 1)) = sp - 56 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s22a {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40b139#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40afc0#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x66 0 0xf2e 0 false⌝ -∗
        xgboPool sp [1#64, 0#64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = sp - 56 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64] : List (BitVec 64)).length + 1)) = sp - 56 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (1#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbd7_s20b {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16} {va vd : BitVec 64}
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40afc5#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboPool sp [va, vd] -∗
      (∀ f', ⌜xgboR sp j 4 f' ∧ f' .RIP = 0x40afdb#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0xf93 0 false⌝ -∗
        xgboPool sp [0#64, 0#64, va, vd] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  replace h4 : (f .GPR)[4]! = sp - 72 := by rw [h4]; bv_omega
  unfold xgbd7V at hV
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hp K
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := [0#64, va, vd]) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([0#64, va, vd] : List (BitVec 64)).length + 1)) = sp - 72 - 8 - 8 by simp <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 (0#64))
  all_goals try xgp
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

end SafeJIT.X86.Sep
