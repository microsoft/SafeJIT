/-
`gen_binop`, integer path, arithmetic ops (L): the set-ups of the `call emit`s of
ADD, SUB, BAND, BOR, BXOR, SHL, SHR (from the jump-table targets).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7A
import SafeJITX86.Jit.XhGenBinopI0
import SafeJITX86.Jit.XhGenBinopIS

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
theorem xgbi7_s13 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dd5c#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc88#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0x21 1 false⌝ -∗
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
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbi7_s14 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dd45#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc88#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0x9 1 false⌝ -∗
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
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbi7_s15 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dd2e#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc88#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0x31 1 false⌝ -∗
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
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbi7_s16 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dd1c#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc88#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0xd3 4 false⌝ -∗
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
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbi7_s17 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dc6f#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40dc88#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0xd3 7 false⌝ -∗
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
theorem xgbi7_s8 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e361#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e1ea#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0x1 1 false⌝ -∗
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
  xstep Hc
  iapply K $$ %f %⟨⟨hcfg, by xgr, by xgr⟩, hrip, by xgv, by xgr, by xgr, by xgr, by xgr, by xgr, by xgr⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
theorem xgbi7_s9 {f : Regs} {sp j : Addr} {V : Vector (BitVec 64) 16}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e1d1#64) (hV : xgbd7V V f) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e1ea#64 ∧ xgbd7V V f' ∧ xgbd7E f' j 0x0 0 0x29 1 false⌝ -∗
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

end SafeJIT.X86.Sep
