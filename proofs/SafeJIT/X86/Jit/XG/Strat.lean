import SafeJIT.X86.Jit.Intf.XGenW
import SafeJIT.X86.Jit.Intf.Helpers

/-! Calling `strategy.isra.0` from a generator (`gen_get_elem`, `gen_set_elem`,
`gen_get_length`): the code bytes come from `fnRo`, the feedback bytes from `xgW`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xq6_m1 (d : Int) : BitVec.ofInt 32 d - 1 = BitVec.ofInt 32 (d - 1) := by
  rw [show d - 1 = d + -1 by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rfl

theorem xq6_m2 (d : Int) : BitVec.ofInt 32 d - 2 = BitVec.ofInt 32 (d - 2) := by
  rw [show d - 2 = d + -2 by omega]
  simp only [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rfl

theorem xq6_strat_eq : ∀ S < 16, (BitVec.ofBool (BitVec.ofNat 32 S - 4#32 == 0) = 1#1 ↔ S = 4) := by
  decide

theorem xq6_strategy_lt (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc < 16 := by
  unfold Jit.strategy
  dsimp only
  repeat' split
  all_goals decide

variable [G : EngineGS]

theorem xq6_fnRo_code {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  iexact Hc

theorem xq6_fnRo_codeP {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold fnRo
  iintro ⟨-, -, -, -, Hc, -⟩
  iexact Hc

theorem xq6_fnRo_fbP {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, Hc, -⟩
  iexact Hc

/-- The feedback bytes (`fn->feedback`). -/
theorem xq6_xgW_fb {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗
      (bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ xgW e n sp s) := by
  unfold xgW xgR
  iintro ⟨%hk, Hs, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩
  iframe Hfb
  iintro Hfb
  iframe Hs Hos HS Hfn HL Hfb HV
  isplitr <;> ipureintro <;> assumption

set_option hygiene false in
/-- The callee-saved registers survive a `Vector.set!` chain that misses them. -/
macro "xq6_cs" : tactic => `(tactic|
  (intro i hi
   rw [hgpr]
   simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
   rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
     first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]))

variable [SafeJIT.Holds strategy_spec.Stmt]

/-- A call of `strategy(fn->code, fn->feedback, pc)` (after the `call`: the return address `ra`
in the slot at `c - 8`). -/
theorem xq6_strat {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {c ra : Addr} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &strategy#64) (hsp : (f .GPR)[4]! = c - 8)
    (hal : c.toNat % 16 = 0) (h16 : 16 ≤ c.toNat)
    (h7 : (f .GPR)[7]! = e.fi.codeP) (h6 : (f .GPR)[6]! = e.fi.fbP)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc) (hpc : pc < e.fi.fc.len) :
    ⊢ gP e Φ -∗ xgW e n (c - 8) s -∗ bytesQ (c - 8) (.own 1) rwPerm (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = c ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.strategy e.i pc) ∧
          ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgW e (n + 1) c s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HP HW Hr Hk
  ihave #HC := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave #Hcode := (gP_fn.trans xq6_fnRo_code) $$ HP
  ihave ⟨Hfb, HWc⟩ := xq6_xgW_fb $$ HW
  have hlen := e.hlen
  have hpc1 : pc < e.i.fc.code.length := by rw [e.hfc]; exact hpc
  have hpc2 : pc < e.i.fb.length := by rw [e.hfbl]; exact hpc
  rw [← h7, ← hsp]
  rw [← h6]
  have hcode : e.fi.fc.code = e.i.fc.code := by rw [e.hfc]
  rw [hcode] at *
  iapply (strategy_spec (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (f := f)
    (pm := e.pm) (dqc := .discard) (dqf := .own 1) (i := e.i) (pc := pc) hcfg hrip rfl
    (by rw [hsp]; have : (c - 8).toNat = c.toNat - 8 := by bv_omega
        omega)
    (by rw [hsp]; bv_omega) h2 hpc1 hpc2 (by omega)) $$ HC HΦ Hcode Hfb Hr
  iintro %f' %hr ⟨%⟨hres, hk⟩, -, Hfb⟩ Hr
  rw [h6]
  ihave HW := HWc $$ Hfb
  rw [hsp] at hr ⊢
  obtain ⟨hc', hr', h4', -⟩ := hr
  iapply Hk $$ %f' %⟨hc', hr', by rw [h4']; bv_omega, hres, hk⟩
  iapply xgW_ret (by omega)
  iframe Hr HW

end SafeJIT.X86.Sep
