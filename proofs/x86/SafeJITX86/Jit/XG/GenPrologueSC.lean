/-
`gen_prologue`, `0x40eec7`–`0x40ef19`: the four `LI` calls (`INT_BOX`, `V_FALSE`, `helpers`, `globals`).
-/
import SafeJITX86.Jit.XG.GenPrologueSB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds li_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP}


set_option maxHeartbeats 8000000 in
theorem xpr_li1 {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40eec7#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40eede#64) f'⌝ -∗
        xgW e N S (Jit.jexec (Jit.LI 14 Jit.INT_BOX.toInt) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eede#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xpr_liC (Φ := Φ) (E := E) (M := N - 1) (s := s) (T := S) (ra := ra1) (d := 14) (v := Jit.INT_BOX.toInt)
    hcfg hrip h4d hS (by omega) (by xreg; exact h3) (by omega) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by have := @BitVec.le_toInt 64 Jit.INT_BOX; simpa using this)
    (by have := @BitVec.toInt_lt 64 Jit.INT_BOX; simpa using this) (by omega)) $$ HP HW P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  subst hra1
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %_ %⟨hcfg1, hrip1, by rw [h41]; bv_omega, fun i hi => (hk1 i hi).trans (hfk i hi)⟩ HW

set_option maxHeartbeats 8000000 in
theorem xpr_li2 {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40eede#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40eef5#64) f'⌝ -∗
        xgW e N S (Jit.jexec (Jit.LI 15 Jit.V_FALSE.toInt) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eef5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xpr_liC (Φ := Φ) (E := E) (M := N - 1) (s := s) (T := S) (ra := ra1) (d := 15) (v := Jit.V_FALSE.toInt)
    hcfg hrip h4d hS (by omega) (by xreg; exact h3) (by omega) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by have := @BitVec.le_toInt 64 Jit.V_FALSE; simpa using this)
    (by have := @BitVec.toInt_lt 64 Jit.V_FALSE; simpa using this) (by omega)) $$ HP HW P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  subst hra1
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %_ %⟨hcfg1, hrip1, by rw [h41]; bv_omega, fun i hi => (hk1 i hi).trans (hfk i hi)⟩ HW

set_option maxHeartbeats 8000000 in
theorem xpr_li3 {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40eef5#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40ef07#64) f'⌝ -∗
        xgW e N S (Jit.jexec (Jit.LI 13 e.i.helpers.toInt) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ef07#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xpr_liC (Φ := Φ) (E := E) (M := N - 1) (s := s) (T := S) (ra := ra1) (d := 13) (v := e.i.helpers.toInt)
    hcfg hrip h4d hS (by omega) (by xreg; exact h3) (by omega) (by xreg; rfl) (by xreg; rw [e.hhelpers, BitVec.ofInt_toInt]; rfl)
    (by decide) (by have := @BitVec.le_toInt 64 e.i.helpers; simpa using this)
    (by have := @BitVec.toInt_lt 64 e.i.helpers; simpa using this) (by omega)) $$ HP HW P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  subst hra1
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %_ %⟨hcfg1, hrip1, by rw [h41]; bv_omega, fun i hi => (hk1 i hi).trans (hfk i hi)⟩ HW

set_option maxHeartbeats 8000000 in
theorem xpr_li4 {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40ef07#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40ef19#64) f'⌝ -∗
        xgW e N S (Jit.jexec (Jit.LI 12 e.i.globals.toInt) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ef19#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xpr_liC (Φ := Φ) (E := E) (M := N - 1) (s := s) (T := S) (ra := ra1) (d := 12) (v := e.i.globals.toInt)
    hcfg hrip h4d hS (by omega) (by xreg; exact h3) (by omega) (by xreg; rfl) (by xreg; rw [e.hglobals, BitVec.ofInt_toInt]; rfl)
    (by decide) (by have := @BitVec.le_toInt 64 e.i.globals; simpa using this)
    (by have := @BitVec.toInt_lt 64 e.i.globals; simpa using this) (by omega)) $$ HP HW P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ HW
  subst hra1
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %_ %⟨hcfg1, hrip1, by rw [h41]; bv_omega, fun i hi => (hk1 i hi).trans (hfk i hi)⟩ HW

end SafeJIT.X86.Sep
