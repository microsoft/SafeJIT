import SafeJIT.RV.Jit.Intf.Emit
import SafeJIT.RV.Jit.Intf.Li

set_option linter.unusedSectionVars false

/-!
# The code of the emitters

The words each emitter appends (`exec_*`), and running them (`wp_*`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_li.Stmt]
spec_holds wp_ldx := by
  subst ha
  unfold ldxCode scr at *
  by_cases h : Short off
  · simp only [if_pos h, List.length_singleton] at hs ⊢
    iintro #Hc Hp H
    iapply (wp_jit_ld (Seg.cons.1 hs).1 h1 h2 (by rw [sext_12_64 off h.1 h.2]) hal hpr) $$ Hc Hp H
  · simp only [if_neg h] at hs ⊢
    obtain ⟨hli, hrest⟩ := Seg.append.1 hs
    have hadd := (Seg.cons.1 hrest).1
    have hld := (Seg.cons.1 (Seg.cons.1 hrest).2).1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, ← Nat.add_assoc] at hadd hld ⊢
    iintro #Hc Hp H
    iapply (wp_li (show T6 < 32 by decide) (by decide) off o1 o2 hli hx0) $$ Hc
    inext
    iapply (wp_jit_reg (r := ⟨_, _, f⟩) (x' := updX x T6 (BitVec.ofInt 64 off + x base)) hadd rfl (by simp) rfl ?_) $$ Hc
    · intro m fl
      simp only [Instr.next, ARegs.st, AState.regs, toNat_rg (show T6 < 32 by decide), toNat_rg h2,
        ipc_add4, updX_same _ _ _ (show T6 ≠ 0 by decide), updX_ne x T6 base _ h3, updX_updX_same]
    inext
    iapply (wp_jit_ld hld h1 (show T6 < 32 by decide) (by simp [T6, BitVec.add_comm]) hal hpr) $$ Hc Hp
    iexact H

spec_holds wp_sdx := by
  subst ha
  unfold sdxCode scr at *
  by_cases h : Short off
  · simp only [if_pos h, List.length_singleton] at hs ⊢
    iintro #Hc Hp H
    iapply (wp_jit_sd (Seg.cons.1 hs).1 h1 h2 (by rw [sext_12_64 off h.1 h.2]) hal hpr hpw) $$ Hc Hp H
  · simp only [if_neg h] at hs ⊢
    obtain ⟨hli, hrest⟩ := Seg.append.1 hs
    have hadd := (Seg.cons.1 hrest).1
    have hsd := (Seg.cons.1 (Seg.cons.1 hrest).2).1
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, ← Nat.add_assoc] at hadd hsd ⊢
    iintro #Hc Hp H
    iapply (wp_li (show T6 < 32 by decide) (by decide) off o1 o2 hli hx0) $$ Hc
    inext
    iapply (wp_jit_reg (r := ⟨_, _, f⟩) (x' := updX x T6 (BitVec.ofInt 64 off + x base)) hadd rfl (by simp) rfl ?_) $$ Hc
    · intro m fl
      simp only [Instr.next, ARegs.st, AState.regs, toNat_rg (show T6 < 32 by decide), toNat_rg h2,
        ipc_add4, updX_same _ _ _ (show T6 ≠ 0 by decide), updX_ne x T6 base _ h3, updX_updX_same]
    inext
    have hxr : updX x T6 (BitVec.ofInt 64 off + x base) rs = x rs := updX_ne _ _ _ _ hr
    iapply (wp_jit_sd hsd h1 (show T6 < 32 by decide) (by simp [T6, BitVec.add_comm]) hal hpr hpw) $$ Hc Hp
    rw [hxr]
    iexact H

end SafeJIT.Jit
