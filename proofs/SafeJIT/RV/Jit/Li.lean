import SafeJIT.RV.Jit.Intf.Li
import SafeJIT.RV.Jit.Code
import SafeJIT.RV.Jit.Trace

/-!
# Loading constants

`LI rd v` emits `liCode rd v` and running that code sets `rd` to `v` (`wp_li`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Code segments -/

theorem Seg.nil (C : List W) (n : Nat) : Seg C n [] := fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## Arithmetic of `LI` -/

theorem ofInt_append0 (q : Int) : BitVec.append (BitVec.ofInt 20 q) 0#12 = BitVec.ofInt 32 (q * 4096) := by
  have e1 : BitVec.ofInt 20 q = (BitVec.ofInt 32 q).setWidth 20 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  rw [e1, BitVec.ofInt_mul]; clear e1
  generalize BitVec.ofInt 32 q = x
  rw [show BitVec.ofInt 32 4096 = 4096#32 from rfl]
  bv_decide

theorem sext_12_32 (v : Int) (h1 : -2048 ≤ v) (h2 : v < 2048) :
    (BitVec.ofInt 12 v).signExtend 32 = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> split <;> omega

theorem sext_32_64 (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 32 v).signExtend 64 = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]; split <;> split <;> omega

theorem low32_add (x : BitVec 32) (y : BitVec 12) :
    ((x.signExtend 64 + y.signExtend 64).extractLsb' 0 32) = x + y.signExtend 32 := by
  bv_decide

theorem shl_ofInt (a : Int) (s : Nat) (hs : s < 64) :
    BitVec.ofInt 64 a <<< BitVec.ofInt 6 (s : Int) = BitVec.ofInt 64 (a * 2 ^ s) := by
  rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]
  congr 1
  simp only [BitVec.toNat_ofInt]
  simp
  apply BitVec.eq_of_toNat_eq
  simp
  have : ((s:Int) % 64).toNat = s := by omega
  rw [this]
  have : (2:Int) ^ s = ((2 ^ s : Nat) : Int) := by norm_cast
  rw [this]; omega

/-! ## The code of `LI` -/

end SafeJIT.Jit

namespace SafeJIT.Jit
open SafeJIT.Proc

open Iris Iris.BI Iris.ProgramLogic Iris.Std Std SafeJIT.Sep SafeJIT.Image

theorem li_lui (v : Int) (hm : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) (hl : lo12 v = 0) :
    (BitVec.ofInt 20 ((v - lo12 v) / 4096) ++ 0#12).signExtend 64 = BitVec.ofInt 64 v := by
  have := lo12_mod v
  have e := ofInt_append0 ((v - lo12 v) / 4096)
  change BitVec.signExtend 64 (BitVec.append _ _) = _
  rw [e, show (v - lo12 v) / 4096 * 4096 = v by omega, sext_32_64 v hm.1 hm.2]

theorem li_lui_addiw (v : Int) (hm : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    (((BitVec.ofInt 20 ((v - lo12 v) / 4096) ++ 0#12).signExtend 64 +
      (BitVec.ofInt 12 (lo12 v)).signExtend 64).extractLsb' 0 32).signExtend 64 = BitVec.ofInt 64 v := by
  have := lo12_mod v
  have hb := lo12_bound v
  have e := ofInt_append0 ((v - lo12 v) / 4096)
  change BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.append _ _) + _)) = _
  rw [e, low32_add, sext_12_32 _ hb.1 hb.2, ← BitVec.ofInt_add,
    show (v - lo12 v) / 4096 * 4096 + lo12 v = v by omega, sext_32_64 v hm.1 hm.2]

variable [G : EngineGS]

spec_holds wp_li := by
  rw [liCode] at hs ⊢
  by_cases hs1 : -2048 ≤ v ∧ v < 2048
  · simp only [if_pos hs1, List.length_singleton] at hs ⊢
    iintro #Hc H
    iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) (x' := updX x rd (BitVec.ofInt 64 v)) (Seg.cons.1 hs).1 rfl (by simp) rfl ?_) $$ Hc H
    intro m fl
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg (show 0 < 32 by omega), hx0,
      sext_12_64 v hs1.1 hs1.2, zero_add64, ipc_add4]
  have hrd' := toNat_rg hrd
  by_cases hm : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · simp only [if_neg hs1, if_pos hm] at hs ⊢
    have hlu := (Seg.cons.1 hs).1
    by_cases hl : lo12 v ≠ 0
    · simp only [if_pos hl, List.length_cons, List.length_nil, Nat.zero_add] at hs ⊢
      have hadd := (Seg.cons.1 (Seg.cons.1 hs).2).1
      iintro #Hc H
      iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩)
        (x' := updX x rd ((BitVec.ofInt 20 ((v - lo12 v) / 4096) ++ 0#12).signExtend 64))
        hlu rfl (by simp) rfl ?_) $$ Hc
      · intro m fl
        simp only [Instr.next, ARegs.st, AState.regs, hrd', ipc_add4]
      inext
      iapply (wp_jit_reg (r := ⟨ipc B (n + 1), _, f⟩) (x' := updX x rd (BitVec.ofInt 64 v))
        hadd rfl (by simp) rfl ?_) $$ Hc H
      intro m fl
      simp only [Instr.next, ARegs.st, AState.regs, hrd', updX_same _ _ _ h0, updX_updX_same,
        li_lui_addiw v hm, ipc_add4]
    · simp only [if_neg hl, List.length_singleton] at hs ⊢
      iintro #Hc H
      iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) (x' := updX x rd (BitVec.ofInt 64 v))
        hlu rfl (by simp) rfl ?_) $$ Hc H
      intro m fl
      simp only [Instr.next, ARegs.st, AState.regs, hrd', ipc_add4, li_lui v hm (Decidable.not_not.1 hl)]
  simp only [if_neg hs1, if_neg hm] at hs ⊢
  obtain ⟨r1, r2, r3, r4⟩ := li_rec v h1 h2 hm _ rfl
  generalize hr : stripEven (liHi v) 12 = r at hs r1 r2 r3 r4 ⊢
  obtain ⟨hAB, hC⟩ := Seg.append.1 hs
  obtain ⟨hA, hB⟩ := Seg.append.1 hAB
  have hsl := (Seg.cons.1 hB).1
  have hsh := shl_ofInt r.1 r.2 r3
  iintro #Hc H
  iapply (wp_li_pf hrd h0 r.1 r1 r2 hA hx0) $$ Hc
  inext
  by_cases hl : lo12 v ≠ 0
  · simp only [if_pos hl] at hC ⊢
    have had := (Seg.cons.1 hC).1
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at had ⊢
    iapply (wp_jit_reg (r := ⟨ipc B (n + (liCode rd r.1).length), _, f⟩)
      (x' := updX x rd (BitVec.ofInt 64 (r.1 * 2 ^ r.2))) hsl rfl (by simp) rfl ?_) $$ Hc
    · intro m fl
      simp only [Instr.next, ARegs.st, AState.regs, hrd', updX_same _ _ _ h0, updX_updX_same, ipc_add4, hsh]
    inext
    iapply (wp_jit_reg (r := ⟨ipc B (n + (liCode rd r.1).length + 1), _, f⟩)
      (x' := updX x rd (BitVec.ofInt 64 v)) had rfl (by simp) rfl ?_) $$ Hc H
    intro m fl
    have hb := lo12_bound v
    simp only [Instr.next, ARegs.st, AState.regs, hrd', updX_same _ _ _ h0, updX_updX_same, ipc_add4,
      sext_12_64 _ hb.1 hb.2, ← BitVec.ofInt_add, r4]
  · simp only [if_neg hl] at hC ⊢
    simp only [List.length_append, List.length_singleton, List.length_nil, Nat.add_zero, ← Nat.add_assoc]
    iapply (wp_jit_reg (r := ⟨ipc B (n + (liCode rd r.1).length), _, f⟩)
      (x' := updX x rd (BitVec.ofInt 64 v)) hsl rfl (by simp) rfl ?_) $$ Hc H
    intro m fl
    have : BitVec.ofInt 64 (r.1 * 2 ^ r.2) = BitVec.ofInt 64 v := by
      rw [← r4, Decidable.not_not.1 hl, Int.add_zero]
    simp only [Instr.next, ARegs.st, AState.regs, hrd', updX_same _ _ _ h0, updX_updX_same, ipc_add4, hsh,
      this]
termination_by v.natAbs
decreasing_by
  have := stripEven_le (liHi v) 12
  have := liHi_le v
  have := lo12_bound v
  omega

end SafeJIT.Jit
