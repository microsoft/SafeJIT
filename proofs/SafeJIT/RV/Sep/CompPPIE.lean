/-
`parse_prec_inner`: the code its operators emit, as `Em` steps.
-/
import SafeJIT.RV.Sep.Intf.CompPPLoop
import SafeJIT.Sep.Model.CompPPIE

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image

open Em

/-- A binary operator: both operands, then the operator. -/
theorem bin_ok {e e1 e2 : Em} {opn : List (Nat × Nat)} {op : Nat} (h1 : ExprOk e e1 opn 1)
    (h2 : ExprOk e1 e2 opn 1) (ho : 8 ≤ op) (ho' : op ≤ 26)
    (hm : (e2.emitOpEffect op 2 1).maxSp ≤ 30000) (hL : (e2.emitOpEffect op 2 1).len ≤ 65535) :
    ExprOk e (e2.emitOpEffect op 2 1) opn 1 := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := bin_eff ⟨op, by omega⟩ ho
  exact ins_ok (args := []) (h1.trans h2) f2 f3 f4.symm f1 (Nat.le_refl _) hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))

/-- `||`/`&&` up to the right operand: `DUP`, the conditional jump `J`, `POP`. -/
theorem andor_ok {e e1 : Em} {opn : List (Nat × Nat)} {J : Nat} (hJ : J = 34 ∨ J = 35)
    (h1 : ExprOk e e1 opn 1)
    (hm : (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).maxSp ≤ 30000)
    (hL : (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).len ≤ 65535) :
    ExprOk e (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0) ((e1.len + 2, e.sp + 1) :: opn) 0 := by
  have hl2 := emitOpEffect_len e1 2 1 2
  have hL' := hL
  simp only [emitOpEffect_len, emitByte_len] at hL'
  have eq2 : e1.emitIns 2 1 2 [] = e1.emitOpEffect 2 1 2 := rfl
  have hm2 : (e1.emitOpEffect 2 1 2).maxSp ≤ 30000 := by
    simp only [emitOpEffect, emitByte] at hm ⊢; omega
  have ok2 := ins_ok (op := 2) (po := 1) (pu := 2) (args := []) h1 (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) hm2 (by rw [eq2, emitOpEffect_len]; omega) (by nop) (by nop) (by nop)
  obtain ⟨X2, I2, s2, n2, -⟩ := ok2
  have hj : IsJmp J := by rcases hJ with rfl | rfl <;> decide
  have he : effOf J (u16b 65535) = (1, 0) := by
    rcases hJ with rfl | rfl
    · exact (effOf_jif _).1
    · exact (effOf_jif _).2
  obtain ⟨I3, X3⟩ := (e1.emitIns 2 1 2 []).emitJump_inv I2 hj he (by rw [s2]; omega)
    (by rw [eq2, emitOpEffect_len]; omega)
  have e3 : (e1.emitIns 2 1 2 []).emitIns J 1 0 (u16b 65535) =
      ((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8) := rfl
  rw [e3] at I3 X3
  have hs3 : ((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).sp =
      e.sp + 1 := by
    have : (e1.emitIns 2 1 2 []).sp = e.sp + 2 := by rw [s2]
    simp only [emitIns, List.foldl_nil] at this
    simp only [emitByte, emitOpEffect] at this ⊢; omega
  rw [show (e1.emitIns 2 1 2 []).len + 1 = e1.len + 2 by rw [eq2, emitOpEffect_len],
    show (e1.emitIns 2 1 2 []).sp - 1 = e.sp + 1 by rw [s2]; omega] at I3
  obtain ⟨I4, X4⟩ := emitIns_inv' _ I3 (op := 1) (pops := 1) (pushes := 0) (args := []) (by decide)
    (by decide) rfl (by decide) (by rw [hs3]; omega) hm hL (by nop) (by nop) (by nop)
  refine ⟨X2.trans (X3.trans X4), I4, ?_, ?_,
    Or.inl (Em.eI_popSafe (args := []) _ (by decide) (by decide))⟩
  · show (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).sp = e.sp + 0
    simp only [emitOpEffect] at hs3 ⊢; simp only [emitByte, emitOpEffect] at hs3 ⊢; omega
  · rw [← n2]; simp [emitOpEffect, emitByte, emitIns]

end SafeJIT.Sep
