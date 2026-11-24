import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.CompPPIE`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Em

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
/-- The facts about the arithmetic and comparison opcodes `8`-`26`. -/
theorem bin_eff : ∀ m : Fin 27, 8 ≤ m.val → effOf m.val [] = (2, 1) ∧ m.val < Op.COUNT ∧
    ¬ IsJmp m.val ∧ opArgBytes m.val = 0 ∧ cPops m.val = 2 ∧ cPushes m.val = 1 ∧ m.val ≠ Op.CONST ∧
    m.val ≠ Op.GET_LOCAL ∧ m.val ≠ Op.SET_LOCAL ∧ m.val ≠ Op.GET_GLOBAL ∧ m.val ≠ Op.SET_GLOBAL := by
  decide +kernel
omit LY J in
theorem emitOpEffect_len (e : Em) (op po pu : Nat) : (e.emitOpEffect op po pu).len = e.len + 1 := by
  simp [emitOpEffect, len]
omit LY J in
theorem emitByte_len (e : Em) (b : BitVec 8) : (e.emitByte b).len = e.len + 1 := by
  simp [emitByte, len]
omit LY J in
/-- Closing the jump at `a` once the depth is back to the one it records. -/
theorem patch_ok {e0 e : Em} {opn : List (Nat × Nat)} {a d k : Nat} (h : ExprOk e0 e ((a, d) :: opn) k)
    (hd : e.sp = d) : ExprOk e0 (e.patch a) opn k := by
  obtain ⟨X, I, hs, hn, -⟩ := h
  have hnd := I.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨I', X'⟩ := e.patch_inv I (a := a) (by rw [hd]; exact List.mem_cons_self ..)
  have hf : ((a, d) :: opn).filter (fun p => decide (p.1 ≠ a)) = opn := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.filter_cons_of_neg (by simp)]
    apply List.filter_eq_self.2
    intro p hp; simp only [decide_eq_true_eq]; rintro rfl; exact hnd.1 ⟨p, hp, rfl⟩
  rw [hf] at I'
  exact ⟨X.trans X', I', hs, hn, Or.inl (e.patch_popSafe I a)⟩
omit LY J in
/-- `?:` up to the middle operand: the conditional jump to the `else` branch. -/
theorem tern_ok1 {e e1 : Em} {opn : List (Nat × Nat)} (h1 : ExprOk e e1 opn 1)
    (hL : (((e1.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8).len ≤ 65535) :
    ExprOk e (((e1.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8) ((e1.len + 1, e.sp) :: opn) 0 := by
  obtain ⟨X1, I1, s1, n1, -⟩ := h1
  simp only [emitOpEffect_len, emitByte_len] at hL
  obtain ⟨I2, X2⟩ := e1.emitJump_inv I1 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) (by omega)
  have e2 : e1.emitIns 34 1 0 (u16b 65535) = ((e1.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8 :=
    rfl
  rw [e2, show e1.sp - 1 = e.sp by omega] at I2
  rw [e2] at X2
  refine ⟨X1.trans X2, I2, ?_, ?_, Or.inl (by rw [← e2]; exact Em.eI_popSafe _ (by decide) (by decide))⟩
  · simp only [emitByte, emitOpEffect]; omega
  · rw [← n1]; simp [emitOpEffect, emitByte]
omit LY J in
/-- `?:` after the middle operand: the jump over the `else` branch, then the `else` label. -/
theorem tern_ok2 {e e2 e3 : Em} {opn : List (Nat × Nat)} {a : Nat}
    (h2 : ExprOk e e2 ((a, e.sp) :: opn) 0) (h3 : ExprOk e2 e3 ((a, e.sp) :: opn) 1)
    (hL : (((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8).len ≤ 65535) :
    ExprOk e (((((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8).setSp e.sp).patch a)
      ((e3.len + 1, e.sp + 1) :: opn) 0 := by
  obtain ⟨X3, I3, s3, n3, -⟩ := h2.trans h3
  simp only [emitOpEffect_len, emitByte_len] at hL
  obtain ⟨I4, X4⟩ := e3.emitJump_inv I3 (op := 33) (pops := 0) (by decide) (effOf_jmp _)
    (by omega) (by omega)
  have e4 : e3.emitIns 33 0 0 (u16b 65535) = ((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8 :=
    rfl
  rw [e4, s3, show e.sp + (0 + 1) - 0 = e.sp + 1 by omega] at I4
  rw [e4] at X4
  have hb := I3.2.2.2.2.2.2.1
  have hsm := I3.2.2.2.1
  obtain ⟨I5, X5⟩ := Em.setSp_inv _ I4 (s := e.sp)
    (by simp only [emitByte, emitOpEffect]; omega)
    (by simp only [emitByte, emitOpEffect, len, List.length_append] at hb ⊢; simp; omega)
    ⟨e3.len, by simp [emitByte, emitOpEffect], by
      simp [emitByte, emitOpEffect, byte, len, Op.JMP]⟩
  have ok5 : ExprOk e ((((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8).setSp e.sp)
      ((e3.len + 1, e.sp + 1) :: (a, e.sp) :: opn) 0 :=
    ⟨X3.trans (X4.trans X5), I5, by simp [setSp], by rw [← n3]; simp [setSp, emitByte, emitOpEffect],
      Or.inl (show (e3.emitIns 33 0 0 (u16b 65535)).PopSafe from Em.eI_popSafe _ (by decide) (by decide))⟩
  obtain ⟨X6, I6, s6, n6, -⟩ := ok5
  have hnd := I6.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨I7, X7⟩ := Em.patch_inv _ I6 (a := a) (by simp [setSp])
  have hf : ((e3.len + 1, e.sp + 1) :: (a, e.sp) :: opn).filter (fun p => decide (p.1 ≠ a)) =
      (e3.len + 1, e.sp + 1) :: opn := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at hnd
    have hne : e3.len + 1 ≠ a := fun h => hnd.1 (.inl h)
    rw [List.filter_cons_of_pos (by simpa using hne), List.filter_cons_of_neg (by simp)]
    congr 1
    apply List.filter_eq_self.2
    intro p hp; simp only [decide_eq_true_eq]; rintro rfl; exact hnd.2.1 ⟨p, hp, rfl⟩
  rw [hf] at I7
  exact ⟨X6.trans X7, I7, by rw [← s6]; rfl, by rw [← n6]; rfl, Or.inl (Em.patch_popSafe _ I6 a)⟩

end SafeJIT.Sep
