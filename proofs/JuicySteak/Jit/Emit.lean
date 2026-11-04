import JuicySteak.Jit.Li

/-!
# The code of the emitters

The words each emitter appends (`exec_*`), and running them (`wp_*`).
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `ld rd, off(base)`. -/
abbrev wLD (rd base : Nat) (off : Int) : W := (Instr.ld (rg rd) (rg base) (BitVec.ofInt 12 off)).encode

/-- `sd rs, off(base)`. -/
abbrev wSD (rs base : Nat) (off : Int) : W :=
  (Instr.sd (rg base) (rg rs) ((BitVec.ofInt 12 off).extractLsb' 5 7)
    ((BitVec.ofInt 12 off).extractLsb' 0 5)).encode

/-- `add rd, a, b`. -/
abbrev wADD (rd a b : Nat) : W := (Instr.add (rg rd) (rg a) (rg b)).encode

/-- Whether an offset fits in 12 bits. -/
abbrev Short (off : Int) : Prop := -2048 ≤ off ∧ off < 2048

def ldxCode (rd base : Nat) (off : Int) : List W :=
  if Short off then [wLD rd base off] else liCode T6 off ++ [wADD T6 T6 base, wLD rd T6 0]

def sdxCode (rs base : Nat) (off : Int) : List W :=
  if Short off then [wSD rs base off] else liCode T6 off ++ [wADD T6 T6 base, wSD rs T6 0]

/-- The registers after the address computation of `LDX`/`SDX` (`t6` is scratch). -/
def scr (x : Nat → BitVec 64) (base : Nat) (off : Int) : Nat → BitVec 64 :=
  if Short off then x else updX x T6 (BitVec.ofInt 64 off + x base)

@[simp] theorem scr_ne {x : Nat → BitVec 64} {base : Nat} {off : Int} {j : Nat} (h : j ≠ 31) :
    scr x base off j = x j := by
  unfold scr; split
  · rfl
  · simp only [updX, T6]; rw [if_neg (by omega)]

theorem exec_LDX {rd base : Nat} (h1 : rd < 32) (h2 : base < 32) (off : Int) (o1 : -2 ^ 63 ≤ off)
    (o2 : off < 2 ^ 63) (i : JIn) (s : JS) :
    exec (LDX rd base off) i s = ((), { s with buf := s.buf ++ ldxCode rd base off }) := by
  rw [LDX, ldxCode]
  by_cases h : -2048 ≤ off ∧ off < 2048
  · simp only [Short, h, and_self, if_true, LD_eq off h1 h2, exec_put]
  · simp only [Short, h, if_false, exec_bind, exec_LI (show T6 < 32 by decide) off o1 o2,
      ADD_eq (show T6 < 32 by decide) (show T6 < 32 by decide) h2, LD_eq 0 h1 (show T6 < 32 by decide),
      exec_put, List.append_assoc, List.cons_append, List.nil_append]

theorem exec_SDX {rs base : Nat} (h1 : rs < 32) (h2 : base < 32) (off : Int) (o1 : -2 ^ 63 ≤ off)
    (o2 : off < 2 ^ 63) (i : JIn) (s : JS) :
    exec (SDX rs base off) i s = ((), { s with buf := s.buf ++ sdxCode rs base off }) := by
  rw [SDX, sdxCode]
  by_cases h : -2048 ≤ off ∧ off < 2048
  · simp only [Short, h, and_self, if_true, SD_eq off h1 h2, exec_put]
  · simp only [Short, h, if_false, exec_bind, exec_LI (show T6 < 32 by decide) off o1 o2,
      ADD_eq (show T6 < 32 by decide) (show T6 < 32 by decide) h2, SD_eq 0 h1 (show T6 < 32 by decide),
      exec_put, List.append_assoc, List.cons_append, List.nil_append]

variable [G : JuicyGS]

theorem wp_ldx {E : CoPset} {B : Addr} {C : List W} {rd base : Nat} (h1 : rd < 32)
    (h2 : base < 32) (h3 : base ≠ 31) (off : Int) (o1 : -2 ^ 63 ≤ off) (o2 : off < 2 ^ 63) {n : Nat}
    {x f : Nat → BitVec 64} {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hs : Seg C n (ldxCode rd base off)) (hx0 : x 0 = 0) (ha : x base + BitVec.ofInt 64 off = a)
    (hal : a.toNat % 8 = 0) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p 8 w -∗
      ▷ (ptsN a dq p 8 w -∗ WP (AExpr.run ⟨ipc B (n + (ldxCode rd base off).length),
          updX (scr x base off) rd w, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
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

theorem wp_sdx {E : CoPset} {B : Addr} {C : List W} {rs base : Nat} (h1 : rs < 32) (hr : rs ≠ 31)
    (h2 : base < 32) (h3 : base ≠ 31) (off : Int) (o1 : -2 ^ 63 ≤ off) (o2 : off < 2 ^ 63) {n : Nat}
    {x f : Nat → BitVec 64} {a : Addr} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hs : Seg C n (sdxCode rs base off)) (hx0 : x 0 = 0) (ha : x base + BitVec.ofInt 64 off = a)
    (hal : a.toNat % 8 = 0) (hpr : p.r = true) (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 8 w -∗
      ▷ (ptsN a (.own 1) p 8 (x rs) -∗ WP (AExpr.run ⟨ipc B (n + (sdxCode rs base off).length),
          scr x base off, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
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

end JuicySteak.Jit
