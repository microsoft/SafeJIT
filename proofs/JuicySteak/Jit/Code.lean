import JuicySteak.Jit.Encode
import JuicySteak.Proc.DecodeEnc
import JuicySteak.Sep.Tactic

/-!
# Executing JIT code

`codeAt B C` owns the words `C` of JIT code at `B` (persistently, executable). The rules
`wp_jit_none`, `wp_jit_load` and `wp_jit_store` execute the instruction at `B + 4n`, and the
tactic `jit_step` applies them (cf. `sl_step` for `.text`).
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The address of the instruction `n` of code at `B`. -/
abbrev ipc (B : Addr) (n : Nat) : Addr := B + BitVec.ofNat 64 (4 * n)

theorem ipc_succ (B : Addr) (n : Nat) : ipc B n + 4#64 = ipc B (n + 1) := by
  simp only [ipc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

@[simp] theorem ipc_add4 (B : Addr) (n : Nat) : ipc B n + 4 = ipc B (n + 1) := ipc_succ B n

@[simp] theorem zero_add64 (a : BitVec 64) : 0 + a = a := BitVec.zero_add a

theorem ipc_add (B : Addr) (n k : Nat) : ipc B n + BitVec.ofNat 64 (4 * k) = ipc B (n + k) := by
  simp only [ipc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A branch/jump by `(t - n) * 4` bytes from instruction `n` lands at instruction `t`. -/
theorem ipc_off (B : Addr) (n t : Nat) :
    ipc B n + BitVec.ofInt 64 (((t : Int) - n) * 4) = ipc B t := by
  simp only [ipc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The branch offset field of `brInstr … off`, for even `off` in range. -/
theorem brOff (off : Int) (h1 : -4096 ≤ off) (h2 : off < 4096) (h3 : off % 2 = 0) :
    let b := BitVec.ofInt 13 off
    ((b.extractLsb' 12 1 ++ b.extractLsb' 11 1 ++ b.extractLsb' 5 6 ++ b.extractLsb' 1 4 ++ 0#1).signExtend 64) =
      BitVec.ofInt 64 off := by
  intro b
  have : b.signExtend 64 = BitVec.ofInt 64 off := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    simp only [Int.bmod, Nat.reducePow]; split <;> split <;> omega
  rw [← this]
  have h0 : b.extractLsb' 0 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (0 : BitVec 1).toNat = 0 from rfl]
    simp only [b, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
    omega
  revert h0; generalize b = c; intro h0; bv_decide

/-- The jump offset field of `jalInstr … off`, for even `off` in range. -/
theorem jOff (off : Int) (h1 : -(2 ^ 20) ≤ off) (h2 : off < 2 ^ 20) (h3 : off % 2 = 0) :
    let b := BitVec.ofInt 21 off
    ((b.extractLsb' 20 1 ++ b.extractLsb' 12 8 ++ b.extractLsb' 11 1 ++ b.extractLsb' 1 10 ++ 0#1).signExtend 64) =
      BitVec.ofInt 64 off := by
  intro b
  have : b.signExtend 64 = BitVec.ofInt 64 off := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    simp only [Int.bmod, Nat.reducePow]; split <;> split <;> omega
  rw [← this]
  have h0 : b.extractLsb' 0 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (0 : BitVec 1).toNat = 0 from rfl]
    simp only [b, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
    omega
  revert h0; generalize b = c; intro h0; bv_decide

variable [G : JuicyGS]

/-- The JIT code `C` at `B`: every word is an executable `instrAt`. -/
def codeAt (B : Addr) (C : List W) : IP :=
  iprop(⌜∀ n < C.length, TextPC (ipc B n)⌝ ∗ □ ∀ n w, ⌜C[n]? = some w⌝ → instrAt (ipc B n) w)

instance {B C} : Persistent (codeAt (G := G) B C) := by unfold codeAt; infer_instance

theorem codeAt_at {B : Addr} {C : List W} {n : Nat} {w : W} (h : C[n]? = some w) :
    codeAt (G := G) B C ⊢ ⌜TextPC (ipc B n)⌝ ∗ instrAt (ipc B n) w := by
  unfold codeAt
  iintro ⟨%ht, #H⟩
  isplitl
  · ipureintro; exact ht n (List.getElem?_eq_some_iff.1 h).1
  · iapply H; ipureintro; exact h

theorem wp_jit_none {E : CoPset} {B : Addr} {C : List W} {n : Nat} {i : Instr} {r : ARegs}
    {Φ : Byte → IP} (hC : C[n]? = some i.encode) (hpc : r.pc = ipc B n)
    (hd : Instr.decode i.encode = some i) (ha : i.access r = .none) :
    ⊢ codeAt B C -∗
      ▷ (∀ fl m, WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  ihave ⟨%ht, Hi⟩ := codeAt_at hC $$ Hc
  rw [← hpc] at ht ⊢
  iapply (wp_none ha ht hd) $$ Hi H

/-- A step of an instruction that only writes registers. -/
theorem wp_jit_reg {E : CoPset} {B : Addr} {C : List W} {n : Nat} {i : Instr} {r : ARegs}
    {x' : Nat → BitVec 64} {Φ : Byte → IP} (hC : C[n]? = some i.encode) (hpc : r.pc = ipc B n)
    (hd : Instr.decode i.encode = some i) (ha : i.access r = .none)
    (hn : ∀ m fl, (i.next (r.st m) fl).regs = ⟨ipc B (n + 1), x', r.f⟩) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), x', r.f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_none hC hpc hd ha) $$ Hc
  iintro !> %fl %m
  rw [hn]; iexact H

theorem wp_jit_load {E : CoPset} {B : Addr} {C : List W} {n : Nat} {i : Instr} {r : ARegs}
    {a' a : Addr} {k : Nat} {dq : DFrac} {p : Perm} {w : BitVec (8 * k)} {Φ : Byte → IP}
    (hC : C[n]? = some i.encode) (hpc : r.pc = ipc B n) (hd : Instr.decode i.encode = some i)
    (ha : i.access r = .load a' k) (haa : a' = a) (hn : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hal : a.toNat % k = 0) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p k w -∗
      ▷ (ptsN a dq p k w -∗ ∀ fl m, ⌜m.mem.load a' k = some w⌝ -∗
        WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst haa
  iintro #Hc Hp H
  ihave ⟨%ht, Hi⟩ := codeAt_at hC $$ Hc
  rw [← hpc] at ht ⊢
  iapply (wp_load ha hn hal hpr ht hd) $$ Hi Hp H

theorem wp_jit_store {E : CoPset} {B : Addr} {C : List W} {n : Nat} {i : Instr} {r : ARegs}
    {a' a : Addr} {k : Nat} {p : Perm} {w w' : BitVec (8 * k)} {Φ : Byte → IP}
    (hC : C[n]? = some i.encode) (hpc : r.pc = ipc B n) (hd : Instr.decode i.encode = some i)
    (ha : i.access r = .store a' k w') (haa : a' = a) (hn : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hal : a.toNat % k = 0) (hpr : p.r = true) (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p k w -∗
      ▷ (ptsN a (.own 1) p k w' -∗ WP (AExpr.run ⟨r.pc + 4, r.x, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst haa
  iintro #Hc Hp H
  ihave ⟨%ht, Hi⟩ := codeAt_at hC $$ Hc
  rw [← hpc] at ht ⊢
  iapply (wp_store ha hn hal hpr hpw ht hd) $$ Hi Hp H

/-- `ld rd, off(base)`. -/
theorem wp_jit_ld {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rd base : Nat} {off : BitVec 12}
    {x f : Nat → BitVec 64} {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hC : C[n]? = some (Instr.ld (rg rd) (rg base) off).encode) (hrd : rd < 32) (hb : base < 32)
    (ha : x base + off.signExtend 64 = a) (hal : a.toNat % 8 = 0) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p 8 w -∗
      ▷ (ptsN a dq p 8 w -∗ WP (AExpr.run ⟨ipc B (n + 1), updX x rd w, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp H
  iapply (wp_jit_load (r := ⟨ipc B n, x, f⟩) (k := 8) (w := w) hC rfl (by simp) rfl
    (by simp only [toNat_rg hb]; exact ha) (by decide) hal hpr) $$ Hc Hp
  iintro !> Hp %fl %m %hld
  simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hb, toNat_rg hrd, ha] at hld ⊢
  simp only [hld, Option.getD_some, ipc_add4]
  iapply H $$ Hp

omit G in
theorem sd_imm (o : BitVec 12) :
    (o.extractLsb' 5 7 ++ o.extractLsb' 0 5).signExtend 64 = o.signExtend 64 := by bv_decide

/-- `sd rs, off(base)`. -/
theorem wp_jit_sd {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rs base : Nat} {off : BitVec 12}
    {x f : Nat → BitVec 64} {a : Addr} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hC : C[n]? = some (Instr.sd (rg base) (rg rs) (off.extractLsb' 5 7) (off.extractLsb' 0 5)).encode)
    (hrs : rs < 32) (hb : base < 32)
    (ha : x base + off.signExtend 64 = a) (hal : a.toNat % 8 = 0) (hpr : p.r = true) (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 8 w -∗
      ▷ (ptsN a (.own 1) p 8 (x rs) -∗ WP (AExpr.run ⟨ipc B (n + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp H
  iapply (wp_jit_store (r := ⟨ipc B n, x, f⟩) (k := 8) (w := w) (w' := x rs) hC rfl (by simp)
    (by simp only [Instr.access, toNat_rg hb, toNat_rg hrs, sd_imm]) ha (by decide) hal hpr hpw) $$ Hc Hp
  iintro !> Hp
  simp only [ipc_add4]
  iapply H $$ Hp

omit G in
/-- Whether the branch with `funct3 = f3` is taken. -/
def brCond (f3 : Nat) (u v : BitVec 64) : Bool :=
  match f3 with
  | 0 => u == v
  | 1 => u != v
  | 4 => u.slt v
  | 5 => !u.slt v
  | 6 => decide (u < v)
  | _ => !decide (u < v)

/-- A conditional branch from instruction `n` to instruction `t`. -/
theorem wp_jit_br {E : CoPset} {B : Addr} {C : List W} {n t : Nat} {f3 r1 r2 : Nat}
    {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hC : C[n]? = some (brInstr f3 (rg r1) (rg r2) (((t : Int) - n) * 4)).encode) (hf : BrF3 f3)
    (h1 : r1 < 32) (h2 : r2 < 32) (ho1 : -4096 ≤ ((t : Int) - n) * 4) (ho2 : ((t : Int) - n) * 4 < 4096) :
    ⊢ codeAt B C -∗
      ▷ (if brCond f3 (x r1) (x r2) then WP (AExpr.run ⟨ipc B t, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B (n + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hoff := brOff (((t : Int) - n) * 4) ho1 ho2 (by omega)
  iintro #Hc H
  iapply (wp_jit_none (r := ⟨ipc B n, x, f⟩) hC rfl
    (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [brInstr])
    (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)) $$ Hc
  iintro !> %fl %m
  by_cases hc : brCond f3 (x r1) (x r2) = true <;>
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [brInstr, Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, hoff, ipc_off,
      ipc_add4]
    first
    | rw [if_pos hc, if_pos (by simpa [brCond] using hc)]; iexact H
    | rw [if_neg hc, if_neg (by simpa [brCond] using hc)]; iexact H

/-- `j` from instruction `n` to instruction `t`. -/
theorem wp_jit_j {E : CoPset} {B : Addr} {C : List W} {n t : Nat} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} (hC : C[n]? = some (jalInstr (rg 0) (((t : Int) - n) * 4)).encode)
    (ho1 : -(2 ^ 20) ≤ ((t : Int) - n) * 4) (ho2 : ((t : Int) - n) * 4 < 2 ^ 20) :
    ⊢ codeAt B C -∗ ▷ WP (AExpr.run ⟨ipc B t, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hoff := jOff (((t : Int) - n) * 4) ho1 ho2 (by omega)
  iintro #Hc H
  iapply (wp_jit_none (r := ⟨ipc B n, x, f⟩) hC rfl (by simp [jalInstr]) rfl) $$ Hc
  iintro !> %fl %m
  simp only [jalInstr, Instr.next, ARegs.st, AState.regs, hoff, ipc_off, toNat_rg (show 0 < 32 by decide),
    JuicySteak.Image.updX_zero]
  iexact H

/-- `addi rd, a, imm`. -/
theorem wp_jit_addi {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rd a : Nat} {imm : BitVec 12}
    {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hC : C[n]? = some (Instr.addi (rg rd) (rg a) imm).encode) (hrd : rd < 32) (ha : a < 32) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (x a + imm.signExtend 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) hC rfl (by simp) rfl
    (fun _ _ => by simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg ha, ipc_add4])) $$ Hc H

/-- `jalr rd, imm(a)`. -/
theorem wp_jit_jalr {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rd a : Nat} {imm : BitVec 12}
    {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hC : C[n]? = some (Instr.jalr (rg rd) (rg a) imm).encode) (hrd : rd < 32) (ha : a < 32) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨(x a + imm.signExtend 64) &&& ~~~1#64, updX x rd (ipc B (n + 1)), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_none (r := ⟨ipc B n, x, f⟩) hC rfl (by simp) rfl) $$ Hc
  iintro !> %fl %m
  simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg ha, ipc_add4]
  iexact H

/-- `sw rs, off(base)`. -/
theorem wp_jit_sw {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rs base : Nat} {off : BitVec 12}
    {x f : Nat → BitVec 64} {a : Addr} {p : Perm} {w : BitVec 32} {Φ : Byte → IP}
    (hC : C[n]? = some (Instr.sw (rg base) (rg rs) (off.extractLsb' 5 7) (off.extractLsb' 0 5)).encode)
    (hrs : rs < 32) (hb : base < 32)
    (ha : x base + off.signExtend 64 = a) (hal : a.toNat % 4 = 0) (hpr : p.r = true) (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 4 w -∗
      ▷ (ptsN a (.own 1) p 4 ((x rs).extractLsb' 0 32) -∗
        WP (AExpr.run ⟨ipc B (n + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp H
  iapply (wp_jit_store (r := ⟨ipc B n, x, f⟩) (k := 4) (w := w) (w' := (x rs).extractLsb' 0 32) hC rfl
    (by simp) (by simp only [Instr.access, toNat_rg hb, toNat_rg hrs, sd_imm]) ha (by decide) hal hpr hpw)
    $$ Hc Hp
  iintro !> Hp
  simp only [ipc_add4]
  iapply H $$ Hp

end JuicySteak.Jit
