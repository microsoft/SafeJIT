/-
General-purpose registers at a symbolic index.

The model reads and writes `x1`…`x31` through a 32-way match on the index
(`rX`, `wX`).  `gpr f i` and `setGpr f i v` name the same lookup and update on a
register file, and `tfin_rX_bits`/`tfin_wX_bits` let `twalk` step over
`rX_bits r`/`wX_bits r v` at a symbolic index in one go; each is proved once,
by evaluating all 32 cases.
-/
import JuicySteak.Proc.TFin

namespace JuicySteak.Proc

open Sail LeanRV64D LeanRV64D.Functions
open Sail.ArchSem (FreeM)

/-- The index of a register, as a number below 32. -/
def ridx : regidx → Nat
  | .Regidx i => i.toNat

theorem ridx_lt (r : regidx) : ridx r < 32 := by
  cases r with | Regidx i => exact i.isLt

/-- General-purpose register `i` (`x0`, and indices from 32 up, read as zero). -/
def gpr (f : Regs) : Nat → BitVec 64
  | 1 => f .x1
  | 2 => f .x2
  | 3 => f .x3
  | 4 => f .x4
  | 5 => f .x5
  | 6 => f .x6
  | 7 => f .x7
  | 8 => f .x8
  | 9 => f .x9
  | 10 => f .x10
  | 11 => f .x11
  | 12 => f .x12
  | 13 => f .x13
  | 14 => f .x14
  | 15 => f .x15
  | 16 => f .x16
  | 17 => f .x17
  | 18 => f .x18
  | 19 => f .x19
  | 20 => f .x20
  | 21 => f .x21
  | 22 => f .x22
  | 23 => f .x23
  | 24 => f .x24
  | 25 => f .x25
  | 26 => f .x26
  | 27 => f .x27
  | 28 => f .x28
  | 29 => f .x29
  | 30 => f .x30
  | 31 => f .x31
  | _ => 0

/-- Write general-purpose register `i` (writes to `x0` are dropped). -/
def setGpr (f : Regs) (i : Nat) (v : BitVec 64) : Regs :=
  match i with
  | 1 => f.set .x1 v
  | 2 => f.set .x2 v
  | 3 => f.set .x3 v
  | 4 => f.set .x4 v
  | 5 => f.set .x5 v
  | 6 => f.set .x6 v
  | 7 => f.set .x7 v
  | 8 => f.set .x8 v
  | 9 => f.set .x9 v
  | 10 => f.set .x10 v
  | 11 => f.set .x11 v
  | 12 => f.set .x12 v
  | 13 => f.set .x13 v
  | 14 => f.set .x14 v
  | 15 => f.set .x15 v
  | 16 => f.set .x16 v
  | 17 => f.set .x17 v
  | 18 => f.set .x18 v
  | 19 => f.set .x19 v
  | 20 => f.set .x20 v
  | 21 => f.set .x21 v
  | 22 => f.set .x22 v
  | 23 => f.set .x23 v
  | 24 => f.set .x24 v
  | 25 => f.set .x25 v
  | 26 => f.set .x26 v
  | 27 => f.set .x27 v
  | 28 => f.set .x28 v
  | 29 => f.set .x29 v
  | 30 => f.set .x30 v
  | 31 => f.set .x31 v
  | _ => f

/-- `r` is not one of `x1`…`x31`. -/
def NotGpr (r : Register) : Prop := r ≠ .x1 ∧ r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance : DecidablePred NotGpr := fun r => by unfold NotGpr; infer_instance

theorem gpr_zero (f : Regs) : gpr f 0 = 0 := rfl

theorem gpr_set_notGpr (f : Regs) (r : Register) (v : RegisterType r) (h : NotGpr r) (i : Nat) :
    gpr (f.set r v) i = gpr f i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
  unfold gpr; split <;> simp only [MachCSL.BootRegs.set] <;>
    (try rw [dif_neg (by intro e; subst e; simp_all)])

theorem setGpr_apply_notGpr (f : Regs) (i : Nat) (v : BitVec 64) (r : Register) (h : NotGpr r) :
    setGpr f i v r = f r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
  unfold setGpr; split <;> simp only [MachCSL.BootRegs.set] <;>
    (try rw [dif_neg (by intro e; subst e; simp_all)])

set_option maxHeartbeats 0 in
theorem gpr_setGpr (f : Regs) (i : Nat) (v : BitVec 64) (j : Nat) (hi : i < 32) :
    gpr (setGpr f i v) j = if j = i ∧ i ≠ 0 then v else gpr f j := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold gpr <;> split <;> first | rfl | simp_all [setGpr]

theorem texec_rX_bits {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (r : regidx)
    (k : BitVec 64 → SailM X) :
    texec orc ans f (FreeM.bind (rX_bits r) k) = texec orc ans f (k (gpr f (ridx r))) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := r
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by simp at hn; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem texec_wX_bits {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (r : regidx)
    (v : BitVec 64) (k : Unit → SailM X) :
    texec orc ans f (FreeM.bind (wX_bits r v) k) = texec orc ans (setGpr f (ridx r) v) (k ()) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := r
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by simp at hn; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

section
variable {X : Type} {Q : X → Regs → Orc → List MemEv → Prop} {orc : Orc} {ans : List Ans}
  {f : Regs}

theorem tfin_rX_bits (r : regidx) (k : BitVec 64 → SailM X) (v : BitVec 64)
    (hv : gpr f (ridx r) = v) (h : TFin Q orc ans f (k v)) :
    TFin Q orc ans f (FreeM.bind (rX_bits r) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by rw [texec_rX_bits, hv]; exact h1, h2⟩

theorem tfin_wX_bits (r : regidx) (v : BitVec 64) (k : Unit → SailM X)
    (h : TFin Q orc ans (setGpr f (ridx r) v) (k ())) :
    TFin Q orc ans f (FreeM.bind (wX_bits r v) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by rw [texec_wX_bits]; exact h1, h2⟩

end

end JuicySteak.Proc
