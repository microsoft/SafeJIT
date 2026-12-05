/-
Floating-point registers at a symbolic index (the counterpart of `Gpr`).

`fpr f i` and `setFpr f i v` are the lookup and update of `f0`…`f31`.
`tfin_rF_bits`/`tfin_wF_bits` let `twalk` step over `rF_bits r`/`wF_bits r v` at a
symbolic index in one go.  An FPR write is followed by `dirty_fd_context`
(marking the FP state Dirty in `mstatus`), which `tfin_wF_bits` leaves for the
walker.
-/
import SafeJIT.RV.Proc.Gpr

namespace SafeJIT.Proc

open Sail LeanRV64D LeanRV64D.Functions
open Sail.ArchSem (FreeM)

/-- The index of an FP register, as a number below 32. -/
def fidx : fregidx → Nat
  | .Fregidx i => i.toNat

@[simp] theorem fidx_Fregidx (i : BitVec 5) : fidx (.Fregidx i) = i.toNat := rfl

/-- FP register `i` (indices from 32 up read as zero). -/
def fpr (f : Regs) : Nat → BitVec 64
  | 0 => f .f0
  | 1 => f .f1
  | 2 => f .f2
  | 3 => f .f3
  | 4 => f .f4
  | 5 => f .f5
  | 6 => f .f6
  | 7 => f .f7
  | 8 => f .f8
  | 9 => f .f9
  | 10 => f .f10
  | 11 => f .f11
  | 12 => f .f12
  | 13 => f .f13
  | 14 => f .f14
  | 15 => f .f15
  | 16 => f .f16
  | 17 => f .f17
  | 18 => f .f18
  | 19 => f .f19
  | 20 => f .f20
  | 21 => f .f21
  | 22 => f .f22
  | 23 => f .f23
  | 24 => f .f24
  | 25 => f .f25
  | 26 => f .f26
  | 27 => f .f27
  | 28 => f .f28
  | 29 => f .f29
  | 30 => f .f30
  | 31 => f .f31
  | _ => 0

/-- Write FP register `i` (indices from 32 up are dropped). -/
def setFpr (f : Regs) (i : Nat) (v : BitVec 64) : Regs :=
  match i with
  | 0 => f.set .f0 v
  | 1 => f.set .f1 v
  | 2 => f.set .f2 v
  | 3 => f.set .f3 v
  | 4 => f.set .f4 v
  | 5 => f.set .f5 v
  | 6 => f.set .f6 v
  | 7 => f.set .f7 v
  | 8 => f.set .f8 v
  | 9 => f.set .f9 v
  | 10 => f.set .f10 v
  | 11 => f.set .f11 v
  | 12 => f.set .f12 v
  | 13 => f.set .f13 v
  | 14 => f.set .f14 v
  | 15 => f.set .f15 v
  | 16 => f.set .f16 v
  | 17 => f.set .f17 v
  | 18 => f.set .f18 v
  | 19 => f.set .f19 v
  | 20 => f.set .f20 v
  | 21 => f.set .f21 v
  | 22 => f.set .f22 v
  | 23 => f.set .f23 v
  | 24 => f.set .f24 v
  | 25 => f.set .f25 v
  | 26 => f.set .f26 v
  | 27 => f.set .f27 v
  | 28 => f.set .f28 v
  | 29 => f.set .f29 v
  | 30 => f.set .f30 v
  | 31 => f.set .f31 v
  | _ => f

/-- `r` is not one of `f0`…`f31`. -/
def NotFpr (r : Register) : Prop := r ≠ .f0 ∧ r ≠ .f1 ∧ r ≠ .f2 ∧ r ≠ .f3 ∧ r ≠ .f4 ∧ r ≠ .f5 ∧ r ≠ .f6 ∧ r ≠ .f7 ∧ r ≠ .f8 ∧ r ≠ .f9 ∧ r ≠ .f10 ∧ r ≠ .f11 ∧ r ≠ .f12 ∧ r ≠ .f13 ∧ r ≠ .f14 ∧ r ≠ .f15 ∧ r ≠ .f16 ∧ r ≠ .f17 ∧ r ≠ .f18 ∧ r ≠ .f19 ∧ r ≠ .f20 ∧ r ≠ .f21 ∧ r ≠ .f22 ∧ r ≠ .f23 ∧ r ≠ .f24 ∧ r ≠ .f25 ∧ r ≠ .f26 ∧ r ≠ .f27 ∧ r ≠ .f28 ∧ r ≠ .f29 ∧ r ≠ .f30 ∧ r ≠ .f31

instance : DecidablePred NotFpr := fun r => by unfold NotFpr; infer_instance

theorem fpr_set_notFpr (f : Regs) (r : Register) (v : RegisterType r) (h : NotFpr r) (i : Nat) :
    fpr (f.set r v) i = fpr f i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
  unfold fpr; split <;> simp only [MachCSL.BootRegs.set] <;>
    (try rw [dif_neg (by intro e; subst e; simp_all)])

theorem setFpr_apply_notFpr (f : Regs) (i : Nat) (v : BitVec 64) (r : Register) (h : NotFpr r) :
    setFpr f i v r = f r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
  unfold setFpr; split <;> simp only [MachCSL.BootRegs.set] <;>
    (try rw [dif_neg (by intro e; subst e; simp_all)])

set_option maxHeartbeats 0 in
theorem fpr_setFpr (f : Regs) (i : Nat) (v : BitVec 64) (j : Nat) (hi : i < 32) :
    fpr (setFpr f i v) j = if j = i then v else fpr f j := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold fpr <;> split <;> first | rfl | simp_all

set_option maxHeartbeats 0 in
theorem gpr_setFpr (f : Regs) (i : Nat) (v : BitVec 64) (j : Nat) :
    gpr (setFpr f i v) j = gpr f j := by
  unfold setFpr; split <;> first | rfl | exact gpr_set_notGpr _ _ _ (by decide) _

set_option maxHeartbeats 0 in
theorem fpr_setGpr (f : Regs) (i : Nat) (v : BitVec 64) (j : Nat) :
    fpr (setGpr f i v) j = fpr f j := by
  unfold setGpr; split <;> first | rfl | exact fpr_set_notFpr _ _ _ (by decide) _

/-- The register write of `wF` (without the `mstatus` update). -/
def wFraw (n : Nat) (v : BitVec 64) : SailM Unit :=
  match n with
  | 0 => writeReg .f0 v
  | 1 => writeReg .f1 v
  | 2 => writeReg .f2 v
  | 3 => writeReg .f3 v
  | 4 => writeReg .f4 v
  | 5 => writeReg .f5 v
  | 6 => writeReg .f6 v
  | 7 => writeReg .f7 v
  | 8 => writeReg .f8 v
  | 9 => writeReg .f9 v
  | 10 => writeReg .f10 v
  | 11 => writeReg .f11 v
  | 12 => writeReg .f12 v
  | 13 => writeReg .f13 v
  | 14 => writeReg .f14 v
  | 15 => writeReg .f15 v
  | 16 => writeReg .f16 v
  | 17 => writeReg .f17 v
  | 18 => writeReg .f18 v
  | 19 => writeReg .f19 v
  | 20 => writeReg .f20 v
  | 21 => writeReg .f21 v
  | 22 => writeReg .f22 v
  | 23 => writeReg .f23 v
  | 24 => writeReg .f24 v
  | 25 => writeReg .f25 v
  | 26 => writeReg .f26 v
  | 27 => writeReg .f27 v
  | 28 => writeReg .f28 v
  | 29 => writeReg .f29 v
  | 30 => writeReg .f30 v
  | 31 => writeReg .f31 v
  | _ => pure ()

set_option maxHeartbeats 0 in
/-- `wF_bits` is the register write followed by `dirty_fd_context`. -/
theorem wF_bits_eq (r : fregidx) (v : BitVec 64) :
    wF_bits r v = FreeM.bind (wFraw (fidx r) v) (fun _ => dirty_fd_context ()) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := r
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by simp at hn; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  (simp only [wF_bits, wF, wFraw, fidx, fregval_into_freg, BitVec.toNatInt]
   show (do Sail.ArchSem.PreSail.assert _ _; _) = _
   with_unfolding_all rfl)

theorem texec_wFraw {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (n : Nat) (hn : n < 32)
    (v : BitVec 64) (k : Unit → SailM X) :
    texec orc ans f (FreeM.bind (wFraw n v) k) = texec orc ans (setFpr f n v) (k ()) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem texec_rF_bits {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (r : fregidx)
    (k : BitVec 64 → SailM X) :
    texec orc ans f (FreeM.bind (rF_bits r) k) = texec orc ans f (k (fpr f (fidx r))) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := r
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by simp at hn; omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_unfolding_all rfl

section
variable {X : Type} {Q : X → Regs → Orc → List MemEv → Prop} {orc : Orc} {ans : List Ans}
  {f : Regs}

theorem tfin_rF_bits (r : fregidx) (k : BitVec 64 → SailM X) (v : BitVec 64)
    (hv : fpr f (fidx r) = v) (h : TFin Q orc ans f (k v)) :
    TFin Q orc ans f (FreeM.bind (rF_bits r) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by rw [texec_rF_bits, hv]; exact h1, h2⟩

theorem tfin_wF_bits (r : fregidx) (v : BitVec 64) (k : Unit → SailM X)
    (h : TFin Q orc ans (setFpr f (fidx r) v) (FreeM.bind (dirty_fd_context ()) k)) :
    TFin Q orc ans f (FreeM.bind (wF_bits r v) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  refine ⟨x, f', orc', evs, ?_, h2⟩
  have hr : fidx r < 32 := by obtain ⟨⟨⟨n, hn⟩⟩⟩ := r; simpa [fidx] using hn
  rw [wF_bits_eq, bind_assoc_freeM, texec_wFraw _ _ _ _ hr]; exact h1

end

end SafeJIT.Proc
