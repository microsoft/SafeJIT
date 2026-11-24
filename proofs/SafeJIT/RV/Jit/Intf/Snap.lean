import SafeJIT.RV.Jit.SnapKeep
import SafeJIT.RV.Jit.Intf.VCode

/-!
# The flushes and the deopt snapshot of a step

The code of `flushBelow`, the snapshot taken by `snapN` (so that the stub materializes the
pending slots as they were before the op), and the buffer lengths along the trajectory.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep Std.Do

theorem SK.exec {α} {m : JM α} {σ : SnapK} {P : Prop}
    (h : P → ⦃fun _ s => ⌜SK σ s⌝⦄ m ⦃⇓ _ _ s => ⌜SK σ s⌝⦄) (hP : P) (i : JIn) (s : JS)
    (hs : SK σ s) : SK σ (exec m i s).2 :=
  triple_exec (Q := fun _ s => SK σ s) (h hP) i s hs

theorem TL.genStep_exec (pc : Nat) (i : JIn) (s : JS) (h : TL i s) : TL i (exec (genStep pc) i s).2 := by
  have := TL.genStep_spec pc i s h
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this

theorem TL.startState (i : JIn) : TL i (startState i) := by
  rw [startState_eq]; simp [TL, faState, initState, NPOOL]

theorem traj_TL (i : JIn) (n : Nat) : TL i (traj i n).2 := by
  induction n with
  | zero => exact TL.startState i
  | succ n ih =>
    simp only [traj]; split
    · exact TL.genStep_exec _ i _ ih
    · exact ih

theorem TL.preInsn {i : JIn} {t : JS} (pc : Nat) (h : TL i t) : TL i (preInsn pc i t) := by
  unfold SafeJIT.Jit.preInsn TL at *; simp only; split <;> split <;> simp_all [faState]

theorem exec_flushBelow (i : JIn) (n : Int) (s : JS)
    (hk : (s.pb : Int) < n → i.fc.nlocals + n.toNat < 2 ^ 40) :
    exec (flushBelow n) i s =
      ((), { s with buf := s.buf ++ flushW i.fc.nlocals s.pkind s.parg s.pb (min (n - s.pb).toNat NPOOL),
                    pb := if (s.pb : Int) < n then n.toNat else s.pb }) := by
  simp only [flushBelow, exec_bind, exec_get]
  by_cases h : (s.pb : Int) < n
  · rw [exec_flushN i _ _ (by have := hk h; simp only [NPOOL]; omega)]
    simp_all
  · rw [show min (n - s.pb).toNat NPOOL = 0 by omega]
    simp [flushN, flushW, if_neg h]

/-- The snapshot list after `snapN k c` (from the pending list `f`, pending base `pb`). -/
def snapL {α} (f : List α) (d : α) (pb : Nat) : Nat → Nat → List α → List α
  | _, 0, l => l
  | k, c + 1, l => snapL f d pb (k + 1) c (l.set (k - pb) (f.getD k d))

theorem exec_snapN (i : JIn) (k c : Nat) (s : JS) :
    exec (snapN k c) i s = ((), { s with spk := snapL s.pkind 0 s.pb k c s.spk,
                                         spa := snapL s.parg 0 s.pb k c s.spa }) := by
  induction c generalizing k s with
  | zero => rfl
  | succ c ih =>
    simp only [snapN, exec_bind, exec_modify]
    rw [ih]; rfl

theorem snapL_length {α} (f : List α) (d : α) (pb k c : Nat) (l : List α) :
    (snapL f d pb k c l).length = l.length := by
  induction c generalizing k l with
  | zero => rfl
  | succ c ih => simp [snapL, ih]

theorem snapL_getD {α} (f : List α) (d : α) (pb k c : Nat) (l : List α) (hk : pb ≤ k)
    (hl : k - pb + c ≤ l.length) (j : Nat) (hj1 : k ≤ j) (hj2 : j < k + c) :
    (snapL f d pb k c l).getD (j - pb) d = f.getD j d := by
  induction c generalizing k l with
  | zero => omega
  | succ c ih =>
    simp only [snapL]
    by_cases hjk : j = k
    · subst hjk
      have keep : ∀ (c : Nat) (k' : Nat) (l' : List α), j < k' →
          (snapL f d pb k' c l').getD (j - pb) d = l'.getD (j - pb) d := by
        intro c; induction c with
        | zero => intro _ _ _; rfl
        | succ c ih2 =>
          intro k' l' hk'
          simp only [snapL]; rw [ih2 _ _ (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
          rw [if_neg (by omega)]
      rw [keep _ _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
      rw [if_pos trivial, if_pos (by omega)]; rfl
    · exact ih (k + 1) _ (by omega) (by simp; omega) (by omega) (by omega)

/-- The stub's materialization of a snapshot of the pending slots is their flush. -/
theorem stubW_eq_flushW (nl spb : Nat) (spk pk : List Nat) (spa pa : List (BitVec 64)) (k c : Nat)
    (hk : spb ≤ k)
    (h1 : ∀ j, k ≤ j → j < k + c → spk.getD (j - spb) 0 = pk.getD j 0)
    (h2 : ∀ j, k ≤ j → j < k + c → spa.getD (j - spb) 0 = pa.getD j 0) :
    stubW nl spb spk spa k c = flushW nl pk pa k c := by
  induction c generalizing k with
  | zero => rfl
  | succ c ih =>
    simp only [stubW, flushW]
    rw [h1 k (by omega) (by omega), h2 k (by omega) (by omega),
      ih (k + 1) (by omega) (fun j a b => h1 j (by omega) (by omega))
        (fun j a b => h2 j (by omega) (by omega))]

end SafeJIT.Jit
