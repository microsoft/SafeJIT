/-
`InitRegs` is satisfiable: the exec program runs to completion (no memory
access, no failed assertion), so the initial-state hypothesis of the
top-level theorem is not vacuous.
-/
import SafeJIT.X86.Init

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86

/-- `RegRun` with every choice answered by its first alternative. -/
def regRunD {X : Type} : SailM X → Regs → Option (X × Regs)
  | .pure x, f => some (x, f)
  | .impure (.inl (.error _)) _, _ => none
  | .impure (.inr n) k, f =>
    if h : (show Nat from n) = 0 then none
    else regRunD (k ⟨0, by simp only at h ⊢; omega⟩) f
  | .impure (.inl (.ok o)) k, f =>
    match o, k with
    | .regRead r _, k => regRunD (k (f r)) f
    | .regWrite r _ v, k => regRunD (k ()) (f.set r v)
    | .printMessage _, k => regRunD (k ()) f
    | _, _ => none

theorem regRun_of_regRunD {X : Type} (m : SailM X) (f : Regs) (x : X) (f' : Regs)
    (h : regRunD m f = some (x, f')) : RegRun m f x f' := by
  induction m generalizing f with
  | pure y =>
    simp only [regRunD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .pure _ _
  | impure call k ih =>
    rcases call with (e | o) | n
    · simp [regRunD] at h
    · cases o <;> simp only [regRunD, reduceCtorEq] at h
      case regRead r a => exact .regRead _ _ _ _ _ _ (ih _ _ h)
      case regWrite r a v => exact .regWrite _ _ _ _ _ _ _ (ih _ _ h)
      case printMessage s => exact .message _ _ _ _ _ (ih _ _ h)
    · rcases (show ∃ m : Nat, (show Nat from n) = m from ⟨_, rfl⟩) with ⟨m, hm⟩
      cases m with
      | zero => simp [regRunD, hm] at h
      | succ m =>
        change Nat at n; subst hm
        exact .choose _ _ _ _ _ _ (ih _ _ (by simpa [regRunD] using h))

/-- Some register file (the power-on contents are arbitrary). -/
def someRegs : Regs := fun r => by cases r <;> exact default

set_option maxRecDepth 200000 in
theorem execProg_runs (entry sp : BitVec 64) :
    (regRunD (execProg entry sp) someRegs).isSome = true := by
  with_unfolding_all rfl

/-- `InitRegs` is satisfiable: exec always produces a register file. -/
theorem initRegs_nonempty (entry sp : BitVec 64) : ∃ f, InitRegs entry sp f := by
  have h := execProg_runs entry sp
  obtain ⟨⟨⟨⟩, f⟩, hf⟩ := Option.isSome_iff_exists.mp h
  exact ⟨f, someRegs, regRun_of_regRunD _ _ _ _ hf⟩

end SafeJIT.X86
