import SafeJIT.RV.Proc.TFin

/-! Pushing the exception-monad plumbing (`PreSailME.run`, the `MonadLift`
and `tryCatch` folds) past a register access at a symbolic index.  `twalk`
steps over such an access in one go only once it is the head of the
program; these equations bring it there without unfolding it into its
per-register `match`. -/

namespace SafeJIT.Proc
open Sail LeanRV64D LeanRV64D.Functions
open Sail.ArchSem Sail.ArchSem.PreSail

universe u v w

theorem freeM_bind_pure_right {Eff : Type v} [Effect Eff] {α : Type u} (x : FreeM Eff α) :
    FreeM.bind x FreeM.pure = x := by
  induction x with
  | pure a => rfl
  | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)

theorem freeM_bind_pure_left {Eff : Type v} [Effect Eff] {α : Type u} {β : Type w} (a : α)
    (k : α → FreeM Eff β) : FreeM.bind (FreeM.pure a) k = k a := rfl

theorem freeM_bind_impure {Eff : Type v} [Effect Eff] {α : Type u} {β : Type w} (c : Eff)
    (k₁ : Effect.ret c → FreeM Eff α) (k : α → FreeM Eff β) :
    FreeM.bind (FreeM.impure c k₁) k = FreeM.impure c (fun r => FreeM.bind (k₁ r) k) := rfl

theorem freeM_bind_assoc {Eff : Type v} [Effect Eff] {α β γ : Type u} (x : FreeM Eff α)
    (g : α → FreeM Eff β) (h : β → FreeM Eff γ) :
    FreeM.bind (FreeM.bind x g) h = FreeM.bind x (fun a => FreeM.bind (g a) h) := by
  induction x with
  | pure a => rfl
  | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)

section Generic
variable [Arch] {ue : Type}

/-- A program that never raises a Sail error. -/
inductive NoThrow {α : Type u} : PreSailM ue α → Prop
  | pure (a : α) : NoThrow (.pure a)
  | ok (op : InstructionEffect) (k) : (∀ r, NoThrow (k r)) → NoThrow (.impure (.inl (.ok op)) k)
  | choice (c : FinChoice) (k) : (∀ r, NoThrow (k r)) → NoThrow (.impure (.inr c) k)

theorem NoThrow.bind {α β : Type u} {x : PreSailM ue α} {k : α → PreSailM ue β}
    (hx : NoThrow x) (hk : ∀ a, NoThrow (k a)) : NoThrow (FreeM.bind x k) := by
  induction hx with
  | pure a => exact hk a
  | ok op k' _ ih => exact .ok op _ ih
  | choice c k' _ ih => exact .choice c _ ih

theorem NoThrow.readReg (r : Arch.register) : NoThrow (ue := ue) (Sail.ArchSem.PreSail.readReg r) :=
  .ok _ _ fun _ => .pure _

theorem NoThrow.writeReg (r : Arch.register) (v) :
    NoThrow (ue := ue) (Sail.ArchSem.PreSail.writeReg r v) :=
  .ok _ _ fun _ => .pure _

theorem run_bind_lift {α β : Type u} (x : PreSailM ue α) (k : α → PreSailME ue β β) :
    PreSailME.run (FreeM.bind (instMonadLiftPreSailMPreSailME.lift x) k) =
      FreeM.bind x (fun a => PreSailME.run (k a)) := by
  induction x with
  | pure a => rfl
  | impure c k' ih => exact congrArg (FreeM.impure c) (funext ih)

theorem lift_bind {ε : Type v} {α β : Type u} (x : PreSailM ue α) (k : α → PreSailM ue β) :
    instMonadLiftPreSailMPreSailME.lift (ε := ε) (FreeM.bind x k) =
      FreeM.bind (instMonadLiftPreSailMPreSailME.lift x)
        (fun a => instMonadLiftPreSailMPreSailME.lift (k a)) := by
  induction x with
  | pure a => rfl
  | impure c k' ih => exact congrArg (FreeM.impure _) (funext ih)

theorem tryCatchE_bind_lift {ε : Type v} {α β : Type u} {x : PreSailM ue α} (hx : NoThrow x)
    (k : α → PreSailME ue ε β) (h : Sail.Error ue → PreSailME ue ε β) :
    instMonadExceptErrorPreSailME.tryCatch
        (FreeM.bind (instMonadLiftPreSailMPreSailME.lift x) k) h =
      FreeM.bind (instMonadLiftPreSailMPreSailME.lift x)
        (fun a => instMonadExceptErrorPreSailME.tryCatch (k a) h) := by
  induction hx with
  | pure a => rfl
  | ok op k' _ ih => exact congrArg (FreeM.impure _) (funext ih)
  | choice c k' _ ih => exact congrArg (FreeM.impure _) (funext ih)

theorem tryCatchM_bind {α β : Type u} {x : PreSailM ue α} (hx : NoThrow x)
    (k : α → PreSailM ue β) (h : Sail.Error ue → PreSailM ue β) :
    instMonadExceptOfErrorPreSailM.tryCatch (FreeM.bind x k) h =
      FreeM.bind x (fun a => instMonadExceptOfErrorPreSailM.tryCatch (k a) h) := by
  induction hx with
  | pure a => rfl
  | ok op k' _ ih => exact congrArg (FreeM.impure _) (funext ih)
  | choice c k' _ ih => exact congrArg (FreeM.impure _) (funext ih)

theorem sailTryCatch_bind {α β : Type u} {x : PreSailM ue α} (hx : NoThrow x)
    (k : α → PreSailM ue β) (h : ue → PreSailM ue β) :
    sailTryCatch (FreeM.bind x k) h = FreeM.bind x (fun a => sailTryCatch (k a) h) := by
  induction hx with
  | pure a => rfl
  | ok op k' _ ih => exact congrArg (FreeM.impure _) (funext ih)
  | choice c k' _ ih => exact congrArg (FreeM.impure _) (funext ih)

end Generic

/-! The register accesses at a symbolic index never fail. -/

theorem noThrow_rX_bits (r : regidx) : NoThrow (rX_bits r) := by
  obtain ⟨i⟩ := r
  simp only [rX_bits, rX]
  refine NoThrow.bind ?_ fun _ => .pure _
  split <;> first | exact .pure _ | exact NoThrow.readReg _

theorem noThrow_wX_bits (r : regidx) (v : BitVec 64) : NoThrow (wX_bits r v) := by
  obtain ⟨i⟩ := r
  simp only [wX_bits, wX]
  refine NoThrow.bind ?_ fun _ => ?_
  · split <;> first | exact .pure _ | exact NoThrow.writeReg _ _
  · split <;> exact .pure _

theorem noThrow_rF_bits (r : fregidx) : NoThrow (rF_bits r) := by
  obtain ⟨i⟩ := r
  simp only [rF_bits, rF]
  have hF : hartSupports .Ext_F = true := by decide +kernel
  refine NoThrow.bind ?_ fun _ => NoThrow.bind ?_ fun _ => .pure _
  · simp only [LeanRV64D.sail_assert, Sail.ArchSem.PreSail.sail_assert, hF]; exact .pure _
  have hlt := i.isLt
  split <;> first | exact NoThrow.readReg _ | (exfalso; simp [BitVec.toNatInt] at *; omega)

end SafeJIT.Proc
