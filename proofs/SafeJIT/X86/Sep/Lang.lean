/-
The x86 process as an Iris language at instruction granularity.

`Lang` steps through the Sail model one event at a time.  For program proofs
we use a coarser language whose steps are whole cycles (instructions) and
whole syscalls:

* an expression is the Sail register file `f` (or the exit code);
* the state is the memory and the kernel state (`AMem`, as on RV64);
* a cycle steps to the outcome of *some* execution of `cycle`, provided RIP is
  not at a `syscall` and *every* execution succeeds (`wpS`).  If some
  execution fails (an exception, an unmapped access, …) the configuration has
  no step, i.e. it is stuck.

`safeN_of_safeFrom` turns "every reachable configuration is not stuck" (the
conclusion of Iris adequacy) into `SafeN`.
-/
import SafeJIT.X86.Logic

namespace SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Byte Mem OS SysOutcome)
open SafeJIT.X86
open Iris.ProgramLogic Iris.ProgramLogic.Language.Notation

/-- The state of the language: memory and kernel state. -/
structure AMem where
  mem : Mem
  os : OS

/-- The process: its registers, or its exit code. -/
inductive AExpr where
  | run (f : Regs)
  | exited (c : Byte)

/-- The process state of registers `f` in `m`. -/
abbrev st (f : Regs) (m : AMem) : PState := ⟨f, m.mem, m.os⟩

/-- Some execution of `m` from `σ` ends in `Q`. -/
def Runs {X : Type} : PState → SailM X → (X → PState → Prop) → Prop
  | σ, .pure x, Q => Q x σ
  | _, .impure (.error _) _, _ => False
  | σ, .impure (.ok o) k, Q => ∃ v σ', evStep o σ v σ' ∧ Runs σ' (k v) Q

theorem Runs.mono {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q Q' : X → PState → Prop), (∀ x σ', Q x σ' → Q' x σ') →
      Runs σ m Q → Runs σ m Q' := by
  induction m with
  | pure x => intro σ Q Q' hQ h; exact hQ _ _ h
  | impure call k ih =>
    intro σ Q Q' hQ h
    cases call with
    | error e => exact h
    | ok o =>
      obtain ⟨v, σ', hs, hr⟩ := h
      exact ⟨v, σ', hs, ih v σ' Q Q' hQ hr⟩

/-- A successful run exists. -/
theorem wpS_runs {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q : X → PState → Prop), wpS σ m Q → Runs σ m Q := by
  induction m with
  | pure x => intro σ Q h; exact h
  | impure call k ih =>
    intro σ Q h
    cases call with
    | error e => exact h
    | ok o =>
      obtain ⟨⟨v, σ', hs⟩, hk⟩ := h
      exact ⟨v, σ', hs, ih v σ' Q (hk v σ' hs)⟩

/-- Every run satisfies the postcondition of a `wpS`. -/
theorem wpS_runs_and {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q R : X → PState → Prop), wpS σ m Q → Runs σ m R →
      Runs σ m (fun x σ' => Q x σ' ∧ R x σ') := by
  induction m with
  | pure x => intro σ Q R h hr; exact ⟨h, hr⟩
  | impure call k ih =>
    intro σ Q R h hr
    cases call with
    | error e => exact hr
    | ok o =>
      obtain ⟨v, σ', hs, hr⟩ := hr
      exact ⟨v, σ', hs, ih v σ' Q R (h.2 v σ' hs) hr⟩

/-- If every execution succeeds, and every run's outcome satisfies `Q`, so
does every execution's. -/
theorem wpS_of_runs {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q : X → PState → Prop), wpS σ m (fun _ _ => True) →
      (∀ x σ', Runs σ m (fun x' σ'' => x' = x ∧ σ'' = σ') → Q x σ') → wpS σ m Q := by
  induction m with
  | pure x => intro σ Q _ h; exact h x σ ⟨rfl, rfl⟩
  | impure call k ih =>
    intro σ Q hw h
    cases call with
    | error e => exact hw
    | ok o =>
      exact ⟨hw.1, fun v σ' hs => ih v σ' Q (hw.2 v σ' hs) fun x σ'' hr => h x σ'' ⟨v, σ', hs, hr⟩⟩

/-- One cycle (instruction) or syscall. -/
inductive AStep : AExpr → AMem → AExpr → AMem → Prop where
  | cycle {f : Regs} {m : AMem} (f' : Regs) (m' : AMem) :
      ¬ atSyscall (st f m) → wpS (st f m) cycle (fun _ _ => True) →
      Runs (st f m) cycle (fun _ σ' => σ' = st f' m') →
      AStep (.run f) m (.run f') m'
  | sysRet {f : Regs} {m : AMem} (r rcx r11 : BitVec 64) (μ : Mem) (os : OS) :
      atSyscall (st f m) → f .TF = 0 →
      sysStep (f.gpr 0) (sysArg f) m.mem m.os (.ret r μ os) →
      AStep (.run f) m (.run ((f.set .GPR (sysRetGprs f r rcx r11)).set .RIP (f .RIP + 2))) ⟨μ, os⟩
  | sysExit {f : Regs} {m : AMem} (c : Byte) :
      atSyscall (st f m) → f .TF = 0 →
      sysStep (f.gpr 0) (sysArg f) m.mem m.os (.exit c) →
      AStep (.run f) m (.exited c) m

instance : PrimStep AExpr AMem (List Empty) where
  primStep | (e, m), obs, (e', m', efs) => obs = [] ∧ efs = [] ∧ AStep e m e' m'

instance : ToVal AExpr Byte where
  toVal | .exited c => some c | .run _ => none
  ofVal c := .exited c
  coe_of_toVal_eq_some {e v} h := by cases e <;> simp_all
  toVal_coe _ := rfl

instance : Language AExpr AMem Empty Byte where
  val_stuck {e σ obs e' σ' efs} h := by
    cases e with
    | run m => rfl
    | exited c => cases h.2.2

/-- The configuration of a process state. -/
def conf (σ : PState) : AExpr × AMem := (.run σ.regs, ⟨σ.mem, σ.os⟩)

/-- Every configuration reachable from `c` is not stuck. -/
def SafeFrom (c : AExpr × AMem) : Prop :=
  ∀ t σ, ([c.1], c.2) -·->ₜₚ* (t, σ) → ∀ e ∈ t, PrimStep.NotStuck (e, σ)

theorem SafeFrom.step {e e' : AExpr} {m m' : AMem} (h : SafeFrom (e, m)) (hs : AStep e m e' m') :
    SafeFrom (e', m') := by
  intro t σ hr
  have hp : (e, m) -<([] : List Empty)>-> (e', m', []) := ⟨rfl, rfl, hs⟩
  have h1 := Language.Step.atomic hp [] []
  simp only [List.nil_append, List.append_nil] at h1
  exact h t σ (.head ⟨[], h1⟩ hr)

theorem SafeFrom.notStuck {c : AExpr × AMem} (h : SafeFrom c) : PrimStep.NotStuck c :=
  h [c.1] c.2 .refl c.1 (by simp)

/-- A syscall: the process steps by `StepOK` as the configuration does. -/
theorem stepOK_sys {n : Nat} (σ : PState) (hs : SafeFrom (conf σ)) (ha : atSyscall σ)
    (htf : σ.regs .TF = 0) (o : SysOutcome) (ho : sysStep (σ.regs.gpr 0) (sysArg σ.regs) σ.mem σ.os o)
    (ih : ∀ σ', SafeFrom (conf σ') → SafeN n σ') : StepOK (SafeN n) σ := by
  refine .inl ⟨ha, ?_, ?_⟩
  · cases o with
    | exit c => exact ⟨_, _, htf, .exit c, ho, rfl, rfl⟩
    | ret v μ os => exact ⟨_, _, htf, .ret v μ os, ho, rfl, 0, 0, rfl⟩
  · rintro e' σ' ⟨-, o', ho', he⟩ hl
    cases o' with
    | exit c => exact absurd (he.1.symm.trans hl) (by simp [Loop])
    | ret r μ' os' =>
      obtain ⟨-, rcx, r11, rfl⟩ := he
      exact ih _ (hs.step (AStep.sysRet r rcx r11 μ' os' ha htf ho'))

/-- **Adequacy of the instruction-level language**: safety of the configuration
gives `SafeN` of the process. -/
theorem safeN_of_safeFrom : ∀ n (σ : PState), SafeFrom (conf σ) → SafeN n σ
  | 0, _, _ => trivial
  | n + 1, σ, hs => by
    rcases hs.notStuck with hv | ⟨obs, e', m', efs, -, -, hst⟩
    · simp [ToVal.toVal, conf] at hv
    cases hst with
    | cycle f' m' hns hw _ =>
      refine .inr ⟨hns, wpS_of_runs _ _ _ hw fun _ σ' hr => ?_⟩
      refine safeN_of_safeFrom n σ' ?_
      exact hs.step (AStep.cycle σ'.regs ⟨σ'.mem, σ'.os⟩ hns hw
        (Runs.mono _ _ _ _ (fun _ _ h => h.2) hr))
    | sysRet r rcx r11 μ os ha htf hsys =>
      exact stepOK_sys σ hs ha htf _ hsys fun σ' hs' => safeN_of_safeFrom n σ' hs'
    | sysExit c ha htf hsys =>
      exact stepOK_sys σ hs ha htf _ hsys fun σ' hs' => safeN_of_safeFrom n σ' hs'

end SafeJIT.X86.Sep
