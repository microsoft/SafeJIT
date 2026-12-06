/-
Port of `SafeJIT/RV/Proc/TFin.lean` to the x86 model.
`TFin`: "this walk of `texec` succeeds, into `Q`", and one lemma per monad
constructor.  The `twalk` tactic (`SafeJIT/X86/TWalkTac.lean`) proves `TFin` goals by
applying these lemmas one event at a time.
-/
import SafeJIT.X86.Walk

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86

/-- Running `m` over `f` (oracle `orc`, memory answers `ans`) succeeds with a
result satisfying `Q`.  An inductive, so lemmas apply by constructor shape. -/
inductive TFin {X : Type} (Q : X → Regs → Orc → List MemEv → Prop)
    (orc : Orc) (ans : List Ans) (f : Regs) (m : SailM X) : Prop
  | intro (x : X) (f' : Regs) (orc' : Orc) (evs : List MemEv)
      (h : texec orc ans f m = some (x, f', orc', evs)) (hq : Q x f' orc' evs)

section
variable {X Y : Type} {Q : X → Regs → Orc → List MemEv → Prop} {orc : Orc} {ans : List Ans}
  {f : Regs}

theorem tfin_pure (x : X) (h : Q x f orc []) : TFin Q orc ans f (FreeM.pure x) :=
  ⟨x, f, orc, [], rfl, h⟩

theorem tfin_regRead (r : Register) (a : Option Unit) (k : RegisterType r → SailM X)
    (v : RegisterType r) (hv : f r = v) (h : TFin Q orc ans f (k v)) :
    TFin Q orc ans f (FreeM.impure (.inl (.ok (.regRead r a))) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by show texec orc ans f (k (f r)) = _; rw [hv]; exact h1, h2⟩

theorem tfin_regWrite (r : Register) (a : Option Unit) (v : RegisterType r) (k : Unit → SailM X)
    (hok : regWriteOk r v = true) (h : TFin Q orc ans (f.set r v) (k ())) :
    TFin Q orc ans f (FreeM.impure (.inl (.ok (.regWrite r a v))) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by simp only [texec, hok, if_true]; exact h1, h2⟩

theorem tfin_memRead (req : MemRequest)
    (k : Effect.ret (.inl (.ok (.memRead req)) : Eff) → SailM X) (w : BitVec (8 * req.size))
    (h : TFin (fun x f' o evs => Q x f' o (.read req.accessKind req.pa req.size w :: evs)) orc ans f
      (k (.ok (w, 0)))) :
    TFin Q orc (⟨req.size, w⟩ :: ans) f (FreeM.impure (.inl (.ok (.memRead req))) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', _, by rw [texec_memRead]; simp only [dite_true, h1, Option.map_some], h2⟩

theorem tfin_memWrite (req : MemRequest) (w : BitVec (8 * req.size)) (t : BitVec req.numTag)
    (k : Effect.ret (.inl (.ok (.memWrite req w t)) : Eff) → SailM X)
    (h : TFin (fun x f' o evs => Q x f' o (.write req.pa req.size w :: evs)) orc ans f
      (k (.ok ()))) :
    TFin Q orc ans f (FreeM.impure (.inl (.ok (.memWrite req w t))) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  refine ⟨x, f', orc', _, ?_, h2⟩
  rw [texec_memWrite, h1]; rfl

theorem tfin_choose (m : Nat) (k : Fin (m + 1) → SailM X)
    (h : TFin Q orc.tail ans f (k (orc 0 m))) :
    TFin Q orc ans f (FreeM.impure (.inr (m + 1)) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, by rw [texec_choose]; exact h1, h2⟩

/-- The silent events (`barrier`, `cacheOp`, …, `printMessage`). -/
theorem tfin_silent (o : InstructionEffect) (k : _ → SailM X) (u : _)
    (hstep : ∀ m, texec orc ans f (FreeM.impure (.inl (.ok o)) k) = m ↔ texec orc ans f (k u) = m)
    (h : TFin Q orc ans f (k u)) : TFin Q orc ans f (FreeM.impure (.inl (.ok o)) k) := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, (hstep _).2 h1, h2⟩

theorem bind_assoc_freeM {Z : Type} (m : SailM X) (g : X → SailM Y) (h : Y → SailM Z) :
    FreeM.bind (FreeM.bind m g) h = FreeM.bind m (fun x => FreeM.bind (g x) h) := by
  induction m with
  | pure x => rfl
  | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)

theorem tfin_assoc {Z : Type} {Q : Z → Regs → Orc → List MemEv → Prop} (m : SailM X)
    (g : X → SailM Y) (h : Y → SailM Z)
    (hf : TFin Q orc ans f (FreeM.bind m (fun x => FreeM.bind (g x) h))) :
    TFin Q orc ans f (FreeM.bind (FreeM.bind m g) h) := by
  rw [bind_assoc_freeM]; exact hf

theorem tfin_congr {m m' : SailM X} (e : m = m') (h : TFin Q orc ans f m') : TFin Q orc ans f m :=
  e ▸ h

theorem TFin.mono {Q Q' : X → Regs → Orc → List MemEv → Prop} {m : SailM X}
    (h : TFin Q orc ans f m) (hQ : ∀ x f' o evs, Q x f' o evs → Q' x f' o evs) :
    TFin Q' orc ans f m := by
  obtain ⟨x, f', orc', evs, h1, h2⟩ := h
  exact ⟨x, f', orc', evs, h1, hQ _ _ _ _ h2⟩

end

end SafeJIT.X86
