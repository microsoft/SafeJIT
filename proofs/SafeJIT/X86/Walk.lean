/-
The trace walker (x86-64): `pexec` with memory taken out of the state.

`texec` runs a Sail computation over a register file only.  Memory reads are
answered from a list of supplied values, and every memory access is recorded
(address, size, kind, and the value read or written) instead of being checked
against a `Mem`.  Nothing it branches on comes from memory unless the caller
supplies it, so the kernel can evaluate a walk at symbolic addresses and
symbolic memory contents (`kernel_rfl`); only the values the model branches
on must be closed.

`pexec_of_texec` transfers a walk to the executor: if the memory serves the
recorded trace (`Serves`: every read finds the supplied value with the right
protection, every write lands on readable and writable memory), the executor
takes the same run, with the trace's writes applied.
-/
import SafeJIT.X86.Exec

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86
open SafeJIT.Proc (Addr Byte Mem OS)

/-- One memory access of a walk. -/
inductive MemEv where
  | read (ak : AK) (pa : Addr) (n : Nat) (w : BitVec (8 * n))
  | write (pa : Addr) (n : Nat) (w : BitVec (8 * n))

/-- A supplied memory value. -/
abbrev Ans := (n : Nat) × BitVec (8 * n)

/-- Run `m` over the register file `f`, answering choices from `orc` and
memory reads from `ans` in order.  Returns the result, the final file, the
rest of the oracle, and the memory trace. -/
def texec {X : Type} : Orc → List Ans → Regs → SailM X → Option (X × Regs × Orc × List MemEv)
  | orc, _, f, .pure x => some (x, f, orc, [])
  | _, _, _, .impure (.inl (.error _)) _ => none
  | orc, ans, f, .impure (.inr n) k =>
    if h : (show Nat from n) = 0 then none
    else texec orc.tail ans f (k ⟨(orc 0 ((show Nat from n) - 1)).val, by
      have := (orc 0 ((show Nat from n) - 1)).isLt; simp only at h this ⊢; omega⟩)
  | orc, ans, f, .impure (.inl (.ok o)) k =>
    match o, k with
    | .regRead r _, k => texec orc ans f (k (f r))
    | .regWrite r _ v, k => if regWriteOk r v then texec orc ans (f.set r v) (k ()) else none
    | .memRead req, k =>
        match ans with
        | ⟨m, w⟩ :: ans =>
            if h : m = req.size then
              (texec orc ans f (k (.ok (h ▸ w, 0)))).map fun r =>
                (r.1, r.2.1, r.2.2.1, .read req.accessKind req.pa req.size (h ▸ w) :: r.2.2.2)
            else none
        | [] => none
    | .memWrite req w _, k =>
        (texec orc ans f (k (.ok ()))).map fun r =>
          (r.1, r.2.1, r.2.2.1, .write req.pa req.size w :: r.2.2.2)
    | .memWriteAnnounce _, k => texec orc ans f (k ())
    | .barrier _, k => texec orc ans f (k ())
    | .cacheOp _, k => texec orc ans f (k ())
    | .tlbOp _, k => texec orc ans f (k ())
    | .translationStart _, k => texec orc ans f (k ())
    | .translationEnd _, k => texec orc ans f (k ())
    | .archException _, k => texec orc ans f (k ())
    | .returnException, k => texec orc ans f (k ())
    | .clockCycle, k => texec orc ans f (k ())
    | .getCycleCount, k => texec orc ans f (k (0 : Nat))
    | .printMessage _, k => texec orc ans f (k ())

theorem texec_memRead {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (req : MemRequest)
    (k : Effect.ret (.inl (.ok (.memRead req)) : Eff) → SailM X) :
    texec orc ans f (.impure (.inl (.ok (.memRead req))) k) =
      match ans with
      | ⟨m, w⟩ :: ans =>
          if h : m = req.size then
            (texec orc ans f (k (.ok (h ▸ w, 0)))).map fun r =>
              (r.1, r.2.1, r.2.2.1, .read req.accessKind req.pa req.size (h ▸ w) :: r.2.2.2)
          else none
      | [] => none := by delta texec; rfl

theorem texec_memWrite {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (req : MemRequest)
    (w : BitVec (8 * req.size)) (t : BitVec req.numTag)
    (k : Effect.ret (.inl (.ok (.memWrite req w t)) : Eff) → SailM X) :
    texec orc ans f (.impure (.inl (.ok (.memWrite req w t))) k) =
      (texec orc ans f (k (.ok ()))).map fun r =>
        (r.1, r.2.1, r.2.2.1, MemEv.write req.pa req.size w :: r.2.2.2) := by delta texec; rfl

theorem texec_choose {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (m : Nat)
    (k : Fin (m + 1) → SailM X) :
    texec orc ans f (.impure (.inr (m + 1)) k) = texec orc.tail ans f (k (orc 0 m)) := by
  simp only [texec]; rfl

/-- The memory `μ` serves the trace, ending in `μ'`. -/
def Serves : Mem → List MemEv → Mem → Prop
  | μ, [], μ' => μ' = μ
  | μ, .read ak pa n w :: evs, μ' =>
      μ.load pa n = some w ∧ accessOk μ ak pa n ∧ Serves μ evs μ'
  | μ, .write pa n w :: evs, μ' =>
      μ.readable pa n ∧ μ.writable pa n ∧ Serves (μ.store pa n w) evs μ'

/-- **Walker soundness.** -/
theorem pexec_of_texec {X : Type} (m : SailM X) :
    ∀ (orc : Orc) (ans : List Ans) (f : Regs) (μ : Mem) (os : OS) x f' orc' evs μ',
      texec orc ans f m = some (x, f', orc', evs) → Serves μ evs μ' →
      pexec orc ⟨f, μ, os⟩ m = some (x, ⟨f', μ', os⟩, orc') := by
  induction m with
  | pure x =>
    intro orc ans f μ os x' f' orc' evs μ' h hs
    simp only [texec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases hs; rfl
  | impure call k ih =>
    intro orc ans f μ os x' f' orc' evs μ' h hs
    rcases call with (e | o) | n
    · simp [texec] at h
    · cases o
      case regRead r a => exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
      case regWrite r a v =>
        simp only [texec] at h
        split at h
        · rename_i hr
          simp only [pexec, hr, if_true]
          exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
        · simp at h
      case memRead req =>
        rw [texec_memRead] at h
        split at h
        · rename_i m' w ans'
          split at h
          · rename_i hm
            subst hm
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨x₁, f₁, orc₁, evs₁⟩, h1, he⟩ := h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl, rfl⟩ := he
            obtain ⟨hl, hok, hs'⟩ := hs
            simp only [pexec, hl, hok, if_true]
            exact ih _ _ _ _ _ _ _ _ _ _ _ h1 hs'
          · simp at h
        · simp at h
      case memWrite req w t =>
        rw [texec_memWrite] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨x₁, f₁, orc₁, evs₁⟩, h1, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hr, hw', hs'⟩ := hs
        simp only [pexec, hr, hw', and_self, if_true]
        exact ih _ _ _ _ _ _ _ _ _ _ _ h1 hs'
      all_goals exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
    · by_cases hn : (show Nat from n) = 0
      · simp [texec, hn] at h
      · simp only [texec, hn, dite_false] at h
        simp only [pexec, hn, dite_false]
        exact ih _ _ _ _ _ _ _ _ _ _ _ h hs

end SafeJIT.X86
