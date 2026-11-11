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
import JuicySteakX86.Exec

namespace JuicySteak.X86

open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanX86
open JuicySteak.Proc (Addr Byte Mem OS)

/-- One memory access of a walk. -/
inductive MemEv where
  | read (ak : AK) (pa : Addr) (n : Nat) (w : BitVec (8 * n))
  | write (pa : Addr) (n : Nat) (w : BitVec (8 * n))

/-- A supplied memory value. -/
abbrev Ans := (n : Nat) × BitVec (8 * n)

/-- Run `m` over the register file `f`, answering `choose` from `orc` and
memory reads from `ans` in order.  Returns the result, the final file, the
rest of the oracle, and the memory trace. -/
def texec {X : Type} : Orc → List Ans → Regs → SailM X → Option (X × Regs × Orc × List MemEv)
  | orc, _, f, .pure x => some (x, f, orc, [])
  | _, _, _, .impure (.error _) _ => none
  | orc, ans, f, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => texec orc ans f (k (f r))
    | .regWrite r v, k => if regWriteOk r v then texec orc ans (f.set r v) (k ()) else none
    | .memRead n _ req, k =>
        match ans with
        | ⟨m, w⟩ :: ans =>
            if h : m = n then
              (texec orc ans f (k (.Ok (h ▸ w, none)))).map fun r =>
                (r.1, r.2.1, r.2.2.1, .read req.access_kind req.pa n (h ▸ w) :: r.2.2.2)
            else none
        | [] => none
    | .memWrite n _ req, k =>
        match req.value with
        | some w => (texec orc ans f (k (.Ok (some true)))).map fun r =>
              (r.1, r.2.1, r.2.2.1, .write req.pa n w :: r.2.2.2)
        | none => none
    | .readRam .., _ => none
    | .writeRam .., _ => none
    | .barrier _, k => texec orc ans f (k ())
    | .cacheOp _, k => texec orc ans f (k ())
    | .tlbi _, k => texec orc ans f (k ())
    | .translationStart _, k => texec orc ans f (k ())
    | .translationEnd _, k => texec orc ans f (k ())
    | .takeException _, k => texec orc ans f (k ())
    | .returnException _, k => texec orc ans f (k ())
    | .cycleCount, k => texec orc ans f (k ())
    | .getCycleCount, k => texec orc ans f (k (0 : Nat))
    | .message _, k => texec orc ans f (k ())
    | .choose p, k => texec orc.tail ans f (k (orc 0 p))

theorem texec_memRead {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) {n vasize : Nat}
    (req : Mem_read_request n vasize Arch.pa Arch.translation Arch.arch_ak)
    (k : (Sail.ArchSem.Effect.ret (.ok (.memRead n vasize req) : Eff RegisterType exception)) →
      SailM X) :
    texec orc ans f (.impure (.ok (.memRead n vasize req)) k) =
      match ans with
      | ⟨m, w⟩ :: ans =>
          if h : m = n then
            (texec orc ans f (k (.Ok (h ▸ w, none)))).map fun r =>
              (r.1, r.2.1, r.2.2.1, .read req.access_kind req.pa n (h ▸ w) :: r.2.2.2)
          else none
      | [] => none := by delta texec; rfl

theorem texec_memWrite {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) {n vasize : Nat}
    (req : Mem_write_request n vasize Arch.pa Arch.translation Arch.arch_ak)
    (k : (Sail.ArchSem.Effect.ret (.ok (.memWrite n vasize req) : Eff RegisterType exception)) →
      SailM X) :
    texec orc ans f (.impure (.ok (.memWrite n vasize req)) k) =
      match req.value with
      | some w => (texec orc ans f (k (.Ok (some true)))).map fun r =>
            (r.1, r.2.1, r.2.2.1, MemEv.write req.pa n w :: r.2.2.2)
      | none => none := by delta texec; rfl

theorem texec_choose {X : Type} (orc : Orc) (ans : List Ans) (f : Regs) (p : Sail.Primitive)
    (k : p.reflect → SailM X) :
    texec orc ans f (.impure (.ok (.choose p)) k) = texec orc.tail ans f (k (orc 0 p)) := by
  delta texec; rfl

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
    cases call with
    | error e => simp [texec] at h
    | ok o =>
      cases o
      case regRead r => exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
      case regWrite r v =>
        simp only [texec] at h
        split at h
        · rename_i hr
          simp only [pexec, hr, if_true]
          exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
        · simp at h
      case memRead n vasize req =>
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
      case memWrite n vasize req =>
        simp only [texec] at h
        split at h
        · rename_i w hw
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨x₁, f₁, orc₁, evs₁⟩, h1, he⟩ := h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          obtain ⟨hr, hw', hs'⟩ := hs
          simp only [pexec, hw, hr, hw', and_self, if_true]
          exact ih _ _ _ _ _ _ _ _ _ _ _ h1 hs'
        · simp at h
      all_goals first
        | exact ih _ _ _ _ _ _ _ _ _ _ _ h hs
        | (simp [texec] at h; done)

end JuicySteak.X86
