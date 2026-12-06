/-
Port of `SafeJIT/RV/Proc/Step.lean` to the x86 model.
From walks to the executor: a `TFin` fact for every oracle, together with a memory
that serves the recorded trace, gives the weakest precondition of `cycle`.
-/
import SafeJIT.X86.TFin

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86
open SafeJIT.Proc (Addr Mem)

/-- **Walk adequacy for one cycle.** If for every oracle the walk of `cycle` over
`σ.regs` (memory answers `ans`) ends in a file and trace satisfying `P`, and every
such outcome is served by `σ.mem` into a state satisfying `Q`, then `Q` holds after
every execution of `cycle` from `σ`. -/
theorem wpS_cycle_of_tfin {σ : PState} {ans : List Ans} {P : Regs → List MemEv → Prop}
    {Q : Unit → PState → Prop}
    (h : ∀ orc, TFin (fun _ f' _ evs => P f' evs) orc ans σ.regs cycle)
    (hQ : ∀ f' evs, P f' evs → ∃ μ', Serves σ.mem evs μ' ∧ Q () ⟨f', μ', σ.os⟩) :
    wpS σ cycle Q := by
  apply wpS_of_pexec
  intro orc
  obtain ⟨⟨⟩, f', orc', evs, hx, hp⟩ := h orc
  obtain ⟨μ', hs, hq⟩ := hQ f' evs hp
  exact ⟨(), ⟨f', μ', σ.os⟩, orc', pexec_of_texec _ _ _ _ _ _ _ _ _ _ _ hx hs, hq⟩

@[simp] theorem serves_nil (μ μ' : Mem) : Serves μ [] μ' ↔ μ' = μ := Iff.rfl

@[simp] theorem serves_read (μ μ' : Mem) (ak : AK) (pa : Addr) (n : Nat) (w : BitVec (8 * n))
    (evs : List MemEv) :
    Serves μ (.read ak pa n w :: evs) μ' ↔
      μ.load pa n = some w ∧ accessOk μ ak pa n ∧ Serves μ evs μ' := Iff.rfl

@[simp] theorem serves_write (μ μ' : Mem) (pa : Addr) (n : Nat) (w : BitVec (8 * n))
    (evs : List MemEv) :
    Serves μ (.write pa n w :: evs) μ' ↔
      μ.readable pa n ∧ μ.writable pa n ∧ Serves (μ.store pa n w) evs μ' := Iff.rfl

theorem accessOk_ifetch (μ : Mem) (l : Bool) (a : Addr) (n : Nat) :
    accessOk μ { access_type := .AT_ifetch, locked := l } a n ↔ μ.executable a n := by
  simp [accessOk, akIfetch]

end SafeJIT.X86
