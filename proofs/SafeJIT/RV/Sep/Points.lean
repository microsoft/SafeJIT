/-
Facts relating the owned map to RV64 memory (`MemOK`): loads, user and data
addresses, and stores.  `ptsN` itself is in `Sep/PtsN`.
-/
import SafeJIT.RV.Sep.Res
import SafeJIT.Sep.PtsN

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem HasN.load {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : n < 2 ^ 64) : μ.load a n = some w :=
  Mem.load_of_bytes w fun _ hi => ⟨_, hok.sub _ _ (hh.at hn hi), rfl⟩

theorem HasN.user {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : 0 < n) : UserAddr a :=
  hok.user _ _ (hh a (by simp [Mem.inRange, hn]))

theorem HasN.can {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (hh : HasN h a p n w) (hok : MemOK h μ) (hn : 0 < n) (hn8 : n ≤ 8) (q : Perm → Bool)
    (hq : q p = true) : μ.can q a n := by
  have hu := hh.user hok hn
  refine ⟨by have := hu.1; simp [Sys.userTop] at this; omega, fun i hi => ?_⟩
  exact ⟨_, hok.sub _ _ (hh.at (by omega) hi), hq⟩

/-- An aligned user address is a valid data address. -/
theorem dataAddr_of_user {a : Addr} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hal : a.toNat % n = 0) (hu : UserAddr a) : DataAddr a n := by
  obtain ⟨hlt, hcl⟩ := hu
  simp only [Sys.userTop, Mem.inClint, Mem.clintBase, Mem.clintSize] at hlt hcl
  simp only [DataAddr]
  rcases hn with rfl | rfl | rfl | rfl <;>
    refine ⟨by bv_omega, ?_⟩ <;>
    by_cases h : a.toNat < 0x2000000 <;>
      first | (left; constructor <;> bv_omega) | (right; constructor <;> bv_omega)

/-- The ownership update of a store, pointwise. -/
theorem memOK_store {h h' : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {n : Nat}
    {w w' : BitVec (8 * n)} (hok : MemOK h μ) (hh : HasN h a p n w)
    (hh' : ∀ x, get? h' x = if Mem.inRange a n x then
      some ⟨p, w'.extractLsb' (8 * (x - a).toNat) 8⟩ else get? h x) :
    MemOK h' (μ.store a n w') where
  sub x c hx := by
    rw [hh'] at hx
    simp only [Mem.store]
    split at hx
    · rename_i hr; rw [if_pos hr, hok.sub _ _ (hh x hr)]; simp at hx; simp [← hx]
    · rename_i hr; rw [if_neg hr]; exact hok.sub _ _ hx
  user x c hx := by
    rw [hh'] at hx
    split at hx
    · rename_i hr; exact hok.user _ _ (hh x hr)
    · exact hok.user _ _ hx

end SafeJIT.Sep
