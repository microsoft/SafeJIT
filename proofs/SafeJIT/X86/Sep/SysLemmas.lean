/-
Pure facts about owned byte ranges and x86's `MemOK`, used by the syscall rules
(`Sep/Sys`).  They mirror the RV64 ones in `SafeJIT.Sep.Sys`/`Points`, which are
stated for RV64's `MemOK`.
-/
import SafeJIT.X86.Sep.Rules
import SafeJIT.Sep.Model.Sys

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Byte Mem OS Cell Perm)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem HasB.loadList {h : MemF Cell} {μ : Mem} {p : Perm} (hok : MemOK h μ) :
    ∀ {bs : List Byte} {a : Addr}, HasB h a p bs → μ.loadList a bs.length = some bs
  | [], _, _ => rfl
  | b :: bs, a, hh => by
    have h0 := hok.sub _ _ (by simpa using hh 0 (by simp))
    have h1 : HasB h (a + 1) p bs := fun i hi => by
      have := hh (i + 1) (by simp; omega)
      rw [add_one_ofNat]; simpa using this
    simp only [List.length_cons, Mem.loadList, h0, HasB.loadList hok h1]
    rfl

theorem HasB.user {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) {i : Nat} (hi : i < bs.length) :
    UserAddr (a + BitVec.ofNat 64 i) := hok.user _ _ (hh i hi)

theorem HasB.can {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) (hlen : a.toNat + bs.length ≤ 2 ^ 64) (q : Perm → Bool)
    (hq : q p = true) : μ.can q a bs.length :=
  ⟨hlen, fun i hi => ⟨_, hok.sub _ _ (hh i hi), hq⟩⟩

theorem HasB.noWrap {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) : a.toNat + bs.length ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | h0
  · have := a.isLt; omega
  · have ha := HasB.user hh hok (i := 0) h0
    simp only [BitVec.add_zero, UserAddr, SafeJIT.Proc.Sys.userTop] at ha
    refine Classical.byContradiction fun hc => ?_
    have hi : 2 ^ 47 - a.toNat < bs.length := by omega
    have := HasB.user hh hok hi
    simp only [UserAddr, SafeJIT.Proc.Sys.userTop] at this
    have ht : (a + BitVec.ofNat 64 (2 ^ 47 - a.toNat)).toNat = 2 ^ 47 := by
      simp [BitVec.toNat_add]; omega
    omega

theorem HasB.below {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) : bs.length ≤ 2 ^ 47 := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | h0
  · omega
  · have ha := HasB.user hh hok (i := 0) h0
    simp only [BitVec.add_zero, UserAddr, SafeJIT.Proc.Sys.userTop] at ha
    refine Classical.byContradiction fun hc => ?_
    have hi : 2 ^ 47 - a.toNat < bs.length := by omega
    have := HasB.user hh hok hi
    simp only [UserAddr, SafeJIT.Proc.Sys.userTop] at this
    have ht : (a + BitVec.ofNat 64 (2 ^ 47 - a.toNat)).toNat = 2 ^ 47 := by
      simp [BitVec.toNat_add]; omega
    omega

theorem cstr_uniq {μ : Mem} : ∀ (s t : List Byte) (a : Addr), 0 ∉ s → 0 ∉ t →
    μ.loadList a (s.length + 1) = some (s ++ [0]) → μ.loadList a (t.length + 1) = some (t ++ [0]) →
    s = t
  | [], [], _, _, _, _, _ => rfl
  | [], b :: t, a, _, ht, h1, h2 => by
    obtain ⟨c, _, hc, -, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', -, he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp at he he'
    exact (ht (he'.1 ▸ he.1 ▸ List.mem_cons_self)).elim
  | b :: s, [], a, hs, _, h1, h2 => by
    obtain ⟨c, _, hc, -, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', -, he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp at he he'
    exact (hs (he.1 ▸ he'.1 ▸ List.mem_cons_self)).elim
  | b :: s, b' :: t, a, hs, ht, h1, h2 => by
    obtain ⟨c, _, hc, hr, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', hr', he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp only [List.cons_append, List.cons.injEq] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := he'
    rw [cstr_uniq s t (a + 1) (fun h => hs (.tail _ h)) (fun h => ht (.tail _ h))
      (by simpa using hr) (by simpa using hr')]

theorem HasB.cstring {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {s : List Byte}
    (hh : HasB h a p (s ++ [0])) (hok : MemOK h μ) (h0 : 0 ∉ s) (hp : p.r = true) :
    μ.cstring a s := by
  have hl := HasB.loadList hok hh
  have hc := HasB.can hh hok (HasB.noWrap hh hok) _ hp
  simp only [List.length_append, List.length_singleton] at hl hc
  exact ⟨hc, hl, h0⟩

/-- The ownership update of a `storeList` of a prefix `data` of an owned range. -/
theorem memOK_storeList {h h' : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs data : List Byte}
    (hok : MemOK h μ) (hh : HasB h a p bs) (hd : data.length ≤ bs.length)
    (hh' : ∀ x, get? h' x = if Mem.inRange a bs.length x then
      some ⟨p, (data ++ bs.drop data.length).getD (x - a).toNat 0⟩ else get? h x) :
    MemOK h' (μ.storeList a data) where
  sub x c hx := by
    rw [hh'] at hx
    simp only [Mem.storeList_apply]
    split at hx
    · rename_i hr
      obtain ⟨i, hi, rfl⟩ := (inRange_iff (by have := HasB.noWrap hh hok; omega)).1 hr
      have hs := Mem.sub_add_ofNat a (i := i) (by have := HasB.noWrap hh hok; omega)
      rw [hs] at hx
      rw [hok.sub _ _ (hh i hi)]
      simp only [Option.some.injEq] at hx; subst hx
      by_cases hd' : i < data.length
      · rw [if_pos (by simp [Mem.inRange, hs, hd'])]
        simp [hs, List.getD_eq_getElem?_getD, List.getElem?_append_left hd', List.getElem?_eq_getElem hd']
      · rw [if_neg (by simp [Mem.inRange, hs, hd'])]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hd'),
          Nat.add_sub_cancel' (Nat.le_of_not_lt hd'), List.getElem?_eq_getElem hi]
    · rename_i hr
      have hr' : ¬ Mem.inRange a data.length x = true := fun h => hr (by
        simp only [Mem.inRange, decide_eq_true_eq] at h ⊢; omega)
      rw [if_neg hr']; exact hok.sub _ _ hx
  user x c hx := by
    rw [hh'] at hx
    split at hx
    · rename_i hr
      obtain ⟨i, hi, rfl⟩ := (inRange_iff (by have := HasB.noWrap hh hok; omega)).1 hr
      exact HasB.user hh hok hi
    · exact hok.user _ _ hx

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

/-- A syscall that exits is `exit` or `exit_group`. -/
theorem sysStep_exit {nr : BitVec 64} {a : Nat → BitVec 64} {μ : Mem} {os : OS} {c : Byte}
    (h : sysStep nr a μ os (.exit c)) : nr.toNat = Sys.nr_exit_group ∨ nr.toNat = Sys.nr_exit := by
  unfold sysStep at h
  by_cases hx : nr.toNat = Sys.nr_exit_group ∨ nr.toNat = Sys.nr_exit
  · exact hx
  · rw [if_neg hx] at h
    repeat' split at h
    all_goals simp_all

end SafeJIT.X86.Sep
