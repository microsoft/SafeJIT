/-
Framing for function specs: which bytes a call may change (`Frame`), that
protections survive (`KeepPerm`), and tactics for the memory side conditions
of symbolic execution (`rw_pre`, `mem_simp`).
-/
import JuicySteak.Prog.LibcSys

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- The read-write image segment `[dataLo, dataLo + dataLen)`: data, bss and the
static stack `[stackLo, stackTop)`. -/
def dataLo : Addr := &op_names#64
def dataLen : Nat := 0x401dec0
def stackLo : Addr := &__libc_stack#64

/-- The caller-saved registers `t0-t2`, `a0-a7`, `t3-t6`. -/
def callerSaved : List Nat := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

theorem RW.access {μ : Mem} {a b : Addr} {L m : Nat} (h : RW μ a L)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + m ≤ a.toNat + L) (hm : 0 < m ∧ m < 2 ^ 64)
    (hal : b % BitVec.ofNat 64 m = 0) :
    DataAddr b m ∧ μ.readable b m ∧ μ.writable b m :=
  RW.dataAddr (a := b) (n := m) ⟨by unfold DataRange; rcases h.1 with h | h <;> omega,
    can_in h.2.1 h1 h2, can_in h.2.2 h1 h2⟩ hm.1 hm.2 hal

/-- `bv_omega`, first turning alignment facts `a % b = 0` into `Nat` ones. -/
macro "bvo" : tactic => `(tactic| first
  | bv_omega
  | ((try simp only [JuicySteak.Proc.bv_umod_eq_zero, JuicySteak.Proc.bv_umod_eq_zero', BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod] at *); bv_omega))

theorem load_store_eq {μ : Mem} {a b : Addr} {n : Nat} (w : BitVec (8 * n)) (hab : a = b)
    (hr : μ.readable b n) : (μ.store b n w).load a n = some w := by
  subst hab; exact load_store_same w ⟨hr.1, fun i hi => let ⟨c, hc, _⟩ := hr.2 i hi; ⟨c, hc, rfl⟩⟩

theorem load_mapZero_free {μ : Mem} {a b : Addr} {m L : Nat} {p : Perm} (hf : μ.free b L)
    (hr : μ.readable a m) : (μ.mapZero b L p).load a m = μ.load a m := by
  obtain ⟨v, hv⟩ := load_isSome hr
  rw [hv]
  refine load_congr (fun i hi => ?_) |>.symm.trans hv
  obtain ⟨c, hc, -⟩ := hr.2 i hi
  rw [hc, mapZero_apply_of_some hf hc]

/-- Prove `μ'.can p b m` from `h : RW μ a L` covering `[b, b+m)`, where `μ'` is `μ`
after stores and fresh mappings (with their `free` facts in context). -/
syntax "can_tac " term : tactic
macro_rules
  | `(tactic| can_tac $h) => `(tactic| first
    | (apply can_in ($h).2.1 <;> bvo)
    | (apply can_in ($h).2.2 <;> bvo)
    | (rw [Mem.can_store_iff]; can_tac $h)
    | (refine Mem.can_mapZero ?_ ?_; (· assumption); can_tac $h))

/-- `can_tac` with the first applicable of several `RW` facts. -/
syntax "can_any " term,+ : tactic
macro_rules
  | `(tactic| can_any $h) => `(tactic|
    with_unfolding_all ((try simp only [Mem.readable, Mem.writable]); can_tac $h))
  | `(tactic| can_any $h, $hs,*) => `(tactic| first | can_any $h | can_any $hs,*)

/-- Evaluate a return address read back from the register file. -/
macro "pc_simp" : tactic => `(tactic| (
  simp (disch := decide) only [updX_same]; simp only [BitVec.reduceAnd, BitVec.reduceNot]))

/-- Evaluate loads through stores and fresh mappings; the `RW` facts `hs` cover the
stored ranges. -/
macro "mem_simp " hs:term,+ : tactic => `(tactic|
  simp (disch := first | bvo | assumption | can_any $hs,*)
    only [Mem.load_store_disjoint, load_store_eq, load_mapZero_free, Option.getD_some])

/-- Close the precondition of a load or store inside the `RW` range `h`
(possibly after stores and fresh mappings, which keep protections). -/
syntax "rw_pre1 " term : tactic
macro_rules
  | `(tactic| rw_pre1 $h) => `(tactic| focus (
    first
    | refine ⟨(RW.access $h ?_ ?_ (by decide) ?_).1, load_isSome (q := Perm.r) ?_, ?_⟩
    | refine ⟨(RW.access $h ?_ ?_ (by decide) ?_).1, ?_, ?_⟩
    all_goals first | bvo | can_any $h))

/-- `rw_pre1` with the first applicable of several `RW` facts. -/
syntax "rw_pre " term,+ : tactic
macro_rules
  | `(tactic| rw_pre $h) => `(tactic| rw_pre1 $h)
  | `(tactic| rw_pre $h, $hs,*) => `(tactic| first | rw_pre1 $h | rw_pre $hs,*)

/-- A step followed by closing load/store preconditions with the `RW` facts `hs`. -/
macro "wps " hs:term,+ : tactic => `(tactic| (wp_step; all_goals try rw_pre $hs,*))

/-- After a call that clobbers `rs`, the register file as updates of the old one. -/
theorem clobbers_eq {x x' : Nat → BitVec 64} {rs : List Nat} (h : Clobbers x x' rs) (h0 : 0 ∉ rs) :
    x' = rs.foldl (fun y j => updX y j (x' j)) x := by
  have key : ∀ (l : List Nat) (y : Nat → BitVec 64) i, 0 ∉ l →
      l.foldl (fun y j => updX y j (x' j)) y i = if i ∈ l then x' i else y i := by
    intro l; induction l with
    | nil => intro y i _; simp
    | cons j l ih =>
      intro y i hl
      simp only [List.mem_cons, not_or] at hl
      simp only [List.foldl, ih _ _ hl.2, List.mem_cons]
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hj : i = j
        · subst hj; simp [updX, Ne.symm hl.1]
        · simp [hi, hj, updX]
  funext i
  rw [key _ _ _ h0]
  split
  · rfl
  · exact h i ‹_›

/-- `μ'` agrees with `μ` on every mapped byte outside the footprint `S`. -/
def Frame (μ μ' : Mem) (S : Addr → Prop) : Prop := ∀ a c, μ a = some c → ¬ S a → μ' a = some c

theorem Frame.refl (μ : Mem) (S : Addr → Prop) : Frame μ μ S := fun _ _ h _ => h

theorem Frame.trans {μ₁ μ₂ μ₃ : Mem} {S : Addr → Prop} (h₁ : Frame μ₁ μ₂ S) (h₂ : Frame μ₂ μ₃ S) :
    Frame μ₁ μ₃ S := fun a c h hS => h₂ a c (h₁ a c h hS) hS

theorem Frame.mono {μ μ' : Mem} {S T : Addr → Prop} (h : Frame μ μ' S) (hST : ∀ a, S a → T a) :
    Frame μ μ' T := fun a c h' hT => h a c h' fun hS => hT (hST a hS)

theorem frame_store {μ : Mem} {S : Addr → Prop} (b : Addr) (m : Nat) (w : BitVec (8 * m))
    (h : ∀ a, inRange b m a = true → S a) : Frame μ (μ.store b m w) S := by
  intro a c hc hS
  have : inRange b m a = false := by
    cases hr : inRange b m a
    · rfl
    · exact absurd (h a hr) hS
  simp [store, this, hc]

theorem frame_mapZero {μ : Mem} {S : Addr → Prop} {b : Addr} {m : Nat} (p : Perm) (hf : μ.free b m) :
    Frame μ (μ.mapZero b m p) S := fun _ _ hc _ => mapZero_apply_of_some hf hc

theorem Segment.loaded_frame {s : Segment} {μ μ' : Mem} {S : Addr → Prop} (h : s.loaded μ)
    (hf : Frame μ μ' S) (hS : ∀ i < s.memsz, ¬ S (s.vaddr + BitVec.ofNat 64 i)) : s.loaded μ' :=
  fun i hi => hf _ _ (h i hi) (hS i hi)

/-- `a ∈ [b, b+n)`, as numbers. -/
def InR (b : Addr) (n : Nat) (a : Addr) : Prop := b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n

theorem inRange_InR {b a : Addr} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (h : inRange b n a = true) :
    InR b n a := by
  simp only [inRange, decide_eq_true_eq] at h
  unfold InR; bv_omega

theorem Frame.of_unmapped {μ μ' : Mem} {S : Addr → Prop} (h : Frame μ μ' fun a => S a ∨ μ a = none) :
    Frame μ μ' S := fun a c hc hS => h a c hc fun h' => h'.elim hS (by simp [hc])

theorem store_eq_none {μ : Mem} {b a : Addr} {m : Nat} {w : BitVec (8 * m)} :
    μ.store b m w a = none ↔ μ a = none := by
  unfold store; split <;> simp

theorem load_some_mapped {μ : Mem} : ∀ {m : Nat} {a : Addr} {v : BitVec (8 * m)}, μ.load a m = some v →
    ∀ i < m, ∃ c, μ (a + BitVec.ofNat 64 i) = some c
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | m + 1, a, v, h, i, hi => by
    simp only [load] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      cases hr : μ.load (a + 1) m with
      | none => simp [show μ.load (a + 1#64) m = none from hr] at h
      | some r =>
        cases i with
        | zero => exact ⟨c, by simpa using hc⟩
        | succ i =>
          obtain ⟨c', hc'⟩ := load_some_mapped hr i (by omega)
          refine ⟨c', ?_⟩
          rw [show a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i by
            rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]]
          exact hc'

theorem Frame.load {μ μ' : Mem} {S : Addr → Prop} (hf : Frame μ μ' S) {a : Addr} {m : Nat}
    {v : BitVec (8 * m)} (h : μ.load a m = some v) (hS : ∀ i < m, ¬ S (a + BitVec.ofNat 64 i)) :
    μ'.load a m = some v := by
  rw [← h]; symm
  apply load_congr; intro i hi
  obtain ⟨c, hc⟩ := load_some_mapped h i hi
  rw [hc, hf _ _ hc (hS i hi)]

/-- Every mapped byte stays mapped with the same protection. -/
def KeepPerm (μ μ' : Mem) : Prop := ∀ a c, μ a = some c → ∃ c', μ' a = some c' ∧ c'.perm = c.perm

theorem KeepPerm.refl (μ : Mem) : KeepPerm μ μ := fun _ c h => ⟨c, h, rfl⟩

theorem KeepPerm.trans {μ₁ μ₂ μ₃ : Mem} (h₁ : KeepPerm μ₁ μ₂) (h₂ : KeepPerm μ₂ μ₃) : KeepPerm μ₁ μ₃ :=
  fun a c h => let ⟨c', h', hp⟩ := h₁ a c h; let ⟨c'', h'', hp'⟩ := h₂ a c' h'; ⟨c'', h'', hp'.trans hp⟩

theorem keepPerm_store (μ : Mem) (b : Addr) (m : Nat) (w : BitVec (8 * m)) : KeepPerm μ (μ.store b m w) := by
  intro a c h
  unfold store; split
  · exact ⟨{ c with val := w.extractLsb' (8 * (a - b).toNat) 8 }, by simp [h], rfl⟩
  · exact ⟨c, h, rfl⟩

theorem keepPerm_mapZero {μ : Mem} {b : Addr} {m : Nat} (p : Perm) (hf : μ.free b m) :
    KeepPerm μ (μ.mapZero b m p) := fun _ c h => ⟨c, mapZero_apply_of_some hf h, rfl⟩

theorem KeepPerm.can {μ μ' : Mem} (h : KeepPerm μ μ') {p : Perm → Bool} {a : Addr} {n : Nat}
    (hc : μ.can p a n) : μ'.can p a n := by
  refine ⟨hc.1, fun i hi => ?_⟩
  obtain ⟨c, hc, hp⟩ := hc.2 i hi
  obtain ⟨c', hc', hp'⟩ := h _ c hc
  exact ⟨c', hc', hp' ▸ hp⟩

theorem RW.keep {μ μ' : Mem} (h : KeepPerm μ μ') {a : Addr} {n : Nat} (hr : RW μ a n) : RW μ' a n :=
  ⟨hr.1, h.can hr.2.1, h.can hr.2.2⟩

theorem free_of_keep {μ μ' : Mem} (h : KeepPerm μ μ') {b : Addr} {m : Nat} (hf : μ'.free b m) :
    μ.free b m := by
  refine ⟨hf.1, fun i hi => ?_⟩
  cases hc : μ (b + BitVec.ofNat 64 i) with
  | none => rfl
  | some c => obtain ⟨c', h', -⟩ := h _ c hc; rw [hf.2 i hi] at h'; cases h'

/-- Prove `Frame` and `KeepPerm` goals for a memory built from `μ` by stores and fresh mappings. -/
macro "keep_perm" : tactic => `(tactic| repeat (first
  | assumption
  | exact KeepPerm.refl _
  | refine KeepPerm.trans ?_ (keepPerm_store _ _ _ _)
  | (refine KeepPerm.trans ?_ (keepPerm_mapZero _ ?_); rotate_left)))

/-- `Frame μ μ' (InR (sp - 48) 48)` for `μ'` built from `μ` by stores into the frame. -/
macro "stack_frame" : tactic => `(tactic| focus (
  repeat (first | exact Frame.refl _ _ | refine Frame.trans ?_ (frame_store _ _ _ ?_))
  all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)))

open Lean Meta Elab Tactic in
/-- `mem_let μ₁` names the memory of the `Wp` goal's state by a `let`. -/
elab "mem_let " x:ident : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let s ← whnfR t.appArg!
  unless s.isAppOfArity ``AState.mk 5 do throwError "mem_let: goal state is not a literal"
  let m ← Term.exprToSyntax (s.getArg! 3)
  evalTactic (← `(tactic| let $x := $m))

open Lean Meta Elab Tactic in
/-- Case split (as `hpc`, or the given name) on the condition of the `Wp` goal's branching pc. -/
elab "pc_cases" h:(ppSpace colGt ident)? : tactic => withMainContext do
  let h := h.getD (mkIdent `hpc)
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let s ← whnfR t.appArg!
  unless s.isAppOfArity ``AState.mk 5 do throwError "pc_cases: goal state is not a literal"
  let pc := s.getArg! 0
  unless pc.isAppOfArity ``ite 5 do throwError "pc_cases: pc is not an `if`"
  let c ← Term.exprToSyntax (pc.getArg! 1)
  evalTactic (← `(tactic| by_cases $h:ident : $c))
  let g1 :: g2 :: rest ← getGoals | throwError "pc_cases: by_cases failed"
  setGoals [g1]; evalTactic (← `(tactic| rw [if_pos $h:ident]))
  let g1s ← getGoals
  setGoals [g2]; evalTactic (← `(tactic| rw [if_neg $h:ident]))
  let g2s ← getGoals
  setGoals (g1s ++ g2s ++ rest)

/-- Evaluate `updX` register reads at concrete indices without simplifying the written values
(simp's BitVec simprocs on large constants can produce proofs the kernel cannot check). -/
macro "reg_simp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [updX, Nat.reduceEqDiff, ↓reduceIte, ne_eq, and_false, and_true, not_false_eq_true,
    Nat.succ_ne_zero, if_false] $[$loc]?)
/-- `reg_simp` then `exact h`. -/
macro "reg_eq " h:term : tactic => `(tactic| (reg_simp; exact $h))

end JuicySteak.Image
