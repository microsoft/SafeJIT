import SafeJIT.Holds
import SafeJIT.RV.Jit.Em

/-! The interface of `SafeJIT.Jit.Ops`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The resources of JIT code: frame access and type facts

Access to the VM frame (`vstk`, the free slots above it, the globals) through `jRes`, and how
the compiler's type facts (`tyOk`) follow the frame updates of the emitted code.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ofNat8_succ (n : Nat) : BitVec.ofNat 64 (8 * n) + 8 = BitVec.ofNat 64 (8 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP}

/-- Open the VM frame of `jResM`. -/
theorem jResM_frame {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ vstk ε.a (ls ++ st) ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
      (∀ ls' st', ⌜ls'.length + st'.length ≤ ε.N⌝ -∗ vstk ε.a (ls' ++ st') -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) -∗
        jResM ε Φ ls' st') := by
  unfold jResM
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  isplitl []; · ipureintro; exact h
  iframe Hv Hsl
  iintro %ls' %st' %h' Hv Hsl
  isplitl []; · ipureintro; exact h'
  iframe

/-- Pop the operand stack. -/
theorem jResM_pop {ls st : List (BitVec 64)} {v : BitVec 64} :
    jResM ε Φ ls (st ++ [v]) ⊢ jResM ε Φ ls st := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jResM_frame $$ R
  have tv : vstk ε.a (ls ++ (st ++ [v])) ⊢ vstk ε.a (ls ++ st ++ [v]) := by rw [List.append_assoc]
  ihave Hv := tv $$ Hv
  ihave ⟨Hv, Hp, -⟩ := vstk_pop (a := ε.a) (vs := ls ++ st) (v := v)
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  simp only [List.length_append, List.length_singleton] at hN
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length))) (ε.N - (ls.length + (st ++ [v]).length)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (ε.N - (ls.length + (st.length + 1))) := by
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    rw [BitVec.add_assoc, ofNat8_succ]
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls %st %(by omega) Hv
  rw [show ε.N - (ls.length + st.length) = (ε.N - (ls.length + (st.length + 1))) + 1 by omega]
  iapply slots_succ.2
  isplitl [Hp]; · iexists v; iexact Hp
  iexact Hsl

theorem jRes_unfold {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊣⊢ ∃ lm : List (BitVec 64), ⌜lm.length = ls.length ∧ ∀ j, NLREG ≤ j → lm[j]? = ls[j]?⌝ ∗
      jResM ε Φ lm st ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v) := by
  unfold jRes; exact .rfl

theorem jResM_len {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ jResM ε Φ ls st := by
  unfold jResM; iintro ⟨%h, H⟩; isplitl []; · ipureintro; exact h
  isplitl []; · ipureintro; exact h
  iexact H

theorem jRes_len {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ jRes ε Φ ls st := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave ⟨%h, R⟩ := jResM_len $$ R
  isplitl []; · ipureintro; omega
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl
/-- Open the globals of `jResM`. -/
theorem jResM_globals {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ globalsInv ∗ (globalsInv -∗ jResM ε Φ ls st) := by
  unfold jResM vmWorld
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG
  iintro HG
  isplitl []; · ipureintro; exact h
  iframe

/-- Open the globals of `jRes`. -/
theorem jRes_globals {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ globalsInv ∗ (globalsInv -∗ jRes ε Φ ls st) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave ⟨HG, R⟩ := jResM_globals $$ R
  iframe HG; iintro HG
  ihave R := R $$ HG
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

theorem getElem?_set_some {l : List (BitVec 64)} {k : Nat} {v w : BitVec 64} (h : (l.set k w)[k]? = some v) :
    v = w := by
  rcases Nat.lt_or_ge k l.length with h' | h'
  · rw [List.getElem?_set_self h'] at h; exact (Option.some.inj h).symm
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem frame_agree {lm ls st : List (BitVec 64)} (hl : lm.length = ls.length ∧ ∀ j, NLREG ≤ j → lm[j]? = ls[j]?)
    {j : Nat} (hj : NLREG ≤ j ∨ ls.length ≤ j) : (lm ++ st)[j]? = (ls ++ st)[j]? := by
  by_cases h : j < ls.length
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h]; exact hl.2 j (by omega)
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl.1]

/-- Read entry `j` of the frame (locals, then the operand stack). -/
theorem jResM_get {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jResM ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      □ valOk (ls ++ st)[j] ∗
      (ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] -∗ jResM ε Φ ls st) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jResM_frame $$ R
  ihave ⟨Hp, #Hok, Hv⟩ := vstk_read (ls ++ st) j h $$ Hv
  iframe Hp; isplitr; · iexact Hok
  iintro Hp
  ihave Hv := Hv $$ Hp
  iapply Hcl $$ %ls %st %hN Hv Hsl

/-- Read entry `j` of the frame (a memory local or the operand stack). -/
theorem jRes_get {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length)
    (hj : NLREG ≤ j ∨ ls.length ≤ j) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      □ valOk (ls ++ st)[j] ∗
      (ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] -∗ jRes ε Φ ls st) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  have h' : j < (lm ++ st).length := by simp at h ⊢; omega
  have e : (lm ++ st)[j] = (ls ++ st)[j] := by
    have := frame_agree (st := st) hl hj
    rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem h] at this; exact Option.some.inj this
  ihave ⟨Hp, #Hok, Hcl⟩ := jResM_get j h' $$ R
  rw [e]
  iframe Hp; isplitr; · iexact Hok
  iintro Hp
  ihave R := Hcl $$ Hp
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

/-- Write entry `j` of the frame. -/
theorem jResM_set {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jResM ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      (∀ w ls' st', ⌜ls' ++ st' = (ls ++ st).set j w ∧ ls'.length = ls.length⌝ -∗
        ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ jResM ε Φ ls' st') := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jResM_frame $$ R
  ihave ⟨Hp, -, Hv⟩ := vstk_get (ls ++ st) j ε.a h $$ Hv
  iframe Hp
  iintro %w %ls' %st' %he Hp #Hw
  ihave Hv := Hv $$ %w Hp Hw
  have hl : ls'.length + st'.length = ls.length + st.length := by
    have := congrArg List.length he.1; simp at this; omega
  have tv : vstk ε.a ((ls ++ st).set j w) ⊢ vstk ε.a (ls' ++ st') := by rw [he.1]
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) := by
    rw [hl]
  ihave Hv := tv $$ Hv
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls' %st' %(by omega) Hv Hsl

/-- Write entry `k` of the operand stack. -/
theorem jResM_setS {ls st : List (BitVec 64)} (k : Nat) (h : k < st.length) :
    jResM ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jResM ε Φ ls (st.set k w)) := by
  have h' : ls.length + k < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[ls.length + k] = st[k] := by
    rw [List.getElem_append_right (by omega)]; simp
  iintro R
  ihave ⟨Hp, Hcl⟩ := jResM_set (ls.length + k) h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %ls %(st.set k w) %⟨by rw [List.set_append_right _ _ (by omega)]; simp, rfl⟩ Hp Hw

/-- Write entry `k` of the operand stack. -/
theorem jRes_setS {ls st : List (BitVec 64)} (k : Nat) (h : k < st.length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st.set k w)) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  have t := jResM_setS (ε := ε) (Φ := Φ) (ls := lm) k h
  rw [hl.1] at t
  ihave ⟨Hp, Hcl⟩ := t $$ R
  iframe Hp
  iintro %w Hp #Hw
  ihave R := Hcl $$ %w Hp Hw
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

/-- Write local `j`. -/
theorem jResM_setL {ls st : List (BitVec 64)} (j : Nat) (h : j < ls.length) :
    jResM ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 ls[j] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jResM ε Φ (ls.set j w) st) := by
  have h' : j < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[j] = ls[j] := List.getElem_append_left h
  iintro R
  ihave ⟨Hp, Hcl⟩ := jResM_set j h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %(ls.set j w) %st %⟨by rw [List.set_append_left _ _ h], by simp⟩ Hp Hw

/-- Write the memory local `j`. -/
theorem jRes_setL {ls st : List (BitVec 64)} (j : Nat) (h : j < ls.length) (hj : NLREG ≤ j) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 ls[j] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ (ls.set j w) st) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  have h' : j < lm.length := by omega
  have e : lm[j] = ls[j] := by
    have := hl.2 j hj
    rw [List.getElem?_eq_getElem h', List.getElem?_eq_getElem h] at this; exact Option.some.inj this
  ihave ⟨Hp, Hcl⟩ := jResM_setL j h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  ihave R := Hcl $$ %w Hp Hw
  iexists lm.set j w; iframe R
  isplitr
  · ipureintro
    refine ⟨by simp [hl.1], fun k hk => ?_⟩
    rw [List.getElem?_set, List.getElem?_set, hl.1, hl.2 k hk]
  imodintro; iintro %k %v %hk
  by_cases e : k = j
  · subst e
    rw [getElem?_set_some hk]; iexact Hw
  · rw [List.getElem?_set_ne (Ne.symm e)] at hk
    iapply Hl $$ %k %v %hk

/-- Push onto the operand stack. -/
theorem jResM_push {ls st : List (BitVec 64)} (h : ls.length + st.length < ε.N) :
    jResM ε Φ ls st ⊢ (∃ w0 : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w0) ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jResM ε Φ ls (st ++ [w])) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jResM_frame $$ R
  rw [show ε.N - (ls.length + st.length) = (ε.N - (ls.length + st.length + 1)) + 1 by omega]
  ihave ⟨Hp, Hsl⟩ := slots_succ.1 $$ Hsl
  iframe Hp
  iintro %w Hp #Hw
  ihave Hv := vstk_push (a := ε.a) (vs := ls ++ st) (v := w)
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hp]
  · iframe; iexact Hw
  have tv : vstk ε.a (ls ++ st ++ [w]) ⊢ vstk ε.a (ls ++ (st ++ [w])) := by rw [List.append_assoc]
  have ts : slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8) (ε.N - (ls.length + st.length + 1)) ⊢
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [w]).length))) (ε.N - (ls.length + (st ++ [w]).length)) := by
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    rw [BitVec.add_assoc, ofNat8_succ]
  ihave Hv := tv $$ Hv
  ihave Hsl := ts $$ Hsl
  iapply Hcl $$ %ls %(st ++ [w]) %(by simp; omega) Hv Hsl

/-- Push onto the operand stack. -/
theorem jRes_push {ls st : List (BitVec 64)} (h : ls.length + st.length < ε.N) :
    jRes ε Φ ls st ⊢ (∃ w0 : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w0) ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st ++ [w])) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  have t := jResM_push (ε := ε) (Φ := Φ) (ls := lm) (st := st) (by omega)
  rw [hl.1] at t
  ihave ⟨Hp, Hcl⟩ := t $$ R
  iframe Hp
  iintro %w Hp #Hw
  ihave R := Hcl $$ %w Hp Hw
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

/-- Pop the operand stack. -/
theorem jRes_pop {ls st : List (BitVec 64)} {v : BitVec 64} :
    jRes ε Φ ls (st ++ [v]) ⊢ jRes ε Φ ls st := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave R := jResM_pop $$ R
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

/-! ## Type facts -/

/-- The locals are valid values. -/
theorem jRes_valL {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ jRes ε Φ ls st ∗ □ (∀ (j : Nat) (v : BitVec 64), ⌜ls[j]? = some v⌝ → valOk v) := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  isplitl [R]
  · iexists lm; iframe R; isplitr; · ipureintro; exact hl
    iexact Hl
  iexact Hl

/-- Write the register local `u`: the frame in memory does not change. -/
theorem jRes_setR {ls st : List (BitVec 64)} {u : Nat} (hu : u < NLREG) (w : BitVec 64) :
    jRes ε Φ ls st ∗ □ valOk w ⊢ jRes ε Φ (ls.set u w) st := by
  unfold jRes
  iintro ⟨⟨%lm, %hl, R, #Hl⟩, #Hw⟩
  iexists lm; iframe R
  isplitr
  · ipureintro
    refine ⟨by simp [hl.1], fun k hk => ?_⟩
    rw [List.getElem?_set_ne (by omega), hl.2 k hk]
  imodintro; iintro %k %v %hk
  by_cases e : k = u
  · subst e
    rw [getElem?_set_some hk]; iexact Hw
  · rw [List.getElem?_set_ne (Ne.symm e)] at hk
    iapply Hl $$ %k %v %hk

/-- Write entry `j` of the frame (a memory local or the operand stack). -/
theorem jRes_set {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length)
    (hj : NLREG ≤ j ∨ ls.length ≤ j) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      (∀ w ls' st', ⌜ls' ++ st' = (ls ++ st).set j w ∧ ls'.length = ls.length⌝ -∗
        ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ jRes ε Φ ls' st') := by
  by_cases hl : j < ls.length
  · have e : (ls ++ st)[j] = ls[j] := List.getElem_append_left hl
    rw [e]
    iintro R
    ihave ⟨Hp, Hcl⟩ := jRes_setL j hl (by omega) $$ R
    iframe Hp
    iintro %w %ls' %st' %he Hp #Hw
    rw [List.set_append_left _ _ hl] at he
    obtain ⟨e1, e2⟩ := List.append_inj he.1 (by simp [he.2])
    subst e1 e2
    iapply Hcl $$ %w Hp Hw
  · have hk : j - ls.length < st.length := by simp at h; omega
    have e : (ls ++ st)[j] = st[j - ls.length] := List.getElem_append_right (by omega)
    have ej : ls.length + (j - ls.length) = j := by omega
    rw [e]
    iintro R
    have t := jRes_setS (ε := ε) (Φ := Φ) (ls := ls) (j - ls.length) hk
    rw [ej] at t
    ihave ⟨Hp, Hcl⟩ := t $$ R
    iframe Hp
    iintro %w %ls' %st' %he Hp #Hw
    rw [List.set_append_right _ _ (by omega)] at he
    obtain ⟨e1, e2⟩ := List.append_inj he.1 he.2
    subst e1 e2
    iapply Hcl $$ %w Hp Hw

end

/-- `(t, v)` is a type fact already known in `tyOk s ls st` (or trivial). -/
def Wit (s : JS) (ls st : List (BitVec 64)) (t : Nat) (v : BitVec 64) : Prop :=
  t = AT_UNKNOWN ∨ (∃ k, st[k]? = some v ∧ s.stype.getD k 0 = t) ∨
    (∃ j, ls[j]? = some v ∧ s.ltype.getD j 0 = t)
/-- The stack sources of `s` agree with `ls`/`st`. -/
def SrcOk (s : JS) (ls st : List (BitVec 64)) : Prop :=
  ∀ k < st.length, 0 ≤ s.ssrc.getD k (-1) → st[k]? = ls[(s.ssrc.getD k (-1)).toNat]?
section
variable [G : EngineGS] [HG : HeapGS]

theorem tyV_unknown {v : BitVec 64} : ⊢ tyV (G := G) (HG := HG) AT_UNKNOWN v := by
  unfold tyV; simp [AT_UNKNOWN, AT_ARRAY, AT_BOOL, AT_INT, AT_DOUBLE]; iintro; ipureintro; trivial
theorem tyOk_src {s : JS} {ls st} : tyOk (G := G) (HG := HG) s ls st ⊢ ⌜SrcOk s ls st⌝ := by
  unfold tyOk; iintro ⟨%h, -, -⟩; ipureintro; exact h
/-- Transfer the type facts to a new compiler state and frame, adding the fact `tyV t w`. -/
theorem tyOk_mono {s s' : JS} {ls ls' st st' : List (BitVec 64)} (t : Nat) (w : BitVec 64)
    (hsrc : SrcOk s' ls' st')
    (hst : ∀ k v, st'[k]? = some v → Wit s ls st (s'.stype.getD k 0) v ∨ (s'.stype.getD k 0 = t ∧ v = w))
    (hls : ∀ j v, ls'[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v ∨ (s'.ltype.getD j 0 = t ∧ v = w)) :
    tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyOk s' ls' st' := by
  have key : ∀ t' v, Wit s ls st t' v ∨ (t' = t ∧ v = w) →
      tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyV t' v := by
    intro t' v h
    unfold tyOk
    iintro ⟨⟨-, #Hst, #Hls⟩, #Hw⟩
    rcases h with (rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨rfl, rfl⟩
    · iapply tyV_unknown
    · iapply Hst $$ %k %v %hk
    · iapply Hls $$ %j %v %hj
    · iexact Hw
  have k1 : tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢
      □ (∀ k v, ⌜st'[k]? = some v⌝ → tyV (s'.stype.getD k 0) v) := by
    iintro #H; imodintro; iintro %k %v %h; iapply (key _ _ (hst k v h)) $$ H
  have k2 : tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢
      □ (∀ j v, ⌜ls'[j]? = some v⌝ → tyV (s'.ltype.getD j 0) v) := by
    iintro #H; imodintro; iintro %j %v %h; iapply (key _ _ (hls j v h)) $$ H
  iintro #H
  ihave #H1 := k1 $$ H
  ihave #H2 := k2 $$ H
  unfold tyOk
  isplitl []; · ipureintro; exact hsrc
  iframe H1 H2
theorem tyOk_mono0 {s s' : JS} {ls ls' st st' : List (BitVec 64)}
    (hsrc : SrcOk s' ls' st')
    (hst : ∀ k v, st'[k]? = some v → Wit s ls st (s'.stype.getD k 0) v)
    (hls : ∀ j v, ls'[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls' st' := by
  iintro #H
  iapply (tyOk_mono AT_UNKNOWN 0 hsrc (fun k v h => .inl (hst k v h)) (fun j v h => .inl (hls j v h)))
  iframe H; iapply tyV_unknown
end

theorem getD_set_self {α} (l : List α) (k : Nat) (x d : α) :
    (l.set k x).getD k d = x ∨ (l.set k x).getD k d = d := by
  by_cases h : k < l.length <;> simp [List.getD_eq_getElem?_getD, h]
/-! ## Straight-line code -/

theorem StW.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hf : s'.fix = s.fix)
    (hg : s'.guards = s.guards) : StW s' :=
  ⟨⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hb.length_le, hf ▸ hs.1.2.1, by simp⟩,
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hb.length_le⟩
/-! ## Type facts of pushes -/

theorem wit_push {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t) :
    ∀ k v', (st ++ [v])[k]? = some v' →
      Wit s ls st (s'.stype.getD k 0) v' ∨ (s'.stype.getD k 0 = t ∧ v' = v) := by
  intro k v' h
  rw [hT]
  rcases Nat.lt_trichotomy k st.length with hk | rfl | hk
  · rw [List.getElem?_append_left hk] at h
    left; right; left
    refine ⟨k, h, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, (Nat.ne_of_lt hk).symm]
  · simp at h; subst h
    rcases getD_set_self s.stype st.length t 0 with e | e <;> rw [e]
    · right; exact ⟨rfl, rfl⟩
    · left; left; rfl
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
theorem src_push {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {r : Int}
    (hS : s'.ssrc = s.ssrc.set st.length r) (hr : 0 ≤ r → ls[r.toNat]? = some v)
    (h : SrcOk s ls st) : SrcOk s' ls (st ++ [v]) := by
  intro k hk h0
  rw [hS] at h0 ⊢
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k st.length with hk' | hk'
  · have e : (s.ssrc.set st.length r).getD k (-1) = s.ssrc.getD k (-1) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, (Nat.ne_of_lt hk').symm]
    rw [e] at h0 ⊢
    rw [List.getElem?_append_left hk']; exact h k hk' h0
  · have hk2 : k = st.length := by omega
    subst hk2
    rcases getD_set_self s.ssrc st.length r (-1) with e | e <;> rw [e] at h0 ⊢
    · simp; exact (hr h0).symm
    · omega
theorem wit_keepL {s s' : JS} {ls st : List (BitVec 64)} (hL : s'.ltype = s.ltype) :
    ∀ j v, ls[j]? = some v → Wit s ls st (s'.ltype.getD j 0) v := by
  intro j v h; rw [hL]; right; right; exact ⟨j, h, rfl⟩
section
variable [G : EngineGS] [HG : HeapGS]

theorem tyOk_getS {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (h : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.stype.getD k 0) v := by
  unfold tyOk; iintro ⟨-, #H, -⟩; iapply H $$ %k %v %h
/-- The type state's fact that the top of the stack `v` is an int. -/
theorem tyOk_topInt {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ⊢ ⌜s.stype.getD st.length 0 = AT_INT → Sep.Bc.IsInt v⌝ := by
  have h : ∀ t, tyV (G := G) (HG := HG) t v ⊢ ⌜t = AT_INT → Sep.Bc.IsInt v⌝ := fun t => by
    unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h.2.1
  iintro #Ht
  ihave #Ha := tyOk_getS (s := s) (ls := ls) (st := st ++ [v]) (k := st.length) (v := v) (by simp) $$ Ht
  iapply h $$ Ha
/-- The type state's fact that a slot typed int holds an int. -/
theorem tyOk_isInt {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (hk : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ ⌜s.stype.getD k 0 = AT_INT → Sep.Bc.IsInt v⌝ := by
  have h : ∀ t, tyV (G := G) (HG := HG) t v ⊢ ⌜t = AT_INT → Sep.Bc.IsInt v⌝ := fun t => by
    unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h.2.1
  iintro #Ht
  ihave #Ha := tyOk_getS hk $$ Ht
  iapply h $$ Ha
/-- The type state's fact that a slot typed double does not hold an int. -/
theorem tyOk_notD {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (hk : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ ⌜s.stype.getD k 0 = AT_DOUBLE → ¬ Sep.Bc.IsInt v⌝ := by
  have h : ∀ t, tyV (G := G) (HG := HG) t v ⊢ ⌜t = AT_DOUBLE → ¬ Sep.Bc.IsInt v⌝ := fun t => by
    unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h.2.2
  iintro #Ht
  ihave #Ha := tyOk_getS hk $$ Ht
  iapply h $$ Ha
end

/-! ## The continuation of an instruction's code -/

section
variable [G : EngineGS] [HG : HeapGS]

theorem RegsOk.scr {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) (b : Nat) (off : Int) :
    RegsOk ε (scr x b off) ls := by
  unfold SafeJIT.Jit.scr; split
  · exact h
  · exact h.upd (by decide) _

theorem locReg_inj {j u : Nat} (hj : j < NLREG) (hu : u < NLREG) (h : locReg j = locReg u) : j = u := by
  have : ∀ j < 5, ∀ u < 5, locReg j = locReg u → j = u := by decide
  exact this j hj u hu h

/-- Writing a memory local keeps the register locals. -/
theorem RegsOk.setM {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) {u : Nat}
    (hu : NLREG ≤ u) (w : BitVec 64) : RegsOk ε x (ls.set u w) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun j v hj hv => hl j v hj ?_⟩
  rwa [List.getElem?_set_ne (by omega)] at hv

/-- Writing a register local. -/
theorem RegsOk.setR {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) {u : Nat}
    (hu : u < NLREG) (w : BitVec 64) : RegsOk ε (updX x (locReg u) w) (ls.set u w) := by
  have hc := locReg_cases hu
  have hne : ∀ r, r = 0 ∨ r = SP ∨ r = S1 ∨ r = S2 ∨ r = S3 ∨ r = S4 ∨ r = S5 ∨ r = S6 ∨ r = S7 →
      r ≠ locReg u := by
    intro r hr e; subst e
    simp only [S0, S8, S9, S10, S11] at hc
    simp only [SP, S1, S2, S3, S4, S5, S6, S7] at hr; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk hs hp => ?_, fun j v hj hv => ?_⟩
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h0]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h1]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h2]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h3]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h4]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h5]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h6]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h7]
  · rw [updX_ne _ _ _ _ (hne _ (by simp)), h8]
  · have : k ≠ locReg u := by
      rintro rfl; apply hs
      rcases hc with e | e | e | e | e <;> rw [e] <;> decide
    rw [updX_ne _ _ _ _ this]; exact h9 k hk hs hp
  · by_cases e : j = u
    · subst e
      have hu' : j < ls.length := by
        rcases Nat.lt_or_ge j ls.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv
      rw [List.getElem?_set_self hu'] at hv; cases hv
      exact updX_same _ _ _ (by rcases hc with e | e | e | e | e <;> rw [e] <;> decide)
    · rw [List.getElem?_set_ne (Ne.symm e)] at hv
      rw [updX_ne _ _ _ _ (fun h => e (locReg_inj hj hu h))]; exact hl j v hj hv

/-- The locals stay `ls` and the stack becomes `st ++ vs`. -/
def RPush (ls st vs : List (BitVec 64)) (ls' st' : List (BitVec 64)) : Prop := ls' = ls ∧ st' = st ++ vs
/-- The locals stay `ls` and the stack becomes `st` plus a value that `CONST` may push for `c`. -/
def RConst (ls st : List (BitVec 64)) (c : BitVec 64) (ls' st' : List (BitVec 64)) : Prop :=
  ls' = ls ∧ ∃ w, Bc.ConstVal c w ∧ st' = st ++ [w]
/-- The locals stay `ls` and the stack becomes `st` plus some value (a runtime result). -/
def RAny (ls st : List (BitVec 64)) (ls' st' : List (BitVec 64)) : Prop := ls' = ls ∧ ∃ r, st' = st ++ [r]
/-- The locals stay `ls` and the stack stays `st`, after a comparison `op` of `a` and `b` that sends a
fused conditional jump the way of `bb` (`Bc.CmpDir`). -/
def RCmp (op : Nat) (a b : BitVec 64) (bb : Bool) (ls st : List (BitVec 64)) (ls' st' : List (BitVec 64)) : Prop :=
  RPush ls st [] ls' st' ∧ Bc.CmpDir op a b bb
/-- The locals stay `ls` and the stack becomes `st` plus a value satisfying `P`. -/
def RRes (ls st : List (BitVec 64)) (P : BitVec 64 → Prop) (ls' st' : List (BitVec 64)) : Prop :=
  ls' = ls ∧ ∃ r, P r ∧ st' = st ++ [r]
theorem isBool_of {v : BitVec 64} (h : v = V_TRUE ∨ v = V_FALSE) : Bc.IsBool v := h

/-- Falling through to the end `s` of the instruction's code with `n` stack entries, and locals
and stack related by `R` to the frame before (the instruction's bytecode semantics). -/
def KF (ε : JEnv) (Φ : Byte → IP) (s : JS) (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop) :
    IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n ∧ R ls st⌝ -∗
    tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }})
/-- A continuation for fewer results is one for more. -/
theorem KF_mono {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat} {R R' : List (BitVec 64) → List (BitVec 64) → Prop}
    (h : ∀ ls' st', R' ls' st' → R ls' st') : KF ε Φ s n R ⊢ KF ε Φ s n R' := by
  unfold KF
  iintro K %x %f %ls' %st' %⟨h1, h2, h3, h4, h5⟩ Ht R HV
  iapply K $$ %x %f %ls' %st' %⟨h1, h2, h3, h4, h _ _ h5⟩ Ht R HV
theorem KF_any {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat} {ls st : List (BitVec 64)} {P : BitVec 64 → Prop} (h : ∀ r, P r) :
    KF ε Φ s n (RRes ls st P) ⊢ KF ε Φ s n (RAny ls st) :=
  KF_mono fun _ _ ⟨e, r, hr⟩ => ⟨e, r, h r, hr⟩
theorem KF_res {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat} {ls st : List (BitVec 64)} {P Q : BitVec 64 → Prop} (h : ∀ r, P r → Q r) :
    KF ε Φ s n (RRes ls st Q) ⊢ KF ε Φ s n (RRes ls st P) :=
  KF_mono fun _ _ ⟨e, r, hp, hr⟩ => ⟨e, r, h r hp, hr⟩
theorem jCtx_frm {ε : JEnv} {Φ : Byte → IP} :
    jCtx ε Φ ⊢ ⌜ε.i.fc.nlocals + ε.i.fc.maxStack ≤ ε.N ∧ ε.a.toNat % 8 = 0 ∧
      ε.a.toNat + 8 * ε.N < 2 ^ 64 ∧ ε.i.globals = globalsAddr ∧ ε.i.fc.nlocals ≤ 65535 ∧
      ε.i.fc.maxStack ≤ 30001⌝ := by
  iintro #H
  ihave %hp := jCtx_pure $$ H
  unfold jCtx; icases H with ⟨%hc, -⟩; ipureintro
  obtain ⟨-, hfc, -, -, -, hg, hN, ha, hE, -⟩ := hc
  obtain ⟨-, hfc', hwf, -⟩ := hp
  exact ⟨hfc ▸ hN, ha, hE ▸ ε.E.isLt, hg, hfc' ▸ hwf.2.2.1, hfc' ▸ hwf.2.2.2.1⟩
theorem ofInt_off (n : Nat) : BitVec.ofInt 64 ((n : Int) * 8) = BitVec.ofNat 64 (8 * n) := by
  rw [show (n : Int) * 8 = ((8 * n : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]
end

/-! ## Generic frame and global accesses -/

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}

/-- Load entry `j` of the frame. -/
spec_theorem wp_ldF {rd j : Nat} {off : Int} (h1 : rd < 32)
    (hC : Seg (compile ε.i).buf n (ldxCode rd S1 off)) (hr : RegsOk ε x ls) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) (hjl : NLREG ≤ j ∨ ls.length ≤ j := by omega) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jRes ε Φ ls st -∗ □ valOk (ls ++ st)[j] -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode rd S1 off).length), updX (scr x S1 off) rd (ls ++ st)[j], f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Push onto the operand stack. -/
spec_theorem wp_pushF {rs : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x ls)
    (hoff : off = ((ls.length + st.length : Nat) : Int) * 8) (hN : ls.length + st.length < ε.N)
    (hj' : ls.length + st.length < 2 ^ 59) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls (st ++ [x rs]) -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Overwrite entry `j` of the frame. -/
spec_theorem wp_stF {rs j : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x ls) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) {ls' st' : List (BitVec 64)}
    (he : ls' ++ st' = (ls ++ st).set j (x rs) ∧ ls'.length = ls.length)
    (hjl : NLREG ≤ j ∨ ls.length ≤ j := by omega) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls' st' -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

end

/-! ## The code of the simple instructions -/

/-! ## The virtual operand stack -/

theorem loadStack_exec (rd : Nat) (k : Int) (i : JIn) (s : JS) (hv : s.virt = false) :
    exec (loadStack rd k) i s = exec (LDX rd S1 (((i.fc.nlocals : Int) + k) * 8)) i s := by
  simp [loadStack, exec_bind, stackOff_exec, hv]

theorem RegsOk.agree {ε : JEnv} {x y : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls)
    (hy : ∀ j, j ∉ callerSaved → y j = x j) : RegsOk ε y ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨by rw [hy 0 (by decide), h0], by rw [hy SP (by decide), h1], by rw [hy S1 (by decide), h2],
    by rw [hy S2 (by decide), h3], by rw [hy S3 (by decide), h4], by rw [hy S4 (by decide), h5],
    by rw [hy S5 (by decide), h6], by rw [hy S6 (by decide), h7], by rw [hy S7 (by decide), h8],
    fun k hk h2 h3 => by rw [hy k hk]; exact h9 k hk h2 h3, hl.agree hy⟩

/-- Only `r` and the scratch `t6` changed. -/
theorem RegsOk.fetch {ε : JEnv} {x y : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) {r : Nat}
    (hc : r ∈ callerSaved) (hy : ∀ j, j ≠ r → j ≠ T6 → y j = x j) : RegsOk ε y ls :=
  h.agree (fun j hj => hy j (fun e => hj (e ▸ hc)) (fun e => hj (e ▸ (by decide))))

/-- The value of the materialized constant `a`. -/
def cval (a : BitVec 64) : BitVec 64 :=
  if a >>> 48 = 0xFFF9#64 then ((a <<< 32) >>> 32) ||| INT_BOX else a
/-- The value of the pending slot `k` of the given kind. -/
def pval (x : Nat → BitVec 64) (ls : List (BitVec 64)) (k kind : Nat) (a : BitVec 64) : BitVec 64 :=
  if kind = P_REG then x (preg k) else if kind = P_LOCAL then ls.getD a.toNat 0 else cval a
/-- The slots `[pb, st.length)` of the stack `st` are pending, as `pk`/`pa` say. -/
def PendAt (pk : List Nat) (pa : List (BitVec 64)) (pb : Nat) (x : Nat → BitVec 64)
    (ls st : List (BitVec 64)) : Prop :=
  st.length ≤ pb + NPOOL ∧ ∀ k, pb ≤ k → k < st.length →
    st[k]? = some (pval x ls k (pk.getD k 0) (pa.getD k 0)) ∧
    (pk.getD k 0 = P_LOCAL → (pa.getD k 0).toNat < ls.length ∧ (pa.getD k 0).toNat < 2 ^ 16)

theorem PendAt.agree {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {x y : Nat → BitVec 64}
    {ls st : List (BitVec 64)} (h : PendAt pk pa pb x ls st)
    (hy : ∀ k, pb ≤ k → k < st.length → y (preg k) = x (preg k)) :
    PendAt pk pa pb y ls st := by
  refine ⟨h.1, fun k h1 h2 => ⟨?_, (h.2 k h1 h2).2⟩⟩
  rw [(h.2 k h1 h2).1]; unfold pval
  split
  · rw [hy k h1 h2]
  · rfl
theorem PendAt.mono {pk : List Nat} {pa : List (BitVec 64)} {pb pb' : Nat} {x : Nat → BitVec 64}
    {ls st : List (BitVec 64)} (h : PendAt pk pa pb x ls st) (hb : pb ≤ pb') : PendAt pk pa pb' x ls st :=
  ⟨by have := h.1; omega, fun k h1 h2 => h.2 k (by omega) h2⟩
theorem PendAt.nil {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {x : Nat → BitVec 64}
    {ls st : List (BitVec 64)} (h : st.length ≤ pb) : PendAt pk pa pb x ls st :=
  ⟨by omega, fun k h1 h2 => by omega⟩

section
variable [G : EngineGS] [HG : HeapGS]

/-- The resources of running JIT code with the locals `ls` and the stack `st` whose slots
`[pb, st.length)` are pending: the frame holds the others. -/
def jResP (ε : JEnv) (Φ : Byte → IP) (pk : List Nat) (pa : List (BitVec 64)) (pb : Nat)
    (x : Nat → BitVec 64) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜PendAt pk pa pb x ls st⌝ ∗ jRes ε Φ ls (st.take pb) ∗
    □ (∀ (k : Nat) (v : BitVec 64), ⌜pb ≤ k ∧ st[k]? = some v⌝ → valOk v))

variable {ε : JEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
  {x : Nat → BitVec 64} {ls st : List (BitVec 64)}

theorem jResP_agree {y : Nat → BitVec 64} (hy : ∀ k, pb ≤ k → k < st.length → y (preg k) = x (preg k)) :
    jResP ε Φ pk pa pb x ls st ⊢ jResP ε Φ pk pa pb y ls st := by
  unfold jResP
  iintro ⟨%h, R, #Hv⟩
  isplitr; · ipureintro; exact h.agree hy
  iframe R; iexact Hv
/-- Nothing pending. -/
theorem jResP_of (h : st.length ≤ pb) : jRes ε Φ ls st ⊢ jResP ε Φ pk pa pb x ls st := by
  unfold jResP
  iintro R
  isplitr; · ipureintro; exact PendAt.nil h
  rw [List.take_of_length_le h]; iframe R
  imodintro; iintro %k %v %hk; exfalso
  have := (List.getElem?_eq_some_iff.1 hk.2).1; omega
theorem jResP_to (h : st.length ≤ pb) : jResP ε Φ pk pa pb x ls st ⊢ jRes ε Φ ls st := by
  unfold jResP
  iintro ⟨-, R, -⟩
  rw [List.take_of_length_le h]; iexact R
theorem jResP_pend : jResP ε Φ pk pa pb x ls st ⊢ ⌜PendAt pk pa pb x ls st⌝ ∗ jResP ε Φ pk pa pb x ls st := by
  unfold jResP; iintro ⟨%h, R, #Hv⟩
  isplitr; · ipureintro; exact h
  isplitr; · ipureintro; exact h
  iframe R; iexact Hv
theorem jResP_val {k : Nat} (h1 : pb ≤ k) (h2 : k < st.length) :
    jResP ε Φ pk pa pb x ls st ⊢ jResP ε Φ pk pa pb x ls st ∗ □ valOk st[k] := by
  unfold jResP; iintro ⟨%h, R, #Hv⟩
  isplitl [R]
  · isplitr; · ipureintro; exact h
    iframe R; iexact Hv
  iapply Hv $$ %k %st[k] %⟨h1, List.getElem?_eq_getElem h2⟩

/-- The frame part of `jResP`. -/
def jValP (pb : Nat) (st : List (BitVec 64)) : IP :=
  iprop(□ (∀ (k : Nat) (v : BitVec 64), ⌜pb ≤ k ∧ st[k]? = some v⌝ → valOk v))
theorem jValP_mono {pb' : Nat} (hb : pb ≤ pb') : jValP pb st ⊢ jValP pb' st := by
  unfold jValP; iintro #H; imodintro; iintro %k %v %⟨h1, h2⟩
  iapply H $$ %k %v %⟨by omega, h2⟩
theorem jResP_open : jResP ε Φ pk pa pb x ls st ⊢ jRes ε Φ ls (st.take pb) ∗ jValP pb st := by
  unfold jResP jValP; iintro ⟨-, R, #Hv⟩; iframe R; iexact Hv
theorem jResP_close {pk' : List Nat} {pa' : List (BitVec 64)} {x' : Nat → BitVec 64}
    (h : PendAt pk' pa' pb x' ls st) :
    jRes ε Φ ls (st.take pb) ∗ jValP pb st ⊢ jResP ε Φ pk' pa' pb x' ls st := by
  unfold jResP jValP; iintro ⟨R, #Hv⟩
  isplitr; · ipureintro; exact h
  iframe R; iexact Hv

omit G HG in
theorem getD_set_ne' {α : Type} {l : List α} {k j : Nat} {a d : α} (h : j ≠ k) :
    (l.set j a).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]
omit G HG in
theorem getD_set_self' {α : Type} {l : List α} {j : Nat} {a d : α} (h : j < l.length) :
    (l.set j a).getD j d = a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

/-- Pop a slot. -/
theorem jResP_pop {v : BitVec 64} : jResP ε Φ pk pa pb x ls (st ++ [v]) ⊢ jResP ε Φ pk pa pb x ls st := by
  unfold jResP
  iintro ⟨%h, R, #Hv⟩
  isplitr
  · ipureintro
    refine ⟨by have := h.1; simp at this; omega, fun k h1 h2 => ?_⟩
    have := h.2 k h1 (by simp; omega)
    rwa [List.getElem?_append_left h2] at this
  isplitl [R]
  · by_cases hp : pb ≤ st.length
    · rw [List.take_append_of_le_length hp]; iexact R
    · rw [List.take_of_length_le (show (st ++ [v]).length ≤ pb by simp; omega)] at *
      rw [List.take_of_length_le (show st.length ≤ pb by omega)]
      iapply jRes_pop $$ R
  imodintro; iintro %k %w %⟨h1, h2⟩
  have hk : k < st.length := (List.getElem?_eq_some_iff.1 h2).1
  iapply Hv $$ %k %w %⟨h1, by rw [List.getElem?_append_left hk]; exact h2⟩

/-- Push a pending slot of kind `K` (argument `a`) with value `v`, where the registers `x'` keep
those of the pending slots. -/
theorem jResP_push {x' : Nat → BitVec 64} {K d pb' : Nat} {a v : BitVec 64} (hd : st.length = d)
    (hpb : pb' = min d pb)
    (hx : ∀ k, pb ≤ k → k < d → x' (preg k) = x (preg k))
    (hval : pval x' ls d K a = v)
    (hloc : K = P_LOCAL → a.toNat < ls.length ∧ a.toNat < 2 ^ 16)
    (hb : d + 1 ≤ pb' + NPOOL)
    (hk : d < pk.length) (ha : d < pa.length) :
    jResP ε Φ pk pa pb x ls st ∗ □ valOk v ⊢
      jResP ε Φ (pk.set d K) (pa.set d a) pb' x' ls (st ++ [v]) := by
  subst hd hpb
  unfold jResP
  iintro ⟨⟨%h, R, #Hv⟩, #Hw⟩
  isplitr
  · ipureintro
    refine ⟨by simp; omega, fun k h1 h2 => ?_⟩
    simp only [List.length_append, List.length_singleton] at h2
    by_cases e : k = st.length
    · subst e
      rw [getD_set_self' hk, getD_set_self' ha, List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      exact ⟨by rw [hval], hloc⟩
    · have hk' : k < st.length := by omega
      have hpk : pb ≤ k := by omega
      rw [getD_set_ne' (Ne.symm e), getD_set_ne' (Ne.symm e), List.getElem?_append_left hk']
      refine ⟨?_, (h.2 k hpk hk').2⟩
      rw [(h.2 k hpk hk').1]; unfold pval
      split
      · rw [hx k hpk hk']
      · rfl
  isplitl [R]
  · by_cases hp : pb ≤ st.length
    · rw [Nat.min_eq_right hp, List.take_append_of_le_length hp]; iexact R
    · rw [Nat.min_eq_left (by omega), List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.take_of_length_le (show st.length ≤ pb by omega)]
      iexact R
  imodintro; iintro %k %w %⟨h1, h2⟩
  have hk2 : k < st.length + 1 := by have := (List.getElem?_eq_some_iff.1 h2).1; simpa using this
  by_cases e : k = st.length
  · subst e
    rw [List.getElem?_append_right (Nat.le_refl _)] at h2
    simp at h2; subst h2; iexact Hw
  · have hk' : k < st.length := by omega
    rw [List.getElem?_append_left hk'] at h2
    iapply Hv $$ %k %w %⟨by omega, h2⟩
end

theorem PendAt.conv {pk : List Nat} {pa : List (BitVec 64)} {pb l k : Nat} {x x1 : Nat → BitVec 64}
    {ls st : List (BitVec 64)} (h : PendAt pk pa pb x ls st) (hL : IsLoc l pk pa k) (hl : l < 2 ^ 64)
    (hx : ∀ j, pb ≤ j → j < st.length → j ≠ k → x1 (preg j) = x (preg j)) (hv : x1 (preg k) = ls.getD l 0) :
    PendAt (pk.set k P_REG) pa pb x1 ls st := by
  refine ⟨h.1, fun j h1 h2 => ?_⟩
  by_cases e : j = k
  · subst e
    have hkl : j < pk.length := by
      apply Classical.byContradiction; intro hc
      have := hL.1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show pk.length ≤ j by omega), P_LOCAL] at this
    rw [getD_set_self' hkl]
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rw [(h.2 j h1 h2).1]; unfold pval
    rw [if_neg (by rw [hL.1]; decide), if_pos hL.1, if_pos rfl, hv, hL.2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl]
  · rw [getD_set_ne' (Ne.symm e)]
    refine ⟨?_, (h.2 j h1 h2).2⟩
    rw [(h.2 j h1 h2).1]; unfold pval
    split
    · rw [hx j h1 h2 e]
    · rfl

/-- Writing local `u` keeps the pending slots that do not copy it. -/
theorem PendAt.setL {pk : List Nat} {pa : List (BitVec 64)} {pb u : Nat} {x : Nat → BitVec 64}
    {ls st : List (BitVec 64)} (h : PendAt pk pa pb x ls st)
    (hn : ∀ k, pb ≤ k → k < st.length → ¬ IsLoc u pk pa k) (w : BitVec 64) :
    PendAt pk pa pb x (ls.set u w) st := by
  refine ⟨h.1, fun k h1 h2 => ⟨?_, by simpa using (h.2 k h1 h2).2⟩⟩
  rw [(h.2 k h1 h2).1]; unfold pval
  by_cases hR : pk.getD k 0 = P_REG
  · rw [if_pos hR, if_pos hR]
  rw [if_neg hR, if_neg hR]
  by_cases hL : pk.getD k 0 = P_LOCAL
  · rw [if_pos hL, if_pos hL]
    have hne : (pa.getD k 0).toNat ≠ u := fun e => hn k h1 h2 ⟨hL, by rw [← e]; simp⟩
    rw [getD_set_ne' (Ne.symm hne)]
  · rw [if_neg hL, if_neg hL]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
  {x : Nat → BitVec 64} {ls st : List (BitVec 64)}

/-- Turn the pending copy `k` of local `l` into a register slot. -/
theorem jResP_conv {l k : Nat} {x1 : Nat → BitVec 64} (hP : PendAt pk pa pb x ls st) (hL : IsLoc l pk pa k)
    (hl : l < 2 ^ 64) (hx : ∀ j, pb ≤ j → j < st.length → j ≠ k → x1 (preg j) = x (preg j))
    (hv : x1 (preg k) = ls.getD l 0) :
    jResP ε Φ pk pa pb x ls st ⊢ jResP ε Φ (pk.set k P_REG) pa pb x1 ls st := by
  unfold jResP
  iintro ⟨-, R, #Hv⟩
  isplitr; · ipureintro; exact hP.conv hL hl hx hv
  iframe R; iexact Hv

end

/-- The pending-stack facts at the start `s` of a virtual instruction with `d` stack entries. -/
structure VOk (i : JIn) (s : JS) (d : Nat) : Prop where
  virt : s.virt = true
  pb : d ≤ s.pb + 6
  pk : i.fc.maxStack ≤ s.pkind.length
  pa : i.fc.maxStack ≤ s.parg.length

theorem setWidth32_toInt {a : BitVec 64} (h : a.toNat < 2 ^ 16) : (a.setWidth 32).toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_setWidth]; omega)]
  simp [BitVec.toNat_setWidth]; omega
theorem cval_int {a : BitVec 64} (h : a >>> 48 = 0xFFF9#64) :
    ((BitVec.ofInt 64 (a.setWidth 32).toInt <<< 32) >>> 32) ||| INT_BOX = cval a := by
  unfold cval; rw [if_pos h]
  have e : (BitVec.signExtend 64 (a.setWidth 32) <<< 32) >>> 32 = (a <<< 32) >>> 32 := by bv_decide
  rw [← e]; rfl
theorem cval_other {a : BitVec 64} (h : ¬ a >>> 48 = 0xFFF9#64) : BitVec.ofInt 64 a.toInt = cval a := by
  unfold cval; rw [if_neg h, BitVec.ofInt_toInt]

/-- Falling through to the end `s` of a virtual instruction's code with `n` stack entries, and
locals and stack related by `R` to the frame before. -/
def KFP [G : EngineGS] [HG : HeapGS] (ε : JEnv) (Φ : Byte → IP) (s : JS) (n : Nat)
    (R : List (BitVec 64) → List (BitVec 64) → Prop) : IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n ∧ R ls st⌝ -∗
    tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }})
/-- The deopt stub `q` of a virtual instruction starting in the state `p` (whose code ends in `s`). -/
def KDP [G : EngineGS] [HG : HeapGS] (ε : JEnv) (Φ : Byte → IP) (q : Nat) (s p : JS)
    (ls st : List (BitVec 64)) : IP := iprop(
  ⌜s.guards ≠ []⌝ -∗ ∀ (x f : Nat → BitVec 64), ⌜RegsOk ε x ls ∧ FKeep ε.f0 f⌝ -∗
    jResP ε Φ p.pkind p.parg p.pb x ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x, f⟩) {{ Φ }})
theorem KFP_mono [G : EngineGS] [HG : HeapGS] {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat}
    {R R' : List (BitVec 64) → List (BitVec 64) → Prop}
    (h : ∀ ls' st', R' ls' st' → R ls' st') : KFP ε Φ s n R ⊢ KFP ε Φ s n R' := by
  unfold KFP
  iintro K %x %f %ls' %st' %⟨h1, h2, h3, h4, h5⟩ Ht R HV
  iapply K $$ %x %f %ls' %st' %⟨h1, h2, h3, h4, h _ _ h5⟩ Ht R HV
theorem KFP_any [G : EngineGS] [HG : HeapGS] {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat}
    {ls st : List (BitVec 64)} {P : BitVec 64 → Prop} (h : ∀ r, P r) :
    KFP ε Φ s n (RRes ls st P) ⊢ KFP ε Φ s n (RAny ls st) :=
  KFP_mono fun _ _ ⟨e, r, hr⟩ => ⟨e, r, h r, hr⟩
theorem KFP_res [G : EngineGS] [HG : HeapGS] {ε : JEnv} {Φ : Byte → IP} {s : JS} {n : Nat}
    {ls st : List (BitVec 64)} {P Q : BitVec 64 → Prop} (h : ∀ r, P r → Q r) :
    KFP ε Φ s n (RRes ls st Q) ⊢ KFP ε Φ s n (RRes ls st P) :=
  KFP_mono fun _ _ ⟨e, r, hp, hr⟩ => ⟨e, r, h r hp, hr⟩

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}

/-- `addi rd, a, 0`. -/
spec_theorem wp_mvW {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) {i : JIn} {E : CoPset} {B : Addr}
    {Ψ : Byte → IP} (hC : Seg (compile i).buf n [wMV rd a]) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (x a), f⟩) @ Stuckness.NotStuck; E {{ Ψ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Ψ }}

spec_theorem wp_boxWr {r : Nat} (hr : r < 32) (h0 : r ≠ 0) (hS : r ≠ S2) {i : JIn} {E : CoPset} {B : Addr} {n : Nat}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} (hC : Seg (compile i).buf n (boxWr r)) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 3), updX x r (((x r <<< 32) >>> 32) ||| x S2), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

/-- Give the pending copies of local `l` among the `c` slots from `k` on their own register. -/
spec_theorem wp_convLocal {pk : List Nat} {pa : List (BitVec 64)} {pb l k c : Nat}
    (hC : Seg (compile ε.i).buf n (convW l pa pk k c)) (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals)
    (hl : l < ls.length) (hkb : pb ≤ k) (hkc : c = 0 ∨ k + c ≤ st.length) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa pb x ls st -∗
      (∀ x' : Nat → BitVec 64, ⌜∀ j, j ∉ pool → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ (convK l pa pk k c) pa pb x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (n + (convW l pa pk k c).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Load the stack slot `k` (in the frame or pending) into `rd` (`t6` is scratch). -/
spec_theorem wp_fetch {s : JS} {rd k : Nat} (h1 : rd < 32) (h0 : rd ≠ 0) (h2 : rd ≠ S2)
    (hC : Seg (compile ε.i).buf n (lsW ε.i.fc.nlocals s rd k)) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hk : k < st.length) (hks : k < 2 ^ 40) (hv : k < s.pb ∨ s.virt = true) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗
      ▷ (∀ x' : Nat → BitVec 64, ⌜x' rd = st[k] ∧ ∀ j, j ≠ rd → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ s.pkind s.parg s.pb x ls st -∗ □ valOk st[k] -∗
          WP (AExpr.run ⟨ipc ε.B (n + (lsW ε.i.fc.nlocals s rd k).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Push the value of `rs` as a pending register slot. -/
spec_theorem wp_pushV {pk : List Nat} {pa : List (BitVec 64)} {pb rs : Nat} (h1 : rs < 32)
    (hC : Seg (compile ε.i).buf n [wMV (preg st.length) rs]) (hb : st.length < pb + NPOOL)
    (hk : st.length < pk.length) (ha : st.length < pa.length) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa pb x ls st -∗ □ valOk (x rs) -∗
      ▷ (jResP ε Φ (pk.set st.length P_REG) (pa.set st.length 0) (min st.length pb) (updX x (preg st.length) (x rs)) ls
          (st ++ [x rs]) -∗
        WP (AExpr.run ⟨ipc ε.B (n + 1), updX x (preg st.length) (x rs), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- Materialize the pending slots `[k, k + c)` (`t1` and `t6` are scratch). -/
spec_theorem wp_flushW {pk : List Nat} {pa : List (BitVec 64)} {k c : Nat}
    (hC : Seg (compile ε.i).buf n (flushW ε.i.fc.nlocals pk pa k c)) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hkc : k + c ≤ st.length) (hm : st.length ≤ ε.i.fc.maxStack) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa k x ls st -∗
      (∀ x' : Nat → BitVec 64, ⌜∀ j, j ≠ T1 → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ pk pa (k + c) x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (n + (flushW ε.i.fc.nlocals pk pa k c).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- `flushBelow m`: materialize the pending slots below `m`. -/
spec_theorem wp_flushBelow {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {m : Int}
    (hC : Seg (compile ε.i).buf n (flushW ε.i.fc.nlocals pk pa pb (min (m - pb).toNat NPOOL)))
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hm1 : m ≤ st.length)
    (hm : st.length ≤ ε.i.fc.maxStack) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ pk pa pb x ls st -∗
      (∀ x' : Nat → BitVec 64, ⌜∀ j, j ≠ T1 → j ≠ T6 → x' j = x j⌝ -∗
          jResP ε Φ pk pa (if (pb : Int) < m then m.toNat else pb) x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (n + (flushW ε.i.fc.nlocals pk pa pb (min (m - pb).toNat NPOOL)).length),
            x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

end

theorem u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  have h1 : m.byte j < 256 := by unfold FnCode.byte; exact (m.code.getD j 0).isLt
  have h2 : m.byte (j + 1) < 256 := by unfold FnCode.byte; exact (m.code.getD (j + 1) 0).isLt
  unfold FnCode.u16; omega

/-! ## The code of the simple instructions -/

section
variable (pc n : Nat) (i : JIn) (s : JS)

theorem exec_POP : exec (genInsn pc Op.POP n) i s = (0, s) := by
  simp +decide [genInsn, exec_bind, exec_map]
theorem exec_DUP (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.DUP (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ lsW i.fc.nlocals s (preg (n + 1)) n,
      pb := min (n + 1) s.pb, pkind := s.pkind.set (n + 1) P_REG, parg := s.parg.set (n + 1) 0,
      stype := s.stype.set (n + 1) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 1) (s.ssrc.getD n (-1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, exec_loadStack (preg_lt _) i (show SmallS i (n : Int) by unfold SmallS; omega),
    setPending, exec_modify]
  split <;> omega
theorem exec_DUP2 (hn : i.fc.nlocals + n + 1 < 2 ^ 40) :
    exec (genInsn pc Op.DUP2 (n + 2 : Nat)) i s = (0, { s with
      buf := s.buf ++ lsW i.fc.nlocals s (preg (n + 2)) n ++ lsW i.fc.nlocals s (preg (n + 3)) (n + 1),
      pb := min (n + 2) s.pb,
      pkind := (s.pkind.set (n + 2) P_REG).set (n + 3) P_REG,
      parg := (s.parg.set (n + 2) 0).set (n + 3) 0,
      stype := (s.stype.set (n + 2) (s.stype.getD n 0)).set (n + 3) (s.stype.getD (n + 1) 0),
      ssrc := (s.ssrc.set (n + 2) (s.ssrc.getD n (-1))).set (n + 3) (s.ssrc.getD (n + 1) (-1)) }) := by
  have e1 : ((n : Int) + 2).toNat = n + 2 := by
    rw [show (n : Int) + 2 = ((n + 2 : Nat) : Int) by omega, Int.toNat_natCast]
  have e2 : ((n : Int) + 2 + 1).toNat = n + 3 := by
    rw [show (n : Int) + 2 + 1 = ((n + 3 : Nat) : Int) by omega, Int.toNat_natCast]
  simp +decide [genInsn, exec_bind, exec_map]
  simp only [e1, e2, show (n : Int) + 2 - 1 = n + 1 by omega,
    exec_loadStack (preg_lt (n + 2)) i (show SmallS i (n : Int) by unfold SmallS; omega),
    exec_loadStack (preg_lt (n + 3)) i (show SmallS i ((n : Int) + 1) by unfold SmallS; omega), setPending, exec_modify]
  simp only [List.append_assoc, exec_modify, _root_.true_and, _root_.and_true, show n + 2 - 1 = n + 1 by omega,
    List.getElem?_set_ne (show n + 2 ≠ n + 1 by omega)]
  refine ⟨?_, ?_⟩
  · congr 2
    exact lsW_congr (by dsimp only; split <;> omega) (by rfl)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show n + 2 ≠ n + 1 by omega)])
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show n + 2 ≠ n + 1 by omega)])
  · by_cases h : (n : Int) + 2 < s.pb
    · rw [if_pos h, if_neg (by push_cast; omega)]; omega
    · rw [if_neg h, if_neg (by omega)]; omega
theorem exec_GET_LOCAL :
    exec (genInsn pc Op.GET_LOCAL n) i s = (0, { s with
      pb := min n s.pb, pkind := s.pkind.set n P_LOCAL, parg := s.parg.set n (BitVec.ofNat 64 (i.fc.u16 (pc + 1))),
      stype := s.stype.set n (s.ltype.getD (i.fc.u16 (pc + 1)) 0), ssrc := s.ssrc.set n (i.fc.u16 (pc + 1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, setPending, exec_modify]
  split <;> omega
/-- The static type of the constant `v`. -/
def constTy (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
  else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN
theorem exec_CONST :
    exec (genInsn pc Op.CONST n) i s = (0, { s with
      pb := min n s.pb, pkind := s.pkind.set n P_CONST, parg := s.parg.set n (i.consts.getD (i.fc.u16 (pc + 1)) 0),
      stype := s.stype.set n (constTy (i.consts.getD (i.fc.u16 (pc + 1)) 0)), ssrc := s.ssrc.set n (-1) }) := by
  simp +decide [genInsn, exec_bind, exec_map, setPending, exec_modify, constTy]
  split <;> omega
theorem exec_GET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) (hv : s.virt = true) :
    exec (genInsn pc Op.GET_GLOBAL n) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) ++ [wMV (preg n) T0],
      pb := min n s.pb, pkind := s.pkind.set n P_REG, parg := s.parg.set n 0,
      stype := s.stype.set n AT_UNKNOWN, ssrc := s.ssrc.set n (-1) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, exec_storeStack (show T0 < 32 by decide) i
      (show SmallS i (n : Int) by unfold SmallS; omega), hv, ssW,
    exec_LDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega)]
  split <;> omega
theorem exec_SET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_GLOBAL (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ lsW i.fc.nlocals s T0 n ++ sdxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, exec_loadStack (show T0 < 32 by decide) i (show SmallS i (n : Int) by unfold SmallS; omega),
    exec_SDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega)]
/-- The state after converting the pending copies of local `l` below `n`. -/
def convS (l n : Nat) (s : JS) : JS :=
  { s with
    buf := s.buf ++ convW l s.parg s.pkind s.pb (min (n - s.pb) NPOOL),
    pkind := convK l s.parg s.pkind s.pb (min (n - s.pb) NPOOL) }
theorem exec_SET_LOCAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_LOCAL (n + 1 : Nat)) i s = (0, { convS (i.fc.u16 (pc + 1)) n s with
      buf := (convS (i.fc.u16 (pc + 1)) n s).buf ++ (if i.fc.u16 (pc + 1) < NLREG then
          lsW i.fc.nlocals (convS (i.fc.u16 (pc + 1)) n s) (locReg (i.fc.u16 (pc + 1))) n
        else lsW i.fc.nlocals (convS (i.fc.u16 (pc + 1)) n s) T0 n ++ sdxCode T0 S1 (localOff (i.fc.u16 (pc + 1)))),
      ssrc := (List.range s.ssrc.length).map fun k =>
        if k < n ∧ s.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s.ssrc.getD k (-1),
      ltype := s.ltype.set (i.fc.u16 (pc + 1)) (s.stype.getD n 0) }) := by
  have := u16_lt i.fc (pc + 1)
  have ec : ((n : Int) + 1 - 1 - (s.pb : Int)).toNat = n - s.pb := by omega
  by_cases hl : i.fc.u16 (pc + 1) < NLREG
  · simp +decide [genInsn, exec_bind, exec_map, hl, ec, exec_convLocal (show i.fc.u16 (pc + 1) < 2 ^ 40 by omega),
      exec_loadStack (locReg_lt _) i (show SmallS i (n : Int) by unfold SmallS; omega), convS]
  · simp +decide [genInsn, exec_bind, exec_map, hl, ec, exec_convLocal (show i.fc.u16 (pc + 1) < 2 ^ 40 by omega),
      exec_loadStack (show T0 < 32 by decide) i (show SmallS i (n : Int) by unfold SmallS; omega), convS,
      exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (localOff (i.fc.u16 (pc + 1)))
        (by unfold localOff; omega) (by unfold localOff; omega)]

end

/-! ## Straight-line instructions -/

theorem src_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} (h : SrcOk s ls (st ++ [v])) :
    SrcOk s ls st := by
  intro k hk h0
  have := h k (by simp; omega) h0
  rwa [List.getElem?_append_left hk] at this
theorem wit_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} :
    ∀ k v', st[k]? = some v' → Wit s ls (st ++ [v]) (s.stype.getD k 0) v' := by
  intro k v' h
  right; left
  have hk : k < st.length := by
    rcases Nat.lt_or_ge k st.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at h; cases h
  exact ⟨k, by rw [List.getElem?_append_left hk]; exact h, rfl⟩
section
variable [G : EngineGS] [HG : HeapGS]

theorem tyOk_pop {s : JS} {ls st : List (BitVec 64)} {v : BitVec 64} :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ⊢ tyOk s ls st := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono0 (src_pop hsrc) wit_pop (wit_keepL rfl)) $$ Ht
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem tyOk_congr {s s' : JS} {ls st : List (BitVec 64)} (hT : s'.stype = s.stype)
    (hS : s'.ssrc = s.ssrc) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls st := by
  unfold tyOk; rw [hT, hS, hL]

end

/-! ## Lifting the emitter rules to code segments -/

/-- A compiler state whose code is the first `n` words of `C`. -/
def jsAt (C : List W) (n : Nat) : JS :=
  ⟨C.take n, [], [], 0, 0, [], 0, [], [], [], false, false, 0, [], [], 0, [], [], []⟩
theorem jsAt_stw (C : List W) (n : Nat) : StW (jsAt C n) :=
  ⟨⟨fun _ h => by simp [jsAt] at h, by simp [jsAt], by simp [jsAt]⟩, fun _ h => by simp [jsAt] at h⟩
theorem jsAt_cf {i : JIn} {q n : Nat} {ws : List W} (hC : Seg (compile i).buf n ws)
    (hn : n ≤ (compile i).buf.length) :
    CF i q (jsAt (compile i).buf n) { jsAt (compile i).buf n with buf := (jsAt (compile i).buf n).buf ++ ws } := by
  refine ⟨rfl, fun k h1 h2 => ?_⟩
  simp only [jsAt, List.length_append, List.length_take, Nat.min_eq_left hn] at h1 h2
  have hk := hC (k - n) (by omega)
  rw [Nat.add_sub_cancel' h1] at hk
  have hkl : k < (compile i).buf.length := by
    rcases Nat.lt_or_ge k (compile i).buf.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h, List.getElem?_eq_getElem (by omega)] at hk; cases hk
  have e : ((compile i).buf.take n ++ ws).getD k 0 = (compile i).buf.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), hk]
    simp [Nat.min_eq_left hn]
  refine ⟨hkl, fun t h => by simp [jsAt] at h, fun _ h => by simp [jsAt] at h, fun _ _ => ?_⟩
  simp only [jsAt]; rw [e]
section
variable [G : EngineGS]

/-- Apply an emitter rule to the code segment `ws` of the compiled code. -/
theorem wp_seg {i : JIn} {e : JM Unit} {ws : List W} {E : CoPset} {B : Addr} {n : Nat}
    {x x' f f' : Nat → BitVec 64} {Φ : Byte → IP}
    (hE : ∀ s, exec e i s = ((), { s with buf := s.buf ++ ws }))
    (R : ∀ (s : JS), StW s → CF i 0 s (exec e i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec e i s).2.buf.length, x', f'⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }})
    (hC : Seg (compile i).buf n ws) (hn : n ≤ (compile i).buf.length) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + ws.length), x', f'⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h := R (jsAt (compile i).buf n) (jsAt_stw _ _) (by rw [hE]; exact jsAt_cf hC hn)
  rw [hE] at h
  simpa [jsAt, Nat.min_eq_left hn] using h
end

/-! ## CONST -/

/-- The words of `boxInt T0`. -/
def boxW : List W :=
  [(Instr.slli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode, (Instr.srli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode,
    (Instr.or (rg T0) (rg T0) (rg S2)).encode]
/-! ### CONST -/

theorem boxInt_isInt (v : BitVec 64) : Sep.Bc.IsInt (((v <<< 32) >>> 32) ||| INT_BOX) := by
  unfold Sep.Bc.IsInt INT_BOX; bv_decide
section
variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem Seg.lt {C : List W} {n : Nat} {w : W} {ws : List W} (h : Seg C n (w :: ws)) : n < C.length := by
  have := (Seg.cons.1 h).1
  exact (List.getElem?_eq_some_iff.1 this).1
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem tyV_triv {t : Nat} {w : BitVec 64} (ht : t ≠ AT_ARRAY) (hb : t = AT_BOOL → w = V_TRUE ∨ w = V_FALSE)
    (hi : t = AT_INT → Sep.Bc.IsInt w := by intro h; first | exact absurd h (by decide) | exact absurd h (by simp_all [AT_INT, AT_BOOL, AT_UNKNOWN, AT_DOUBLE, AT_ARRAY]))
    (hd : t = AT_DOUBLE → ¬Sep.Bc.IsInt w := by intro h; first | exact absurd h (by decide) | exact absurd h (by simp_all [AT_INT, AT_BOOL, AT_UNKNOWN, AT_DOUBLE, AT_ARRAY])) :
    ⊢ tyV (G := G) (HG := HG) t w := by
  unfold tyV; simp [if_neg ht]; iintro; ipureintro; exact ⟨trivial, hb, hi, hd⟩
/-- Push a fresh value of type `t`. -/
theorem tyOk_pushT {s s' : JS} {ls st : List (BitVec 64)} {w : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t)
    (hS : s'.ssrc = s.ssrc.set st.length (-1)) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ∗ tyV t w ⊢ tyOk s' ls (st ++ [w]) := by
  iintro ⟨#Ht, #Hw⟩
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono (s := s) t w
    (src_push hS (fun h0 => by omega) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  isplit
  · iexact Ht
  · iexact Hw


/-! ### The virtual instructions -/

theorem wp_POP {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.POP (st ++ [v]).length) ε.i s).2 st.length (RPush ls st []) -∗
      tyOk s ls (st ++ [v]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  rw [exec_POP]
  ihave R := jResP_pop $$ R
  ihave #Ht := tyOk_pop $$ Ht
  unfold KFP
  iapply K $$ %x %f %ls %st %⟨hr, hf, hls, rfl, rfl, by simp⟩ Ht R HV

spec_theorem wp_DUP {n : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 1) (hms : st.length < ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s st.length)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.DUP st.length) ε.i s).2 (st.length + 1) (RPush ls st (st.drop n)) -∗
      tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_DUP2 {n : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 2) (hms : st.length + 1 < ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s st.length)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP2 st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.DUP2 st.length) ε.i s).2 (st.length + 2) (RPush ls st (st.drop n)) -∗
      tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_GET_LOCAL (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hj : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hV : VOk ε.i s st.length) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2 (st.length + 1)
        (RPush ls st [ls.getD (ε.i.fc.u16 (pc + 1)) 0]) -∗
      tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_CONST (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hu : ε.i.fc.u16 (pc + 1) < ε.i.fc.nconsts) (hms : st.length < ε.i.fc.maxStack) (hV : VOk ε.i s st.length) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.CONST st.length) ε.i s).2 (st.length + 1)
        (RConst ls st (ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0)) -∗
      tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_GET_GLOBAL (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s st.length)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls st -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_SET_GLOBAL {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack)
    (hs : StW s) (hV : VOk ε.i s (st ++ [v]).length)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2 st.length (RPush ls st []) -∗
      tyOk s ls (st ++ [v]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

spec_theorem wp_SET_LOCAL {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hu : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack)
    (hs : StW s) (hV : VOk ε.i s (st ++ [v]).length)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2 st.length
        (RPush (ls.set (ε.i.fc.u16 (pc + 1)) v) st []) -∗
      tyOk s ls (st ++ [v]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ### Deoptimization without feedback, `JMP` -/

theorem exec_JMP {pc : Nat} {d : Int} {i : JIn} {s : JS} :
    exec (genInsn pc Op.JMP d) i s = (0, (exec (jumpToPc (i.fc.u16 (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- The deopt stub `q` of the current instruction (it exists if the instruction has guards). -/
def KD (ε : JEnv) (Φ : Byte → IP) (q : Nat) (s : JS) (ls st : List (BitVec 64)) : IP := iprop(
  ⌜s.guards ≠ []⌝ -∗ ∀ (x f : Nat → BitVec 64), ⌜RegsOk ε x ls ∧ FKeep ε.f0 f⌝ -∗ jRes ε Φ ls st -∗
    WP (AExpr.run ⟨ipc ε.B q, x, f⟩) {{ Φ }})
/-- The code of the bytecode `t` (a jump target), jumped to from a state with the loop heads `hd`:
its head if the local types imply its loop facts (`jHead`), else its entry; with locals and stack
related by `R` to the frame before. -/
def KJ (ε : JEnv) (Φ : Byte → IP) (t : Nat) (hd : List Int) (R : List (BitVec 64) → List (BitVec 64) → Prop) :
    IP := iprop(
  ∀ (s : JS) (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜s.head = hd ∧ RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧
      ε.i.fc.depthAt t = st.length ∧ (¬ jHead ε.i s t → 0 ≤ (loopEnd ε.i).pcMap.getD t (-1)) ∧ R ls st⌝ -∗
    ltV s.ltype ls -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B (jdest ε.i s t), x, f⟩) {{ Φ }})
/-- An instruction without feedback deoptimizes. -/
spec_theorem wp_NOFB {op : Nat} {d : Int} (h : collectsFeedback op ∧ fbAt ε.i pc = 0) (hr : RegsOk ε x ls)
    (hf : FKeep ε.f0 f) (hs : StW s) (hc : CF ε.i q s (exec (genInsn pc op d) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op d) ε.i s).2 ls st -∗ jRes ε Φ ls st -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- `JMP t`. -/
spec_theorem wp_JMP (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hs : StW s) (hc : CF ε.i q s (exec (genInsn pc Op.JMP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ▷ KJ ε Φ (ε.i.fc.u16 (pc + 1)) s.head (RPush ls st []) -∗ ltV s.ltype ls -∗ jRes ε Φ ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

/-! ### `RETURN` -/

/-- `sd a0, 24(s5); addi a0, zero, 0`. -/
def retW : List W :=
  [(Instr.sd (rg S5) (rg A0) ((BitVec.ofInt 12 24).extractLsb' 5 7) ((BitVec.ofInt 12 24).extractLsb' 0 5)).encode,
   (Instr.addi (rg A0) (rg ZERO) (BitVec.ofInt 12 0)).encode]
theorem exec_RETURN {pc n : Nat} (i : JIn) (s : JS) (hn : i.fc.nlocals + n < 2 ^ 40) (hv : s.virt = false) :
    exec (genInsn pc Op.RETURN (n + 1 : Nat)) i s = (0, (exec (jumpBack s.epilogue) i
      { s with buf := s.buf ++ (ldxCode A0 S1 (((i.fc.nlocals : Int) + n) * 8) ++ retW) }).2) := by
  simp +decide [genInsn, exec_bind, exec_map, loadStack_exec _ _ _ _ hv,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    SD_eq (24 : Int) (show A0 < 32 by decide) (show S5 < 32 by decide),
    ADDI_eq (0 : Int) (show A0 < 32 by decide) (show ZERO < 32 by decide), exec_put, F_RET, retW]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- `RETURN`: store the result into the frame and leave through the epilogue. -/
spec_theorem wp_RETURN {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hvf : s.virt = false)
    (hms : st.length < ε.i.fc.maxStack) (hs : StW s) (hep : s.epilogue = epiOff ε.i)
    (hc : CF ε.i q s (exec (genInsn pc Op.RETURN (st ++ [v]).length) ε.i s).2)
    (hR : ∃ S, ε.Reach S ∧ Bc.Ret ε.i.fc S v) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [v]) -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end
end SafeJIT.Jit
