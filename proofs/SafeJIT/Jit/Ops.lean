import SafeJIT.Jit.Em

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

theorem jResM_len {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ jResM ε Φ ls st := by
  unfold jResM; iintro ⟨%h, H⟩; isplitl []; · ipureintro; exact h
  isplitl []; · ipureintro; exact h
  iexact H

/-- Open the globals of `jResM`. -/
theorem jResM_globals {ls st : List (BitVec 64)} :
    jResM ε Φ ls st ⊢ globalsInv ∗ (globalsInv -∗ jResM ε Φ ls st) := by
  unfold jResM vmWorld
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG
  iintro HG
  isplitl []; · ipureintro; exact h
  iframe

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

theorem jRes_len {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ jRes ε Φ ls st := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave ⟨%h, R⟩ := jResM_len $$ R
  isplitl []; · ipureintro; omega
  iexists lm; iframe R; isplitr; · ipureintro; exact hl
  iexact Hl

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

/-! ## Type facts -/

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
  unfold tyV; simp [AT_UNKNOWN, AT_ARRAY, AT_BOOL]; iintro; ipureintro; trivial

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

/-- `s'` only appends code to `s` (and changes the type facts). -/
theorem Ext.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hp : s'.pcMap = s.pcMap)
    (hd : s'.deoptExit = s.deoptExit) (he : s'.epilogue = s.epilogue) (hf : s'.fix = s.fix)
    (hfl : s'.failed = s.failed) (hg : s'.guards = s.guards) : Ext s s' := by
  have hl := hb.length_le
  refine ⟨⟨hb, List.nil_prefix, by simp [snapE, hp], hd, he, by rw [hf]; exact List.prefix_refl _,
    ⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hl, hf ▸ hs.1.2.1, by simp [snapE, hf]⟩,
    fun h => hfl.trans h⟩, by rw [hg]; exact List.prefix_refl _, by simp [snapE, hg],
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hl⟩

theorem StW.app {s s' : JS} (hs : StW s) (hb : s.buf <+: s'.buf) (hf : s'.fix = s.fix)
    (hg : s'.guards = s.guards) : StW s' :=
  ⟨⟨fun f h => Nat.lt_of_lt_of_le (hs.1.1 f (hf ▸ h)) hb.length_le, hf ▸ hs.1.2.1, by simp⟩,
    fun g h => Nat.lt_of_lt_of_le (hs.2 g (hg ▸ h)) hb.length_le⟩

/-- Split the code facts at an intermediate state that only appended code. -/
theorem CF.mid {i : JIn} {q : Nat} {s s1 s2 : JS} (hs1 : StW s1) (h0 : s.buf.length ≤ s1.buf.length)
    (hb : s1.buf <+: s2.buf) (hp : s2.pcMap = s1.pcMap) (hd : s2.deoptExit = s1.deoptExit)
    (he : s2.epilogue = s1.epilogue) (hf : s2.fix = s1.fix) (hfl : s2.failed = s1.failed)
    (hg : s2.guards = s1.guards) (hc : CF i q s s2) : CF i q s s1 ∧ CF i q s1 s2 :=
  CF.split h0 (Ext.app hs1 hb hp hd he hf hfl hg) hc

theorem stackOff_exec (k : Int) (i : JIn) (s : JS) :
    exec (stackOff k) i s = (((i.fc.nlocals : Int) + k) * 8, s) := rfl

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

theorem tyOk_getL {s : JS} {ls st : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : ls[j]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.ltype.getD j 0) v := by
  unfold tyOk; iintro ⟨-, -, #H⟩; iapply H $$ %j %v %h

theorem tyOk_getS {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (h : st[k]? = some v) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyV (s.stype.getD k 0) v := by
  unfold tyOk; iintro ⟨-, #H, -⟩; iapply H $$ %k %v %h

end

/-! ## The continuation of an instruction's code -/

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

section
variable [G : EngineGS] [HG : HeapGS]

/-- Falling through to the end `s` of the instruction's code with `n` stack entries. -/
def KF (ε : JEnv) (Φ : Byte → IP) (s : JS) (n : Nat) : IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
    tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }})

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

/-- The code appended between `s` and `s'` (which only appended code). -/
theorem CF.app' {i : JIn} {q : Nat} {s s' : JS} {ws : List W} (hs : StW s)
    (hb : s'.buf = s.buf ++ ws) (hf : s'.fix = s.fix) (hg : s'.guards = s.guards) (hc : CF i q s s') :
    Seg (compile i).buf s.buf.length ws := by
  intro k hk
  have := (hc.2 (s.buf.length + k) (Nat.le_add_right _ _) (by rw [hb]; simp; omega)).plain
    (fun t h => by rw [hf] at h; have := hs.1.1 _ h; simp at this; omega)
    (fun h => by rw [hg] at h; have := hs.2 _ h; omega)
  rw [this, hb]
  simp [List.getD_eq_getElem?_getD, hk]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {n : Nat}

/-- Load entry `j` of the frame. -/
theorem wp_ldF {rd j : Nat} {off : Int} (h1 : rd < 32)
    (hC : Seg (compile ε.i).buf n (ldxCode rd S1 off)) (hr : RegsOk ε x ls) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) (hjl : NLREG ≤ j ∨ ls.length ≤ j := by omega) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jRes ε Φ ls st -∗ □ valOk (ls ++ st)[j] -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode rd S1 off).length), updX (scr x S1 off) rd (ls ++ st)[j], f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  simp only [List.length_append] at hj
  ihave ⟨Hp, #Hok, Hcl⟩ := jRes_get j (by simpa using hj) hjl $$ R
  subst hoff
  have ha : x S1 + BitVec.ofInt 64 ((j : Int) * 8) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_ldx h1 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ Hp
  iapply K $$ R Hok

/-- Push onto the operand stack. -/
theorem wp_pushF {rs : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x ls)
    (hoff : off = ((ls.length + st.length : Nat) : Int) * 8) (hN : ls.length + st.length < ε.N)
    (hj' : ls.length + st.length < 2 ^ 59) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls (st ++ [x rs]) -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨⟨%w0, Hp⟩, Hcl⟩ := jRes_push hN $$ R
  subst hoff
  have ha : x S1 + BitVec.ofInt 64 (((ls.length + st.length : Nat) : Int) * 8) =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_sdx h1 h31 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ %(x rs) Hp Hv
  iapply K $$ R

/-- Overwrite entry `j` of the frame. -/
theorem wp_stF {rs j : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S1 off)) (hr : RegsOk ε x ls) (hoff : off = (j : Int) * 8)
    (hj : j < (ls ++ st).length) (hj' : j < 2 ^ 59) {ls' st' : List (BitVec 64)}
    (he : ls' ++ st' = (ls ++ st).set j (x rs) ∧ ls'.length = ls.length)
    (hjl : NLREG ≤ j ∨ ls.length ≤ j := by omega) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls' st' -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S1 off).length), scr x S1 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, ha8, haE, -⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  ihave ⟨Hp, Hcl⟩ := jRes_set j hj hjl $$ R
  subst hoff
  simp only [List.length_append] at hj
  have ha : x S1 + BitVec.ofInt 64 ((j : Int) * 8) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, ofInt_off]
  iapply (wp_sdx h1 h31 (show S1 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ %(x rs) %ls' %st' %he Hp Hv
  iapply K $$ R

/-- Load global `g`. -/
theorem wp_ldG {rd g : Nat} {off : Int} (h1 : rd < 32)
    (hC : Seg (compile ε.i).buf n (ldxCode rd S7 off)) (hr : RegsOk ε x ls) (hoff : off = (g : Int) * 8)
    (hg : g < 4096) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (∀ v, jRes ε Φ ls st -∗ □ valOk v -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode rd S7 off).length), updX (scr x S7 off) rd v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, -, -, hgl, -⟩ := hp
  ihave ⟨HG, Hcl⟩ := jRes_globals $$ R
  ihave ⟨%v, Hp, #Hok, HGc⟩ := globals_get hg $$ HG
  subst hoff
  have ha : x S7 + BitVec.ofInt 64 ((g : Int) * 8) = gVals + BitVec.ofNat 64 (8 * g) := by
    rw [hr.2.2.2.2.2.2.2.2.1, hgl, ofInt_off]; rfl
  iapply (wp_ldx h1 (show S7 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave HG := HGc $$ Hp
  ihave R := Hcl $$ HG
  iapply K $$ %v R Hok

/-- Store to global `g`. -/
theorem wp_stG {rs g : Nat} {off : Int} (h1 : rs < 32) (h31 : rs ≠ 31)
    (hC : Seg (compile ε.i).buf n (sdxCode rs S7 off)) (hr : RegsOk ε x ls) (hoff : off = (g : Int) * 8)
    (hg : g < 4096) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ □ valOk (x rs) -∗
      ▷ (jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (n + (sdxCode rs S7 off).length), scr x S7 off, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Hv K
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨-, -, -, hgl, -⟩ := hp
  ihave ⟨HG, Hcl⟩ := jRes_globals $$ R
  ihave ⟨%v, Hp, HGc⟩ := globals_put hg $$ HG
  subst hoff
  have ha : x S7 + BitVec.ofInt 64 ((g : Int) * 8) = gVals + BitVec.ofNat 64 (8 * g) := by
    rw [hr.2.2.2.2.2.2.2.2.1, hgl, ofInt_off]; rfl
  iapply (wp_sdx h1 h31 (show S7 < 32 by decide) (by decide) _ (by omega) (by omega) hC hr.1 ha
    (by bv_omega) (show rwPerm.r = true by decide) (show rwPerm.w = true by decide)) $$ Hc Hp
  iintro !> Hp
  ihave HG := HGc $$ %(x rs) Hp Hv
  ihave R := Hcl $$ HG
  iapply K $$ R

end

section
variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem exec_GET_LOCAL_R (pc d : Nat) (i : JIn) (s : JS) (hl : i.fc.u16 (pc+1) < NLREG)
    (o3 : -2^63 ≤ ((i.fc.nlocals : Int) + d) * 8) (o4 : ((i.fc.nlocals : Int) + d) * 8 < 2^63) :
    exec (genInsn pc Op.GET_LOCAL d) i s = (0, { s with
      buf := s.buf ++ sdxCode (locReg (i.fc.u16 (pc+1))) S1 (((i.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d (s.ltype.getD (i.fc.u16 (pc+1)) 0), ssrc := s.ssrc.set d (i.fc.u16 (pc+1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, hl,
    exec_SDX (locReg_lt _) (show S1 < 32 by decide) _ o3 o4]

omit G HG in
theorem exec_GET_LOCAL (pc d : Nat) (i : JIn) (s : JS) (hl : NLREG ≤ i.fc.u16 (pc+1)) (o1 : -2^63 ≤ localOff (i.fc.u16 (pc+1)))
    (o2 : localOff (i.fc.u16 (pc+1)) < 2^63)
    (o3 : -2^63 ≤ ((i.fc.nlocals : Int) + d) * 8) (o4 : ((i.fc.nlocals : Int) + d) * 8 < 2^63) :
    exec (genInsn pc Op.GET_LOCAL d) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (localOff (i.fc.u16 (pc+1))) ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d (s.ltype.getD (i.fc.u16 (pc+1)) 0), ssrc := s.ssrc.set d (i.fc.u16 (pc+1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, Nat.not_lt.2 hl,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ o3 o4]

theorem wp_GET_LOCAL {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)}
    {pc q : Nat} {s : JS} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hj : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.GET_LOCAL st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hN : ls.length + st.length < ε.N := by omega
  generalize hjd : ε.i.fc.u16 (pc + 1) = j at hj hc ⊢
  have hN61 : ε.N < 2 ^ 61 := by omega
  have o1 : -2^63 ≤ localOff j := by simp only [localOff]; omega
  have o2 : localOff j < 2^63 := by simp only [localOff]; omega
  have o3 : -2^63 ≤ ((ε.i.fc.nlocals : Int) + st.length) * 8 := by omega
  have o4 : ((ε.i.fc.nlocals : Int) + st.length) * 8 < 2^63 := by omega
  by_cases hl : j < NLREG
  · rw [exec_GET_LOCAL_R pc st.length ε.i s (hjd ▸ hl) o3 o4, hjd] at hc ⊢
    have hC := CF.app' hs (ws := sdxCode (locReg j) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
      (by simp) (by rfl) (by rfl) hc
    ihave ⟨R, #Hl⟩ := jRes_valL $$ R
    have hjlt : j < (ls ++ st).length := by simp; omega
    have hvj : (ls ++ st)[j]'hjlt = ls[j] := List.getElem_append_left hj
    have hxv : x (locReg j) = (ls ++ st)[j]'hjlt := by
      rw [hvj]; exact hr.2.2.2.2.2.2.2.2.2.2 j ls[j] hl (List.getElem?_eq_getElem hj)
    have hlj : ls[j]? = some ((ls ++ st)[j]'hjlt) := by rw [hvj]; exact List.getElem?_eq_getElem hj
    ihave #Hok : □ valOk (x (locReg j)) $$ [Hl]
    · rw [hxv]; imodintro; iapply Hl $$ %j %_ %hlj
    iapply (wp_pushF (rs := locReg j) (locReg_lt j) (by rcases locReg_cases hl with e | e | e | e | e <;> rw [e] <;> decide)
      hC hr (by push_cast; omega) hN (by omega)) $$ Hj R Hok
    iintro !> R
    ihave %hsrc := tyOk_src $$ Ht
    ihave #Hty := tyOk_getL (st := st) hlj $$ Ht
    rw [hxv]
    unfold KF
    simp only [List.length_append]
    iapply K $$ %(scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
      %f %ls %(st ++ [(ls ++ st)[j]'hjlt]) %⟨hr.scr _ _, hf, hls, by simp⟩ [] R HV
    iapply (tyOk_mono (s := s) (s.ltype.getD j 0) ((ls ++ st)[j]'hjlt)
      (src_push (s := s) (r := (j : Int)) (by rfl) (fun _ => by simpa using hlj) hsrc)
      (wit_push (s := s) (by rfl)) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
    iframe Ht Hty
  rw [exec_GET_LOCAL pc st.length ε.i s (hjd ▸ by omega) (hjd ▸ o1) (hjd ▸ o2) o3 o4, hjd] at hc ⊢
  obtain ⟨c1, c2⟩ := CF.mid (s := s) (s1 := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) })
    (StW.app hs (List.prefix_append _ _) rfl rfl) (by simp) (by exact List.prefix_append _ _)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hc
  obtain ⟨c2, -⟩ := CF.mid
    (s1 := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) ++ sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) })
    (StW.app hs (by rw [List.append_assoc]; exact List.prefix_append _ _) rfl rfl) (by simp)
    (by exact List.prefix_refl _)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) c2
  have hj' : j < (ls ++ st).length := by simp; omega
  ihave ⟨Hp, #Hok, Hcl⟩ := jRes_get j hj' (by omega) $$ R
  have ha : x S1 + BitVec.ofInt 64 (localOff j) = ε.a + BitVec.ofNat 64 (8 * j) := by
    rw [hr.2.2.1, localOff, ofInt_off]
  iapply (wp_LDX (rd := T0) (base := S1) (s := s) (by decide) (by decide) (by decide) o1 o2 hr.1 hs
    (by rw [exec_LDX (by decide) (by decide) _ o1 o2]; exact c1) ha (by bv_omega) (by decide)) $$ Hc Hp
  iintro !> Hp
  ihave R := Hcl $$ Hp
  ihave %hsrc := tyOk_src $$ Ht
  have hvj : (ls ++ st)[j] = ls[j] := List.getElem_append_left hj
  have hlj : ls[j]? = some (ls ++ st)[j] := by rw [hvj]; exact List.getElem?_eq_getElem hj
  ihave #Hty := tyOk_getL (st := st) hlj $$ Ht
  rw [exec_LDX (by decide) (by decide) _ o1 o2]
  have hr1 : RegsOk ε (updX (scr x S1 (localOff j)) T0 (ls ++ st)[j]) ls := (hr.scr _ _).upd (by decide) _
  ihave ⟨⟨%w0, Hp⟩, Hcl⟩ := jRes_push hN $$ R
  have ha2 : updX (scr x S1 (localOff j)) T0 (ls ++ st)[j] S1 +
      BitVec.ofInt 64 (((ε.i.fc.nlocals : Int) + st.length) * 8) =
      ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [hr1.2.2.1, show ((ε.i.fc.nlocals : Int) + st.length) = ((ls.length + st.length : Nat) : Int) by
      push_cast; omega, ofInt_off]
  iapply (wp_SDX (rd := T0) (base := S1) (s := { s with buf := s.buf ++ ldxCode T0 S1 (localOff j) })
    (by decide) (by decide) (by decide) (by decide) o3 o4 hr1.1 (StW.app hs (List.prefix_append _ _) rfl rfl)
    (by rw [exec_SDX (by decide) (by decide) _ o3 o4]; exact c2) ha2 (by bv_omega) (by decide) (by decide))
    $$ Hc Hp
  iintro !> Hp
  rw [updX_same _ _ _ (by decide)]
  ihave R := Hcl $$ %((ls ++ st)[j]) Hp Hok
  rw [exec_SDX (by decide) (by decide) _ o3 o4]
  unfold KF
  iapply K $$ %(scr (updX (scr x S1 (localOff j)) T0 (ls ++ st)[j]) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    %f %ls %(st ++ [(ls ++ st)[j]]) %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.ltype.getD j 0) ((ls ++ st)[j])
    (src_push (s := s) (r := (j : Int)) (by rfl) (fun _ => by simpa using hlj) hsrc)
    (wit_push (s := s) (by rfl)) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

end

/-! ## The code of the simple instructions -/

theorem loadStack_exec (rd : Nat) (k : Int) (i : JIn) (s : JS) :
    exec (loadStack rd k) i s = exec (LDX rd S1 (((i.fc.nlocals : Int) + k) * 8)) i s := by
  simp [loadStack, exec_bind, stackOff_exec]

theorem u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  have h1 : m.byte j < 256 := by unfold FnCode.byte; exact (m.code.getD j 0).isLt
  have h2 : m.byte (j + 1) < 256 := by unfold FnCode.byte; exact (m.code.getD (j + 1) 0).isLt
  unfold FnCode.u16; omega

section
variable (pc n : Nat) (i : JIn) (s : JS)

theorem exec_POP : exec (genInsn pc Op.POP n) i s = (0, s) := by
  simp +decide [genInsn, exec_bind, exec_map]

theorem exec_DUP (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.DUP (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 1)) * 8),
      stype := s.stype.set (n + 1) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 1) (s.ssrc.getD n (-1)) }) := by
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 1)) * 8)
      (by omega) (by omega)]

theorem exec_DUP2 (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.DUP2 (n + 2 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 2)) * 8) ++
        ldxCode T0 S1 (((i.fc.nlocals : Int) + (n + 1)) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + (n + 2 + 1)) * 8),
      stype := (s.stype.set (n + 2) (s.stype.getD n 0)).set (n + 3) (s.stype.getD (n + 1) 0),
      ssrc := (s.ssrc.set (n + 2) (s.ssrc.getD n (-1))).set (n + 3) (s.ssrc.getD (n + 1) (-1)) }) := by
  have e1 : ((n : Int) + 2).toNat = n + 2 := by omega
  have e2 : ((n : Int) + 2 + 1).toNat = n + 3 := by omega
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    show (n : Int) + 2 - 1 = n + 1 by omega, e1, e2, List.getElem?_set_ne (show n + 2 ≠ n + 1 by omega),
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 2)) * 8)
      (by omega) (by omega),
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 1)) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + (n + 2 + 1)) * 8)
      (by omega) (by omega)]

theorem exec_SET_LOCAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_LOCAL (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ (if i.fc.u16 (pc + 1) < NLREG then
          ldxCode (locReg (i.fc.u16 (pc + 1))) S1 (((i.fc.nlocals : Int) + n) * 8)
        else ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++ sdxCode T0 S1 (localOff (i.fc.u16 (pc + 1)))),
      ssrc := (List.range s.ssrc.length).map fun k =>
        if k < n ∧ s.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s.ssrc.getD k (-1),
      ltype := s.ltype.set (i.fc.u16 (pc + 1)) (s.stype.getD n 0) }) := by
  have := u16_lt i.fc (pc + 1)
  by_cases hl : i.fc.u16 (pc + 1) < NLREG
  · simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec, hl,
      exec_LDX (locReg_lt _) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
        (by omega) (by omega)]
  · simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec, hl,
      exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
        (by omega) (by omega),
      exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (localOff (i.fc.u16 (pc + 1)))
        (by unfold localOff; omega) (by unfold localOff; omega)]

theorem exec_GET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.GET_GLOBAL n) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) ++
        sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n AT_UNKNOWN, ssrc := s.ssrc.set n (-1) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, storeStack,
    exec_LDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]

theorem exec_SET_GLOBAL (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.SET_GLOBAL (n + 1 : Nat)) i s = (0, { s with
      buf := s.buf ++ ldxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8) ++
        sdxCode T0 S7 ((i.fc.u16 (pc + 1) : Int) * 8) }) := by
  have := u16_lt i.fc (pc + 1)
  simp +decide [genInsn, exec_bind, exec_map, stackOff_exec, loadStack_exec,
    exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    exec_SDX (show T0 < 32 by decide) (show S7 < 32 by decide) ((i.fc.u16 (pc + 1) : Int) * 8)
      (by omega) (by omega)]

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

theorem wp_POP {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.POP (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  rw [exec_POP]
  ihave R := jRes_pop $$ R
  ihave #Ht := tyOk_pop $$ Ht
  unfold KF
  iapply K $$ %x %f %ls %st %⟨hr, hf, hls, rfl⟩ Ht R HV

theorem wp_DUP {n : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 1) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.DUP st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hN : ls.length + st.length < ε.N := by omega
  rw [hn, exec_DUP pc n ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + n) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  have hj : ε.i.fc.nlocals + n < (ls ++ st).length := by simp; omega
  iapply (wp_ldF (ls := ls) (st := st) (j := ε.i.fc.nlocals + n) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) hj (by omega)) $$ Hj R
  iintro !> R #Hv
  have hval : (ls ++ st)[ε.i.fc.nlocals + n] = st[n] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hsn : st[n]? = some (ls ++ st)[ε.i.fc.nlocals + n] := by rw [hval]; simp
  generalize (ls ++ st)[ε.i.fc.nlocals + n] = v at hsn ⊢
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v) ls :=
    (hr.scr _ _).upd (by decide) _
  have hx : updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v T0 = v := updX_same _ _ _ (by decide)
  have tv : (□ valOk v : IP) ⊢ □ valOk (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v T0) := by
    rw [hx]
  ihave #Hv := tv $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls, hn]; push_cast; omega) hN (by omega)) $$ Hj R Hv
  iintro !> R
  rw [hx]
  ihave %hsrc := tyOk_src $$ Ht
  ihave #Hty := tyOk_getS (ls := ls) hsn $$ Ht
  unfold KF
  simp only [List.length_append, Nat.add_assoc]
  iapply K $$ %(scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 v) S1
      (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) %f %ls %(st ++ [v]) %⟨hr1.scr _ _, hf, hls, by simp [hn]⟩ [] R HV
  iapply (tyOk_mono (s := s) (s.stype.getD n 0) v
    (src_push (s := s) (r := s.ssrc.getD n (-1)) (by simp [hn])
      (fun h0 => by rw [← hsrc n (by omega) h0]; exact hsn) hsrc)
    (wit_push (s := s) (by simp [hn])) (fun j' v h => .inl (wit_keepL (by rfl) j' v h)))
  iframe Ht Hty

theorem tyOk_congr {s s' : JS} {ls st : List (BitVec 64)} (hT : s'.stype = s.stype)
    (hS : s'.ssrc = s.ssrc) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls st := by
  unfold tyOk; rw [hT, hS, hL]

theorem valOk_updX {x : Nat → BitVec 64} {r : Nat} {v : BitVec 64} (h : r ≠ 0) :
    (□ valOk v : IP) ⊢ □ valOk (updX x r v r) := by
  rw [updX_same _ _ _ h]

theorem tyOk_dup {s s' : JS} {ls st : List (BitVec 64)} {k : Nat} {w : BitVec 64} (hk : st[k]? = some w)
    (hT : s'.stype = s.stype.set st.length (s.stype.getD k 0))
    (hS : s'.ssrc = s.ssrc.set st.length (s.ssrc.getD k (-1))) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls (st ++ [w]) := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  have hkl : k < st.length := by
    rcases Nat.lt_or_ge k st.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  ihave #Hty := tyOk_getS (ls := ls) hk $$ Ht
  iapply (tyOk_mono (s := s) (s.stype.getD k 0) w
    (src_push hS (fun h0 => by rw [← hsrc k hkl h0]; exact hk) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  iframe Ht Hty

theorem tyOk_pushU {s s' : JS} {ls st : List (BitVec 64)} {w : BitVec 64}
    (hT : s'.stype = s.stype.set st.length AT_UNKNOWN)
    (hS : s'.ssrc = s.ssrc.set st.length (-1)) (hL : s'.ltype = s.ltype) :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls (st ++ [w]) := by
  iintro #Ht
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono (s := s) AT_UNKNOWN w
    (src_push hS (fun h0 => by omega) hsrc)
    (wit_push hT) (fun j' v h => .inl (wit_keepL hL j' v h)))
  isplit
  · iexact Ht
  · iapply tyV_unknown

theorem wp_DUP2 {n : Nat} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hn : st.length = n + 2) (hms : st.length + 1 < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.DUP2 st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.DUP2 st.length) ε.i s).2 (st.length + 2) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [hn, exec_DUP2 pc n ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + n) * 8) ++
    (sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 2)) * 8) ++
    (ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + (n + 2 + 1)) * 8)))) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, hC⟩ := Seg.append.1 hC
  obtain ⟨c2, hC⟩ := Seg.append.1 hC
  obtain ⟨c3, c4⟩ := Seg.append.1 hC
  -- first copy
  iapply (wp_ldF (ls := ls) (st := st) (j := ε.i.fc.nlocals + n) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + n < (ls ++ st).length := by simp; omega
  have hsa : st[n]? = some (ls ++ st)[ε.i.fc.nlocals + n] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ st)[ε.i.fc.nlocals + n] = a at hsa ⊢
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) ls :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls, hn]; push_cast; omega) (by omega) (by omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  -- second copy
  have hr2 := hr1.scr S1 (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)
  iapply (wp_ldF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + (n + 1)) (show T0 < 32 by decide) c3 hr2
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj2 : ε.i.fc.nlocals + (n + 1) < (ls ++ (st ++ [a])).length := by simp; omega
  have hsb : (st ++ [a])[n + 1]? = some (ls ++ (st ++ [a]))[ε.i.fc.nlocals + (n + 1)] := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hsb' : st[n + 1]? = (st ++ [a])[n + 1]? := by rw [List.getElem?_append_left (by omega)]
  generalize (ls ++ (st ++ [a]))[ε.i.fc.nlocals + (n + 1)] = b at hsb ⊢
  have hr3 : RegsOk ε (updX (scr (scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) S1
      (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)) S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8)) T0 b) ls :=
    (hr2.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr (scr (updX (scr x S1 (((ε.i.fc.nlocals : Int) + n) * 8)) T0 a) S1
      (((ε.i.fc.nlocals : Int) + (n + 2)) * 8)) S1 (((ε.i.fc.nlocals : Int) + (n + 1)) * 8))
    (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st ++ [a]) (show T0 < 32 by decide) (by decide) c4 hr3
    (by simp only [List.length_append, List.length_singleton]; rw [hls, hn]; push_cast; omega)
    (by simp; omega) (by simp; omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  ihave #Ht1 := tyOk_dup (s := s) (s' := { s with stype := s.stype.set (n + 2) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 2) (s.ssrc.getD n (-1)) }) (ls := ls) hsa (by simp [hn]) (by simp [hn]) rfl $$ Ht
  unfold KF
  simp only [List.length_append, Nat.add_assoc]
  iapply K $$ %_ %f %ls %(st ++ [a] ++ [b]) %⟨hr3.scr _ _, hf, hls, by simp [hn]⟩ [] R HV
  iapply (tyOk_dup (k := n + 1) (by rw [← hsb', hsb'.trans hsb])
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set])
    (by simp [hn, List.getD_eq_getElem?_getD, List.getElem?_set]) (by rfl)) $$ Ht1

theorem wp_GET_GLOBAL (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.GET_GLOBAL st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [exec_GET_GLOBAL pc st.length ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8) ++
    sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldG (ls := ls) (st := st) (show T0 < 32 by decide) c1 hr rfl hg) $$ Hj R
  iintro !> %v R #Hv
  have hr1 : RegsOk ε (updX (scr x S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) T0 v) ls :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
    (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R Hv
  iintro !> R
  rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [v]) %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushU (by rfl) (by rfl) (by rfl)) $$ Ht

theorem wp_SET_GLOBAL {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hg : ε.i.fc.u16 (pc + 1) < 4096) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.SET_GLOBAL (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [List.length_append, List.length_singleton, exec_SET_GLOBAL pc st.length ε.i s (by omega)] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    sdxCode T0 S7 ((ε.i.fc.u16 (pc + 1) : Int) * 8)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) T0 w) ls :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_stG (ls := ls) (st := st ++ [w]) (show T0 < 32 by decide) (by decide) c2 hr1 rfl hg) $$ Hj R Hv
  iintro !> R
  ihave R := jRes_pop $$ R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %st %⟨hr1.scr _ _, hf, hls, rfl⟩ [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iapply tyOk_pop $$ Ht

end

theorem src_setL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {u : Nat}
    (hS : s'.ssrc = (List.range s.ssrc.length).map fun k =>
        if k < st.length ∧ s.ssrc.getD k (-1) = (u : Int) then -1 else s.ssrc.getD k (-1))
    (h : SrcOk s ls (st ++ [v])) : SrcOk s' (ls.set u v) st := by
  intro k hk h0
  have hg : ∀ (L : Nat) (g : Nat → Int), ((List.range L).map g).getD k (-1) = if k < L then g k else -1 := by
    intro L g; by_cases h : k < L <;> simp [List.getD_eq_getElem?_getD, h]
  rw [hS, hg] at h0 ⊢
  by_cases hkl : k < s.ssrc.length
  · rw [if_pos hkl] at h0 ⊢
    by_cases hu : s.ssrc.getD k (-1) = (u : Int)
    · rw [if_pos ⟨hk, hu⟩] at h0; omega
    · rw [if_neg (fun h => hu h.2)] at h0 ⊢
      rw [List.getElem?_set_ne (by omega)]
      have := h k (by simp; omega) h0
      rwa [List.getElem?_append_left hk] at this
  · rw [if_neg hkl] at h0; omega

theorem wit_setL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {u : Nat}
    (hL : s'.ltype = s.ltype.set u (s.stype.getD st.length 0)) :
    ∀ j w, (ls.set u v)[j]? = some w → Wit s ls (st ++ [v]) (s'.ltype.getD j 0) w := by
  intro j w h
  rw [hL]
  by_cases hj : j = u
  · subst hj
    have hu : j < ls.length := by
      rcases Nat.lt_or_ge j ls.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    rw [List.getElem?_set_self hu] at h; cases h
    rcases getD_set_self s.ltype j (s.stype.getD st.length 0) 0 with e | e <;> rw [e]
    · right; left; exact ⟨st.length, by simp, rfl⟩
    · left; rfl
  · rw [List.getElem?_set_ne (Ne.symm hj)] at h
    right; right
    exact ⟨j, h, by simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]⟩

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem wp_SET_LOCAL {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hu : ε.i.fc.u16 (pc + 1) < ls.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.SET_LOCAL (st ++ [v]).length) ε.i s).2 st.length -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [List.length_append, List.length_singleton, exec_SET_LOCAL pc st.length ε.i s (by omega)] at hc ⊢
  generalize ε.i.fc.u16 (pc + 1) = u at hu hc ⊢
  by_cases hl : u < NLREG
  · simp only [hl, if_true] at hc ⊢
    have hC := CF.app' hs (ws := ldxCode (locReg u) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
      (by simp) (by rfl) (by rfl) hc
    iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (locReg_lt u) hC hr
      (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
    iintro !> R #Hv
    have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length]'(by simp; omega) = v := by
      rw [List.getElem_append_right (by omega)]; simp [hls]
    rw [hval]
    ihave R := jRes_pop $$ R
    ihave R := jRes_setR (u := u) hl v $$ [R Hv]
    · iframe R; iexact Hv
    ihave %hsrc := tyOk_src $$ Ht
    unfold KF
    simp only [List.length_append]
    iapply K $$ %_ %f %(ls.set u v) %st %⟨(hr.scr _ _).setR hl v, hf, by simp [hls], rfl⟩ [] R HV
    iapply (tyOk_mono0 (s := s) (ls := ls) (st := st ++ [v]) (src_setL (by rfl) hsrc)
      (by exact fun k v h => wit_pop k v h) (wit_setL (by rfl))) $$ Ht
  simp only [hl, if_false] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    sdxCode T0 S1 (localOff u)) (by simp) (by rfl) (by rfl) hc
  obtain ⟨c1, c2⟩ := Seg.append.1 hC
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show T0 < 32 by decide) c1 hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) T0 w) ls :=
    (hr.scr _ _).upd (by decide) _
  ihave #Hv := valOk_updX (x := scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (show T0 ≠ 0 by decide) $$ Hv
  iapply (wp_stF (ls := ls) (st := st ++ [w]) (j := u) (show T0 < 32 by decide) (by decide) c2 hr1
    (by simp only [localOff]) (by simp; omega) (by omega) (ls' := ls.set u w) (st' := st ++ [w])
    ⟨by rw [updX_same _ _ _ (show T0 ≠ 0 by decide), List.set_append_left _ _ hu], by simp⟩) $$ Hj R Hv
  iintro !> R
  ihave R := jRes_pop $$ R
  ihave %hsrc := tyOk_src $$ Ht
  unfold KF
  simp only [List.length_append]
  rw [Nat.add_assoc]
  iapply K $$ %_ %f %(ls.set u w) %st %⟨(hr1.scr _ _).setM (by omega) w, hf, by simp [hls], rfl⟩ [] R HV
  iapply (tyOk_mono0 (s := s) (ls := ls) (st := st ++ [w]) (src_setL (by rfl) hsrc)
    (by exact fun k v h => wit_pop k v h) (wit_setL (by rfl))) $$ Ht

end

/-! ## Lifting the emitter rules to code segments -/

/-- A compiler state whose code is the first `n` words of `C`. -/
def jsAt (C : List W) (n : Nat) : JS :=
  ⟨C.take n, [], [], 0, 0, [], 0, [], [], [], false⟩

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

section
variable (pc n : Nat) (i : JIn) (s : JS)

theorem exec_CONST_int {v : BitVec 64} (hv : i.consts.getD (i.fc.u16 (pc + 1)) 0 = v)
    (hn : i.fc.nlocals + n < 2 ^ 40) (h : v >>> 48 = 0xFFF9#64) :
    exec (genInsn pc Op.CONST n) i s = (0, { s with
      buf := s.buf ++ liCode T0 (v.setWidth 32).toInt ++ boxW ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n AT_INT, ssrc := s.ssrc.set n (-1) }) := by
  have r := BitVec.toInt_lt (x := v.setWidth 32)
  have r' := BitVec.le_toInt (x := v.setWidth 32)
  simp only [genInsn, exec_bind, exec_read, hv]
  simp +decide only [h, if_true, if_false]
  rw [if_neg (by simp)]
  simp only [exec_bind, exec_LI (show T0 < 32 by decide) (v.setWidth 32).toInt (by omega) (by omega), boxInt,
    SLLI_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    SRLI_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    OR_eq (show T0 < 32 by decide) (show T0 < 32 by decide) (show S2 < 32 by decide), exec_put,
    storeStack, stackOff_exec, exec_modify, exec_pure,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]
  simp [boxW]

theorem exec_CONST_other {v : BitVec 64} (hv : i.consts.getD (i.fc.u16 (pc + 1)) 0 = v)
    (hn : i.fc.nlocals + n < 2 ^ 40) (h : ¬ v >>> 48 = 0xFFF9#64) :
    exec (genInsn pc Op.CONST n) i s = (0, { s with
      buf := s.buf ++ liCode T0 v.toInt ++ sdxCode T0 S1 (((i.fc.nlocals : Int) + n) * 8),
      stype := s.stype.set n (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
        else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN),
      ssrc := s.ssrc.set n (-1) }) := by
  have r := BitVec.toInt_lt (x := v)
  have r' := BitVec.le_toInt (x := v)
  simp only [genInsn, exec_bind, exec_read, hv]
  simp +decide only [h, if_true, if_false]
  rw [if_neg (by simp)]
  simp only [exec_bind, exec_LI (show T0 < 32 by decide) v.toInt (by omega) (by omega),
    storeStack, stackOff_exec, exec_modify, exec_pure,
    exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega)]
  simp

end

/-! ### CONST -/

section
variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem Seg.lt {C : List W} {n : Nat} {w : W} {ws : List W} (h : Seg C n (w :: ws)) : n < C.length := by
  have := (Seg.cons.1 h).1
  exact (List.getElem?_eq_some_iff.1 this).1

omit HG in
theorem wp_boxW {i : JIn} {E : CoPset} {B : Addr} {n : Nat} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hC : Seg (compile i).buf n boxW) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 3), updX x T0 (((x T0 <<< 32) >>> 32) ||| x S2), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h1 := Seg.cons.1 hC
  have h2 := Seg.cons.1 h1.2
  have c1 : Seg (compile i).buf n [(Instr.slli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h1.1, fun _ h => by simp at h⟩
  have c2 : Seg (compile i).buf (n + 1) [(Instr.srli (rg T0) (rg T0) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h2.1, fun _ h => by simp at h⟩
  have c3 : Seg (compile i).buf (n + 1 + 1) [(Instr.or (rg T0) (rg T0) (rg S2)).encode] := h2.2
  have t3 : T0 < 32 := by decide
  have tS : S2 < 32 := by decide
  have hsh : (0 : Int) ≤ 32 ∧ (32 : Int) < 64 := by decide
  iintro #Hc H
  iapply (wp_seg (x' := updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SLLI_eq t3 t3 hsh, exec_put])
    (fun s hs hc => wp_SLLI t3 t3 hsh hs hc) c1 (Nat.le_of_lt (Seg.lt hC))) $$ Hc
  inext
  iapply (wp_seg (x' := updX (updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) T0
      ((updX x T0 (x T0 <<< (BitVec.ofInt 6 32))) T0 >>> (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SRLI_eq t3 t3 hsh, exec_put])
    (fun s hs hc => wp_SRLI t3 t3 hsh hs hc) c2 (Nat.le_of_lt (Seg.lt h1.2))) $$ Hc
  inext
  iapply (wp_seg (fun s => by rw [OR_eq t3 t3 tS, exec_put])
    (fun s hs hc => wp_OR t3 t3 tS hs hc) c3 (Nat.le_of_lt (Seg.lt h2.2))) $$ Hc
  have e : updX (updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32)) T0
              ((updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                  (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32) T0) |||
                (updX (updX x T0 (x T0 <<< BitVec.ofInt 6 32)) T0
                  (updX x T0 (x T0 <<< BitVec.ofInt 6 32) T0 >>> BitVec.ofInt 6 32) S2)) =
      updX x T0 (((x T0 <<< 32) >>> 32) ||| x S2) := by
    funext r; simp [updX, T0, S2]; split <;> rfl
  simp only [e, List.length_singleton, show n + 1 + 1 + 1 = n + 3 by omega]
  iexact H

variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- The constant `u` of the compiled function is a valid value. -/
theorem jRes_const {u : Nat} {v : BitVec 64} (hu : u < ε.i.fc.nconsts) (hv : ε.i.consts.getD u 0 = v) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗ jRes ε Φ ls st ∗ □ valOk v := by
  iintro #Hj R
  ihave %hp := jCtx_pure $$ Hj
  unfold jCtx; icases Hj with ⟨%hc, -, #Ho, -⟩
  ihave %hfn := objAt_fn $$ Ho
  unfold jRes jResM vmWorld
  icases R with ⟨%lm, %hlm, ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, #Hl⟩
  ihave ⟨HW, #Hcs⟩ := rtWorld_consts $$ Ho HW
  isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HG HJ HD HK]
  · iexists lm
    isplitr; · ipureintro; exact hlm
    isplitl [Hw Hs F0 F8 F16 F24 Hv Hsl HW HG HJ HD HK]
    · isplitl []; · ipureintro; exact h
      iframe
    iexact Hl
  have hl : u < ε.fi.consts.length := by rw [hfn.2.2.1, ← hc.2.1]; exact hu
  have he : ε.fi.consts[u] = v := by
    rw [← hv, hc.2.2.1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [← he]
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hl)) $$ Hcs

theorem tyV_triv {t : Nat} {w : BitVec 64} (ht : t ≠ AT_ARRAY) (hb : t = AT_BOOL → w = V_TRUE ∨ w = V_FALSE) :
    ⊢ tyV (G := G) (HG := HG) t w := by
  unfold tyV; simp [if_neg ht]; iintro; ipureintro; exact ⟨trivial, hb⟩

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

omit G HG in
theorem isNum_box (a : BitVec 64) : IsNum (((a <<< 32) >>> 32) ||| INT_BOX) := by
  right; unfold INT_BOX; bv_decide

omit G HG in
theorem constTy_arr (v : BitVec 64) : (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
    else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN) ≠ AT_ARRAY := by
  repeat' split
  all_goals decide

omit G HG in
theorem constTy_bool (v : BitVec 64) : (if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
    else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN) = AT_BOOL → v = V_TRUE ∨ v = V_FALSE := by
  repeat' split
  all_goals simp_all [AT_BOOL, AT_DOUBLE, AT_UNKNOWN]

theorem wp_CONST (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hu : ε.i.fc.u16 (pc + 1) < ε.i.fc.nconsts) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Op.CONST st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc Op.CONST st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨v, hv⟩ : ∃ v, ε.i.consts.getD (ε.i.fc.u16 (pc + 1)) 0 = v := ⟨_, rfl⟩
  ihave ⟨R, #Hk⟩ := jRes_const hu hv $$ Hj R
  by_cases h : v >>> 48 = 0xFFF9#64
  · rw [exec_CONST_int pc st.length ε.i s hv (by omega) h] at hc ⊢
    have r := BitVec.toInt_lt (x := v.setWidth 32)
    have r' := BitVec.le_toInt (x := v.setWidth 32)
    have hC := CF.app' hs (ws := liCode T0 (v.setWidth 32).toInt ++ boxW ++
      sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
    obtain ⟨c12, c3⟩ := Seg.append.1 hC
    obtain ⟨c1, c2⟩ := Seg.append.1 c12
    iapply (wp_li (show T0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
    inext
    iapply (wp_boxW c2) $$ Hc
    inext
    have hr1 := (hr.upd (j := T0) (by decide) (BitVec.ofInt 64 (v.setWidth 32).toInt)).upd (j := T0) (by decide)
      (((updX x T0 (BitVec.ofInt 64 (v.setWidth 32).toInt)) T0 <<< 32 >>> 32) |||
        (updX x T0 (BitVec.ofInt 64 (v.setWidth 32).toInt)) S2)
    rw [show s.buf.length + (liCode T0 (v.setWidth 32).toInt ++ boxW).length =
      s.buf.length + (liCode T0 (v.setWidth 32).toInt).length + 3 by simp [boxW]; omega] at c3
    iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c3 hr1
      (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R
    · unfold valOk; ileft; ipureintro
      rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
      simp only [updX, show S2 = T0 ↔ False by decide, false_and, if_false, hr.2.2.2.1]
      exact isNum_box _
    iintro !> R
    unfold KF
    simp only [List.length_append, Nat.add_assoc, boxW, List.length_cons, List.length_nil, Nat.zero_add,
      show ∀ k, 1 + (1 + (1 + k)) = 3 + k from fun k => by omega]
    iapply K $$ %_ %f %ls %_ %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (by rfl) (by rfl) (by rfl))
    isplit
    · iexact Ht
    · iapply tyV_triv (by decide) (fun h => absurd h (by decide))
  · rw [exec_CONST_other pc st.length ε.i s hv (by omega) h] at hc ⊢
    have r := BitVec.toInt_lt (x := v)
    have r' := BitVec.le_toInt (x := v)
    have hC := CF.app' hs (ws := liCode T0 v.toInt ++
      sdxCode T0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) hc
    obtain ⟨c1, c2⟩ := Seg.append.1 hC
    iapply (wp_li (show T0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
    inext
    rw [BitVec.ofInt_toInt]
    have hr1 := hr.upd (j := T0) (by decide) v
    ihave #Hv := valOk_updX (x := x) (show T0 ≠ 0 by decide) $$ Hk
    iapply (wp_pushF (ls := ls) (st := st) (show T0 < 32 by decide) (by decide) c2 hr1
      (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R Hv
    iintro !> R
    rw [updX_same _ _ _ (show T0 ≠ 0 by decide)]
    unfold KF
    simp only [List.length_append, Nat.add_assoc]
    iapply K $$ %_ %f %ls %_ %⟨hr1.scr _ _, hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (by rfl) (by rfl) (by rfl))
    isplit
    · iexact Ht
    · iapply tyV_triv (constTy_arr v) (constTy_bool v)
end

/-! ### Deoptimization without feedback, `JMP` -/

theorem exec_NOFB {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h : collectsFeedback op ∧ fbAt i pc = 0) :
    exec (genInsn pc op d) i s = (0, (exec (deoptIf BEQ ZERO ZERO) i s).2) := by
  simp only [genInsn, exec_bind, exec_read]
  rw [if_pos h]
  simp [exec_map]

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

/-- The code of the bytecode `t` (a jump target, so no type information is needed). -/
def KJ (ε : JEnv) (Φ : Byte → IP) (t : Nat) : IP := iprop(
  ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜RegsOk ε x ls ∧ FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ ε.i.fc.depthAt t = st.length ∧
      0 ≤ (loopEnd ε.i).pcMap.getD t (-1)⌝ -∗
    jRes ε Φ ls st -∗ ▷ VC -∗ WP (AExpr.run ⟨ipc ε.B (lab ε.i t), x, f⟩) {{ Φ }})

/-- An instruction without feedback deoptimizes. -/
theorem wp_NOFB {op : Nat} {d : Int} (h : collectsFeedback op ∧ fbAt ε.i pc = 0) (hr : RegsOk ε x ls)
    (hf : FKeep ε.f0 f) (hs : StW s) (hc : CF ε.i q s (exec (genInsn pc op d) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op d) ε.i s).2 ls st -∗ jRes ε Φ ls st -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [exec_NOFB h] at hc ⊢
  iintro #Hj D R
  ihave #Hc := jCtx_code $$ Hj
  have hg : (exec (deoptIf BEQ ZERO ZERO) ε.i s).2.guards ≠ [] := by
    by_cases h64 : s.guards.length = 64
    · exfalso; have := hc.1; simp [deoptIf, exec_bind, h64, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ h64]; simp
  iapply (wp_deoptIf (x := x) (f := f) (show ZERO < 32 by decide) (show ZERO < 32 by decide)
    (by unfold BrF3; decide) hs hc) $$ Hc
  iintro !>
  simp only [brCond, BEQ, beq_self_eq_true, if_true]
  unfold KD; iapply D $$ %hg %x %f %⟨hr, hf⟩ R

/-- `JMP t`. -/
theorem wp_JMP (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hc : CF ε.i q s (exec (genInsn pc Op.JMP st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ▷ KJ ε Φ (ε.i.fc.u16 (pc + 1)) -∗ jRes ε Φ ls st -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [exec_JMP] at hc
  have hpm : 0 ≤ (loopEnd ε.i).pcMap.getD (ε.i.fc.u16 (pc + 1)) (-1) := by
    have hc' := hc; rw [exec_jumpToPc] at hc'
    exact ((hc'.2 s.buf.length (Nat.le_refl _) (by simp)).2.1 _ (by simp)).1
  iintro #Hj K R #HV
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_jumpToPc hc) $$ Hc
  iintro !>
  unfold KJ; iapply K $$ %x %f %ls %st %⟨hr, hf, hls, hd, hpm⟩ R
  iintro !>; iexact HV

end

/-! ### `RETURN` -/

/-- `sd a0, 24(s5); addi a0, zero, 0`. -/
def retW : List W :=
  [(Instr.sd (rg S5) (rg A0) ((BitVec.ofInt 12 24).extractLsb' 5 7) ((BitVec.ofInt 12 24).extractLsb' 0 5)).encode,
   (Instr.addi (rg A0) (rg ZERO) (BitVec.ofInt 12 0)).encode]

theorem exec_RETURN {pc n : Nat} (i : JIn) (s : JS) (hn : i.fc.nlocals + n < 2 ^ 40) :
    exec (genInsn pc Op.RETURN (n + 1 : Nat)) i s = (0, (exec (jumpBack s.epilogue) i
      { s with buf := s.buf ++ (ldxCode A0 S1 (((i.fc.nlocals : Int) + n) * 8) ++ retW) }).2) := by
  simp +decide [genInsn, exec_bind, exec_map, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + n) * 8)
      (by omega) (by omega),
    SD_eq (24 : Int) (show A0 < 32 by decide) (show S5 < 32 by decide),
    ADDI_eq (0 : Int) (show A0 < 32 by decide) (show ZERO < 32 by decide), exec_put, F_RET, retW]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem slots_close {a : Addr} {vs : List (BitVec 64)} {k N : Nat} (hk : vs.length = k) (h : k ≤ N) :
    vstk a vs ∗ slots (a + BitVec.ofNat 64 (8 * k)) (N - k) ⊢ slots a N := by
  have e := slots_split (a := a) (b := a + BitVec.ofNat 64 (8 * k)) k (N - k) rfl
  rw [Nat.add_sub_cancel' h] at e
  subst hk
  iintro ⟨Hv, Hs⟩
  iapply e.2
  isplitl [Hv]
  · iapply vstk_slots $$ Hv
  · iexact Hs

/-- `RETURN`: store the result into the frame and leave through the epilogue. -/
theorem wp_RETURN {v : BitVec 64} (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length < ε.i.fc.maxStack) (hs : StW s) (hep : s.epilogue = epiOff ε.i)
    (hc : CF ε.i q s (exec (genInsn pc Op.RETURN (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [v]) -∗ WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj R
  ihave %hp := jCtx_frm $$ Hj
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave ⟨%hN, R⟩ := jRes_len $$ R
  simp only [List.length_append, List.length_singleton] at hN
  rw [List.length_append, List.length_singleton, exec_RETURN ε.i s (by omega)] at hc
  let s1 : JS := { s with buf := s.buf ++ (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++ retW) }
  have hS1 : StW s1 := (Ext.app (s' := s1) hs (by simp [s1]) rfl rfl rfl rfl rfl rfl).sw
  obtain ⟨c0, c1⟩ := CF.split (s1 := s1) (by simp [s1]) (ext_exec (fun σ => jumpBack_spec _ σ) ε.i hS1) hc
  have hC := CF.app' hs (ws := ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++ retW) (by rfl) (by rfl) (by rfl) c0
  obtain ⟨cl, cr⟩ := Seg.append.1 hC
  have hsd := (Seg.cons.1 cr).1
  have hadd := (Seg.cons.1 (Seg.cons.1 cr).2).1
  iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide) cl hr
    (by push_cast; rfl) (by simp; omega) (by omega)) $$ Hj R
  iintro !> R #Hv
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  generalize (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = w at hval ⊢
  subst hval
  have hr1 : RegsOk ε (updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 w) ls :=
    (hr.scr _ _).upd (by decide) _
  unfold jCtx; icases Hj with ⟨%hj, -, -, -, -, -⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hj
  unfold jRes jResM savedW
  icases R with ⟨%lm, %hlm, ⟨%hN', ⟨Hw, Hpad⟩, Hs, F0, F8, F16, F24, Hvs, Hsl, HW, HK⟩, -⟩
  ihave ⟨⟨%w0, F24⟩, -⟩ := anyBytes_succ8 0 $$ F24
  iapply (wp_jit_sd (off := BitVec.ofInt 12 24) hsd (by decide) (by decide)
    (by rw [hr1.2.2.2.2.2.2.1]; rfl) (by bv_omega) rfl rfl) $$ Hc F24
  iintro !> F24
  iapply (wp_jit_addi hadd (by decide) (by decide)) $$ Hc
  iintro !>
  have hr2 := hr1.upd (j := A0) (by decide)
    ((updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 w) ZERO + (BitVec.ofInt 12 0).signExtend 64)
  rw [show s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length + 1 + 1 =
    s1.buf.length by simp [s1, retW]; omega]
  iapply (wp_jumpBack hS1 c1) $$ Hc
  iintro !>
  rw [show s1.epilogue = epiOff ε.i from hep]
  have he := wp_epi (E := ⊤) (B := ε.B) hok (x0 := ε.x0) (f := f) (Φ := Φ) (by rw [hr2.2.1]; bv_omega)
    (by rw [hr2.2.1]; bv_omega) hr2.2.2.2.2.2.2.2.2.2.1
  rw [hr2.2.1] at he
  iapply he $$ Hc Hw
  iintro %x' %⟨hcl, ha0⟩ Hw
  ihave Hs := jStk_close hk $$ [Hs Hw Hpad]
  · unfold savedW; iframe
  unfold jKontR jKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %x' %f %⟨hcl, hf⟩ [] HL Hs HW
  · iapply epT_refl
  ileft
  isplitr
  · ipureintro
    rw [show (10 : Nat) = A0 from rfl, ha0, updX_same _ _ _ (by decide)]
    simp [updX, ZERO, A0, hr.1]
  iframe F0 F8 F16
  isplitl [F24]
  · iexists w
    rw [updX_same _ _ _ (by decide)]
    iframe F24; iexact Hv
  have := hlm.1
  iapply (slots_close (vs := lm ++ (st ++ [w])) (k := lm.length + (st ++ [w]).length) (by simp) (by simp; omega)) $$ [Hvs Hsl]
  isplitl [Hvs]; · iexact Hvs
  simp only [List.length_append, List.length_singleton]
  iexact Hsl

end
end SafeJIT.Jit
