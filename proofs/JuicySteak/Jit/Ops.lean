import JuicySteak.Jit.Em

/-!
# The resources of JIT code: frame access and type facts

Access to the VM frame (`vstk`, the free slots above it, the globals) through `jRes`, and how
the compiler's type facts (`tyOk`) follow the frame updates of the emitted code.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ofNat8_succ (n : Nat) : BitVec.ofNat 64 (8 * n) + 8 = BitVec.ofNat 64 (8 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP}

/-- Open the VM frame of `jRes`. -/
theorem jRes_frame {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ vstk ε.a (ls ++ st) ∗
      slots (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (ε.N - (ls.length + st.length)) ∗
      (∀ ls' st', ⌜ls'.length + st'.length ≤ ε.N⌝ -∗ vstk ε.a (ls' ++ st') -∗
        slots (ε.a + BitVec.ofNat 64 (8 * (ls'.length + st'.length))) (ε.N - (ls'.length + st'.length)) -∗
        jRes ε Φ ls' st') := by
  unfold jRes
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  isplitl []; · ipureintro; exact h
  iframe Hv Hsl
  iintro %ls' %st' %h' Hv Hsl
  isplitl []; · ipureintro; exact h'
  iframe

/-- Open the globals of `jRes`. -/
theorem jRes_globals {ls st : List (BitVec 64)} :
    jRes ε Φ ls st ⊢ globalsInv ∗ (globalsInv -∗ jRes ε Φ ls st) := by
  unfold jRes vmWorld
  iintro ⟨%h, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  iframe HG
  iintro HG
  isplitl []; · ipureintro; exact h
  iframe

/-- Read entry `j` of the frame (locals, then the operand stack). -/
theorem jRes_get {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      □ valOk (ls ++ st)[j] ∗
      (ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] -∗ jRes ε Φ ls st) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
  ihave ⟨Hp, #Hok, Hv⟩ := vstk_read (ls ++ st) j h $$ Hv
  iframe Hp; isplitr; · iexact Hok
  iintro Hp
  ihave Hv := Hv $$ Hp
  iapply Hcl $$ %ls %st %hN Hv Hsl

/-- Write entry `j` of the frame. -/
theorem jRes_set {ls st : List (BitVec 64)} (j : Nat) (h : j < (ls ++ st).length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 (ls ++ st)[j] ∗
      (∀ w ls' st', ⌜ls' ++ st' = (ls ++ st).set j w ∧ ls'.length = ls.length⌝ -∗
        ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗ jRes ε Φ ls' st') := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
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
theorem jRes_setS {ls st : List (BitVec 64)} (k : Nat) (h : k < st.length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 st[k] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + k))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st.set k w)) := by
  have h' : ls.length + k < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[ls.length + k] = st[k] := by
    rw [List.getElem_append_right (by omega)]; simp
  iintro R
  ihave ⟨Hp, Hcl⟩ := jRes_set (ls.length + k) h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %ls %(st.set k w) %⟨by rw [List.set_append_right _ _ (by omega)]; simp, rfl⟩ Hp Hw

/-- Write local `j`. -/
theorem jRes_setL {ls st : List (BitVec 64)} (j : Nat) (h : j < ls.length) :
    jRes ε Φ ls st ⊢ ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 ls[j] ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * j)) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ (ls.set j w) st) := by
  have h' : j < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[j] = ls[j] := List.getElem_append_left h
  iintro R
  ihave ⟨Hp, Hcl⟩ := jRes_set j h' $$ R
  rw [e]
  iframe Hp
  iintro %w Hp #Hw
  iapply Hcl $$ %w %(ls.set j w) %st %⟨by rw [List.set_append_left _ _ h], by simp⟩ Hp Hw

/-- Push onto the operand stack. -/
theorem jRes_push {ls st : List (BitVec 64)} (h : ls.length + st.length < ε.N) :
    jRes ε Φ ls st ⊢ (∃ w0 : BitVec 64, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w0) ∗
      (∀ w, ptsN (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm 8 w -∗ □ valOk w -∗
        jRes ε Φ ls (st ++ [w])) := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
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
theorem jRes_pop {ls st : List (BitVec 64)} {v : BitVec 64} :
    jRes ε Φ ls (st ++ [v]) ⊢ jRes ε Φ ls st := by
  iintro R
  ihave ⟨%hN, Hv, Hsl, Hcl⟩ := jRes_frame $$ R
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

end

end JuicySteak.Jit
