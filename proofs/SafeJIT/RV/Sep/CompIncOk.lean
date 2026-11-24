/-
The code `increment` and `store_lv` emit keeps the emitter invariant (`ExprOk`).
-/
import SafeJIT.RV.Sep.Intf.CompPPLoop
import SafeJIT.Sep.Model.CompIncOk

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

theorem lvLoad_mono (e : Em) (kd : BitVec 32) (i : Nat) :
    e.maxSp ≤ (lvLoad e kd i).maxSp ∧ e.len ≤ (lvLoad e kd i).len := by
  unfold lvLoad; repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals (try simp only [ee_ins, emitIns_maxSp, eI_len])
  all_goals (try simp only [len] at *)
  all_goals omega

theorem lvStore_mono (e : Em) (kd : BitVec 32) (i : Nat) :
    e.maxSp ≤ (lvStore e kd i).maxSp ∧ e.len ≤ (lvStore e kd i).len := by
  unfold lvStore; repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals (try simp only [emitIns_maxSp, eI_len])
  all_goals (try simp only [len] at *)
  all_goals omega

theorem lvLoad4_ok {e0 e : Em} {opn : List (Nat × Nat)} {i k : Nat} (h : ExprOk e0 e opn k) (hk : 1 ≤ k)
    (hm : (lvLoad e 4#32 i).maxSp ≤ 30000) (hL : (lvLoad e 4#32 i).len ≤ 65535) :
    ExprOk e0 (lvLoad e 4#32 i) opn k := by
  obtain ⟨p1, p2, -⟩ := eff_prop e.nics
  simp only [lvLoad, show ((4#32 : BitVec 32) = 1#32) = False by decide,
    show ((4#32 : BitVec 32) = 2#32) = False by decide, show ((4#32 : BitVec 32) = 3#32) = False by decide,
    if_false, if_true] at hm hL ⊢
  split
  · simp only [ee_ins, *, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl p1 hk hm hL (by nop) (by nop) (by nop)
    rwa [Nat.sub_add_cancel hk] at this
  · simp only [*, if_false] at hm hL ⊢
    have := ins_ok h.bump (by decide) (by decide) rfl p2 hk hm hL (by nop) (by nop)
      (by nop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
    rw [Nat.sub_add_cancel hk] at this; simpa [Op.GET_PROP] using this

/-- `store_lv` on an lvalue of kind `kd ≠ 0`: it pops the `lvW kd` slots of the lvalue. -/
theorem lvStore_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i k : Nat}
    (h : ExprOk e0 e opn k) (hlv : LvC e kd i) (k0 : kd ≠ 0#32) (hk : 1 ≤ k) (h3 : kd = 3#32 → 3 ≤ k)
    (h4 : kd = 4#32 → 2 ≤ k) (hm : (lvStore e kd i).maxSp ≤ 30000) (hL : (lvStore e kd i).len ≤ 65535) :
    ExprOk e0 (lvStore e kd i) opn (k - lvW kd) := by
  obtain ⟨hi, hk4, hl, hg⟩ := hlv
  obtain ⟨-, -, u3, u4⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  have hn := h.2.2.2.1
  rcases hk4 with k' | k' | k' | k' | k' <;> subst k'
  · exact absurd rfl k0
  · simp only [lvStore, if_true] at hm hL ⊢
    have h1 := ins_ok (op := Op.DUP) (po := 1) (pu := 2) (args := []) h (by decide) (by decide) rfl (by decide) hk
      (by inc_inv) (by inc_inv) (by nop) (by nop) (by nop)
    have h2 := ins_ok h1 (by decide) (by decide) rfl u3 (by omega) hm hL (by nop)
      (fun _ => by rw [hu, emitIns_nl]; exact hl rfl) (by nop) (Or.inr (dup_last _))
    rw [show k - lvW 1#32 = k - 1 + 2 - 1 + 0 by rw [lvW, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; omega]; exact h2
  · simp only [lvStore, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have h1 := ins_ok (op := Op.DUP) (po := 1) (pu := 2) (args := []) h (by decide) (by decide) rfl (by decide) hk
      (by inc_inv) (by inc_inv) (by nop) (by nop) (by nop)
    have h2 := ins_ok h1 (by decide) (by decide) rfl u4 (by omega) hm hL (by nop) (by nop)
      (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
    rw [show k - lvW 2#32 = k - 1 + 2 - 1 + 0 by rw [lvW, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; omega]; exact h2
  · simp only [lvStore, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, show ((3#32 : BitVec 32) = 4#32) = False by decide,
      if_false] at hm hL ⊢
    have h2 := ins_ok (op := Op.SET_ELEM) (args := []) h (by decide) (by decide) rfl (by decide) (h3 rfl)
      hm hL (by nop) (by nop) (by nop)
    have : k - 3 + 1 = k - lvW 3#32 := by simp [lvW]; have := h3 rfl; omega
    rw [this] at h2; exact h2
  · simp only [lvStore, show ((4#32 : BitVec 32) = 1#32) = False by decide,
      show ((4#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have h2 := ins_ok h.bump (by decide) (by decide) rfl (eff_prop e.nics).2.2 (h4 rfl) hm hL (by nop) (by nop)
      (by nop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
    have : k - 2 + 1 = k - lvW 4#32 := by simp [lvW]; have := h4 rfl; omega
    rw [this] at h2; simpa [Op.SET_PROP] using h2

/-- `increment(c, lv, b, pre)` on an lvalue of kind `kd ≠ 0`. -/
theorem incr_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat} {pre : Bool}
    (h : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) (k0 : kd ≠ 0#32) (hb : b ≤ 1)
    (hB : IncB e kd i b pre)
    (hm : (incr e kd i b pre).maxSp ≤ 30000) (hL : (incr e kd i b pre).len ≤ 65535) :
    ExprOk e0 (incr e kd i b pre) opn 1 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩ := eff_ops b hb
  have hlv' := hlv
  obtain ⟨hi, hk4, hl, hg⟩ := hlv
  obtain ⟨u1, u2, u3, u4⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  have hI := h.2.1
  rcases hk4 with k' | k' | k' | k' | k'
  · exact absurd k' k0
  · subst k'
    cases pre
    · obtain ⟨hL', hm'⟩ := hB rfl (by decide) (by decide)
      simp only [incr, incPre, lvLoad, lvStore, if_true, ee_ins, Bool.false_eq_true, if_false,
        show ((1#32 : BitVec 32) = 3#32) = False by decide, show ((1#32 : BitVec 32) = 4#32) = False by decide] at hL' hm' hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := ins_ok h0 (by decide) (by decide) rfl u1 (Nat.zero_le _) (by inc_inv) (by inc_inv)
        (by nop) (fun _ => by rw [hu]; exact hl rfl) (by nop)
      have h2 := ins_ok (k := 0 - 0 + 1) h1 (by decide) (by decide) rfl o1 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h3 := ins_ok h2 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h4 := ins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h5 := ins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h6 := ins_ok h5 (by decide) (by decide) rfl u3 (by omega) hm' hL'
        (by nop) (fun _ => by rw [hu]; simp only [emitIns_nl]; exact hl rfl) (by nop) (Or.inr (dup_last _))
      have := pop_dupset h6 (by omega) (Or.inl rfl) h4.2.1.2.2.2.2.2.2.1 (by inc_inv) (hdl := h4.2.1.1)
        (hd := dep3 h1.2.1 h2.2.1 h3.2.1) (by
        rw [eI_len, eI_byte _ (by omega), if_pos (by simp [eI_len] <;> omega), eI_byte _ (by decide)]
        simp [eI_len]; decide)
      simpa using this
    · simp only [incr, lvLoad, lvStore, if_true, ee_ins, if_false,
        show ((1#32 : BitVec 32) = 3#32) = False by decide, show ((1#32 : BitVec 32) = 4#32) = False by decide] at hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := ins_ok h0 (by decide) (by decide) rfl u1 (Nat.zero_le _) (by inc_inv) (by inc_inv)
        (by nop) (fun _ => by rw [hu]; exact hl rfl) (by nop)
      have h4 := ins_ok (args := []) h1 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h5 := ins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h6 := ins_ok h5 (by decide) (by decide) rfl u3 (by omega) hm hL
        (by nop) (fun _ => by rw [hu]; simp only [emitIns_nl]; exact hl rfl) (by nop) (Or.inr (dup_last _))
      simpa [Op.DUP] using h6
  · subst k'
    cases pre
    · obtain ⟨hL', hm'⟩ := hB rfl (by decide) (by decide)
      simp only [incr, incPre, lvLoad, lvStore, if_true, show ((2#32 : BitVec 32) = 1#32) = False by decide, ee_ins, Bool.false_eq_true, if_false,
        show ((2#32 : BitVec 32) = 3#32) = False by decide, show ((2#32 : BitVec 32) = 4#32) = False by decide] at hL' hm' hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := ins_ok h0 (by decide) (by decide) rfl u2 (Nat.zero_le _) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (fun _ => by rw [hu]; exact hg rfl)
      have h2 := ins_ok (k := 0 - 0 + 1) h1 (by decide) (by decide) rfl o1 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h3 := ins_ok h2 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h4 := ins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h5 := ins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h6 := ins_ok h5 (by decide) (by decide) rfl u4 (by omega) hm' hL'
        (by nop) (by nop) (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
      have := pop_dupset h6 (by omega) (Or.inr rfl) h4.2.1.2.2.2.2.2.2.1 (by inc_inv) (hdl := h4.2.1.1)
        (hd := dep3 h1.2.1 h2.2.1 h3.2.1) (by
        rw [eI_len, eI_byte _ (by omega), if_pos (by simp [eI_len] <;> omega), eI_byte _ (by decide)]
        simp [eI_len]; decide)
      simpa using this
    · simp only [incr, lvLoad, lvStore, if_true, show ((2#32 : BitVec 32) = 1#32) = False by decide, ee_ins, if_false,
        show ((2#32 : BitVec 32) = 3#32) = False by decide, show ((2#32 : BitVec 32) = 4#32) = False by decide] at hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := ins_ok h0 (by decide) (by decide) rfl u2 (Nat.zero_le _) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (fun _ => by rw [hu]; exact hg rfl)
      have h4 := ins_ok (args := []) h1 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h5 := ins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h6 := ins_ok h5 (by decide) (by decide) rfl u4 (by omega) hm hL
        (by nop) (by nop) (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
      simpa [Op.DUP] using h6
  · subst k'
    have h2 : ExprOk e0 e opn 2 := by simpa [lvW] using h
    have hA : ∀ (hm : (lvStore ((lvLoad (e.emitOpEffect 3 2 4) 3#32 i).emitOpEffect (32 - b) 1 1) 3#32 i).maxSp ≤ 30000)
        (hL : (lvStore ((lvLoad (e.emitOpEffect 3 2 4) 3#32 i).emitOpEffect (32 - b) 1 1) 3#32 i).len ≤ 65535),
        ExprOk e0 (lvStore ((lvLoad (e.emitOpEffect 3 2 4) 3#32 i).emitOpEffect (32 - b) 1 1) 3#32 i) opn 1 := by
      intro hm hL
      simp only [lvLoad, lvStore, ee_ins, show ((3#32 : BitVec 32) = 1#32) = False by decide,
        show ((3#32 : BitVec 32) = 2#32) = False by decide, show ((3#32 : BitVec 32) = 4#32) = False by decide,
        if_false, if_true] at hm hL ⊢
      have h1 := ins_ok (op := 3) (args := []) h2 (by decide) (by decide) rfl o3 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h3 := ins_ok (op := Op.GET_ELEM) (args := []) h1 (by decide) (by decide) rfl o4 (by omega) (by inc_inv)
        (by inc_inv) (by nop) (by nop) (by nop)
      have h4 := ins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by inc_inv) (by inc_inv)
        (by nop) (by nop) (by nop)
      have h5 := ins_ok (op := Op.SET_ELEM) (args := []) h4 (by decide) (by decide) rfl o5 (by omega) hm hL
        (by nop) (by nop) (by nop)
      simpa using h5
    cases pre
    · simp only [incr, if_true, Bool.false_eq_true, if_false] at hm hL ⊢
      rw [ee_ins] at hm hL ⊢
      have h5 := hA (by inc_inv) (by inc_inv)
      have h6 := ins_ok (args := []) h5 o11 o12 (by rw [o13]; rfl) o7 (by omega) hm hL (by nop) (by nop) (by nop)
      simpa using h6
    · simp only [incr, if_true] at hm hL ⊢
      exact hA hm hL
  · subst k'
    have h1' : ExprOk e0 e opn 1 := by simpa [lvW] using h
    have hA : ∀ (hm : (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i).maxSp ≤ 30000)
        (hL : (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i).len ≤ 65535),
        ExprOk e0 (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i) opn 1 := by
      intro hm hL
      simp only [ee_ins] at hm hL ⊢
      obtain ⟨sm, sl⟩ := lvStore_mono ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []) 4#32 i
      obtain ⟨lm, ll⟩ := lvLoad_mono (e.emitIns 2 1 2 []) 4#32 i
      have am : ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []).maxSp ≤ 30000 := by omega
      have al : ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []).len ≤ 65535 := by omega
      have bm : (lvLoad (e.emitIns 2 1 2 []) 4#32 i).maxSp ≤ 30000 := by
        rw [emitIns_maxSp] at am; omega
      have bl : (lvLoad (e.emitIns 2 1 2 []) 4#32 i).len ≤ 65535 := by rw [eI_len] at al; omega
      have h1 := ins_ok (op := 2) (args := []) h1' (by decide) (by decide) rfl o2 (by omega) (by omega)
        (by omega) (by nop) (by nop) (by nop)
      have h2 := lvLoad4_ok h1 (by omega) bm bl
      have h3 := ins_ok (args := []) h2 o8 o9 (by rw [o10]; rfl) o6 (by omega) am al (by nop) (by nop) (by nop)
      have h4 := lvStore_ok h3 ⟨hi, Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩ (by decide) (by omega) (fun h => absurd h (by decide)) (fun _ => by omega) hm hL
      simpa [lvW] using h4
    cases pre
    · simp only [incr, show ((4#32 : BitVec 32) = 3#32) = False by decide, if_true, Bool.false_eq_true,
        if_false] at hm hL ⊢
      rw [ee_ins] at hm hL ⊢
      have h5 := hA (by inc_inv) (by inc_inv)
      have h6 := ins_ok (args := []) h5 o11 o12 (by rw [o13]; rfl) o7 (by omega) hm hL (by nop) (by nop) (by nop)
      simpa using h6
    · simp only [incr, show ((4#32 : BitVec 32) = 3#32) = False by decide, if_true, if_false] at hm hL ⊢
      exact hA hm hL

end SafeJIT.Sep
