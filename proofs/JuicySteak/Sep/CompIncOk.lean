/-
The code `increment` and `store_lv` emit keeps the emitter invariant (`ExprOk`).
-/
import JuicySteak.Sep.CompPPLoop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

theorem lvC_nl {e e' : Em} {kd : BitVec 32} {i : Nat} (h : LvC e kd i) (hn : e'.nlocals = e.nlocals) :
    LvC e' kd i := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, b, fun k => hn ▸ c k, d⟩

theorem dup_last (e : Em) : ¬ ((e.emitIns Op.DUP 1 2 []).byte ((e.emitIns Op.DUP 1 2 []).len - 1) = Op.INC ∨
    (e.emitIns Op.DUP 1 2 []).byte ((e.emitIns Op.DUP 1 2 []).len - 1) = Op.DEC) := by
  rw [eI_len, eI_byte _ (by decide)]; simp [Op.DUP, Op.INC, Op.DEC]

theorem dep_new {e : Em} {opn : List (Nat × Nat)} {op po pu : Nat} {args : List (BitVec 8)} (hI : e.Inv opn) :
    0 ≤ (e.emitIns op po pu args).dep e.len := by
  rw [eI_dep _ hI.1 (by have := hI.2.2.2.1; have := hI.2.2.2.2.1; omega), if_neg (Nat.lt_irrefl _), if_pos rfl]
  omega

theorem dep_old {e : Em} {opn : List (Nat × Nat)} {op po pu : Nat} {args : List (BitVec 8)} (hI : e.Inv opn)
    {q : Nat} (hq : q < e.len) : (e.emitIns op po pu args).dep q = e.dep q := by
  rw [eI_dep _ hI.1 (by have := hI.2.2.2.1; have := hI.2.2.2.2.1; omega), if_pos hq]

theorem dep3 {A : Em} {opn : List (Nat × Nat)} {o1 o2 o3 p1 p2 p3 q1 q2 q3 : Nat} (I1 : A.Inv opn)
    (I2 : (A.emitIns o1 p1 q1 []).Inv opn) (I3 : ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).Inv opn) :
    0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 3) ∧
      0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 2) ∧
      0 ≤ (((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).dep
        ((((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).emitIns o3 p3 q3 []).len - 1) := by
  have l1 : (A.emitIns o1 p1 q1 []).len = A.len + 1 := by rw [eI_len]; rfl
  have l2 : ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).len = A.len + 2 := by rw [eI_len, l1]; rfl
  rw [eI_len, l2, show A.len + 2 + 1 + [].length - 3 = A.len by simp,
    show A.len + 2 + 1 + [].length - 2 = (A.emitIns o1 p1 q1 []).len by simp [l1],
    show A.len + 2 + 1 + [].length - 1 = ((A.emitIns o1 p1 q1 []).emitIns o2 p2 q2 []).len by simp [l2]]
  refine ⟨?_, ?_, dep_new I3⟩
  · rw [dep_old I3 (by omega), dep_old I2 (by omega)]; exact dep_new I1
  · rw [dep_old I3 (by rw [l2, l1]; omega)]; exact dep_new I2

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

open Classical in
/-- `emit_pop` after `DUP; SET x` applies its second peephole. -/
theorem pop_dupset {e0 e1 : Em} {opn : List (Nat × Nat)} {k sop : Nat} {args : List (BitVec 8)}
    (h : ExprOk e0 ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args) opn k) (hk : 1 ≤ k) (hs : IsSet sop)
    (hb : e1.barrier ≤ e1.len) (h2 : 2 ≤ e1.len) (hnt : e1.byte (e1.len - 2) ≠ Op.TONUM)
    (hdl : e1.depth.length = e1.len)
    (hd : 0 ≤ e1.dep (e1.len - 3) ∧ 0 ≤ e1.dep (e1.len - 2) ∧ 0 ≤ e1.dep (e1.len - 1)) :
    ExprOk e0 ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).emitPop opn (k - 1) := by
  have hs256 : sop < 256 := by rcases hs with rfl | rfl <;> decide
  have hlen : (e1.emitIns Op.DUP 1 2 []).len = e1.len + 1 := by rw [eI_len]; rfl
  have hby : ∀ q, q < e1.len → ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte q = e1.byte q := by
    intro q hq
    rw [eI_byte _ hs256, if_pos (by omega), eI_byte _ (by decide), if_pos hq]
  have hbd : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte e1.len = Op.DUP := by
    rw [eI_byte _ hs256, if_pos (by omega), eI_byte _ (by decide), if_neg (by omega), if_pos rfl]
  have hbs : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).byte (e1.len + 1) = sop := by
    rw [eI_byte _ hs256, if_neg (by omega), if_pos hlen.symm]
  have hlo : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).lastOp = ((e1.len + 1 : Nat) : Int) := by
    rw [← hlen]; simp [emitIns_eq]
  have hpo : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).prevOp = (e1.len : Int) := by
    simp [emitIns_eq, len]
  have hba : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).barrier = e1.barrier := by
    simp [emitIns_eq]
  have hP1 : ¬ ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).P1 := by
    rintro ⟨l, hl, -, -, -, ht, -⟩
    rw [hlo] at hl
    have : l = e1.len + 1 := by omega
    subst this
    rw [show e1.len + 1 - 3 = e1.len - 2 by omega, hby _ (by omega)] at ht
    exact hnt ht
  have hP2 : ((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).P2 :=
    ⟨e1.len, hpo, by rw [hlo]; simp, hbd, by rw [hba]; exact hb, by rw [hbs]; exact hs⟩
  rw [emitPop_p2 hP1 hP2 hpo]
  obtain ⟨X, I, hsp, hn, -⟩ := h
  obtain ⟨I', X', hsp'⟩ := Em.peep2_inv _ I hpo (by rw [hlo]; simp) hbd (by rw [hba]; exact hb)
    (by rw [hbs]; exact hs)
  refine ⟨X.trans X', I', by rw [hsp', hsp]; omega, by rw [← hn]; rfl, Or.inl ?_⟩
  intro l hl h3 _ _ _ _ _
  have hl' : l = e1.len := by simp [peep2] at hl; omega
  subst hl'
  have hdq : ∀ q, q < e1.len →
      (((e1.emitIns Op.DUP 1 2 []).emitIns sop 1 0 args).peep2 e1.len).dep q = e1.dep q := by
    intro q hq
    have hq' : q < e1.depth.length := by omega
    simp only [peep2, dep, emitIns_eq, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_append_left hq']
  rw [hdq _ (by omega), hdq _ (by omega), hdq _ (by omega)]; exact hd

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

end JuicySteak.Sep
