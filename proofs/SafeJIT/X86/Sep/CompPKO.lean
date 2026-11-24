/-
`parse_prec_inner` (`0x402e50`): the code its operators, assignments and increments emit keeps
the emitter invariant (`ExprOk`), as on RV64 (`SafeJIT.Sep.CompIncOk`, `CompPPIE`, `CompPPIUn`).
-/
import SafeJIT.X86.Sep.CompObjLitA
import SafeJIT.Sep.Model.CompIncOk
import SafeJIT.Sep.Model.CompPPIE
import SafeJIT.Sep.Model.CompPPIOp
import SafeJIT.Sep.Model.CompPPI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Em

macro "pkinv" : tactic => `(tactic| (
  simp only [Em.emitIns_maxSp, Em.emitIns_sp, Em.eI_len, Em.emitIns_nl, Em.u16b, List.length_cons,
    List.length_nil] at *; omega))

theorem pk_lvLoad_mono (e : Em) (kd : BitVec 32) (i : Nat) :
    e.maxSp ≤ (lvLoad e kd i).maxSp ∧ e.len ≤ (lvLoad e kd i).len := by
  unfold lvLoad; repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals (try simp only [ee_ins, emitIns_maxSp, eI_len])
  all_goals (try simp only [len] at *)
  all_goals omega

theorem pk_lvStore_mono (e : Em) (kd : BitVec 32) (i : Nat) :
    e.maxSp ≤ (lvStore e kd i).maxSp ∧ e.len ≤ (lvStore e kd i).len := by
  unfold lvStore; repeat' split
  all_goals refine ⟨?_, ?_⟩
  all_goals (try simp only [emitIns_maxSp, eI_len])
  all_goals (try simp only [len] at *)
  all_goals omega

theorem pk_lvLoad4_ok {e0 e : Em} {opn : List (Nat × Nat)} {i k : Nat} (h : ExprOk e0 e opn k)
    (hk : 1 ≤ k) (hm : (lvLoad e 4#32 i).maxSp ≤ 30000) (hL : (lvLoad e 4#32 i).len ≤ 65535) :
    ExprOk e0 (lvLoad e 4#32 i) opn k := by
  obtain ⟨p1, p2, -⟩ := eff_prop e.nics
  simp only [lvLoad, show ((4#32 : BitVec 32) = 1#32) = False by decide,
    show ((4#32 : BitVec 32) = 2#32) = False by decide, show ((4#32 : BitVec 32) = 3#32) = False by decide,
    if_false, if_true] at hm hL ⊢
  split
  · simp only [ee_ins, *, if_true] at hm hL ⊢
    have := oins_ok h (by decide) (by decide) rfl p1 hk hm hL (by onop) (by onop) (by onop)
    rwa [Nat.sub_add_cancel hk] at this
  · simp only [*, if_false] at hm hL ⊢
    have := oins_ok h.bump (by decide) (by decide) rfl p2 hk hm hL (by onop) (by onop)
      (by onop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
    rw [Nat.sub_add_cancel hk] at this; simpa [Op.GET_PROP] using this

/-- `store_lv` on an lvalue of kind `kd ≠ 0`: it pops the `lvW kd` slots of the lvalue. -/
theorem pk_lvStore_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i k : Nat}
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
    have h1 := oins_ok (op := Op.DUP) (po := 1) (pu := 2) (args := []) h (by decide) (by decide) rfl
      (by decide) hk (by pkinv) (by pkinv) (by onop) (by onop) (by onop)
    have h2 := oins_ok h1 (by decide) (by decide) rfl u3 (by omega) hm hL (by onop)
      (fun _ => by rw [hu, emitIns_nl]; exact hl rfl) (by onop) (Or.inr (dup_last _))
    rw [show k - lvW 1#32 = k - 1 + 2 - 1 + 0 by
      rw [lvW, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; omega]; exact h2
  · simp only [lvStore, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have h1 := oins_ok (op := Op.DUP) (po := 1) (pu := 2) (args := []) h (by decide) (by decide) rfl
      (by decide) hk (by pkinv) (by pkinv) (by onop) (by onop) (by onop)
    have h2 := oins_ok h1 (by decide) (by decide) rfl u4 (by omega) hm hL (by onop) (by onop)
      (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
    rw [show k - lvW 2#32 = k - 1 + 2 - 1 + 0 by
      rw [lvW, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; omega]; exact h2
  · simp only [lvStore, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, show ((3#32 : BitVec 32) = 4#32) = False by decide,
      if_false] at hm hL ⊢
    have h2 := oins_ok (op := Op.SET_ELEM) (args := []) h (by decide) (by decide) rfl (by decide)
      (h3 rfl) hm hL (by onop) (by onop) (by onop)
    have : k - 3 + 1 = k - lvW 3#32 := by simp [lvW]; have := h3 rfl; omega
    rw [this] at h2; exact h2
  · simp only [lvStore, show ((4#32 : BitVec 32) = 1#32) = False by decide,
      show ((4#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have h2 := oins_ok h.bump (by decide) (by decide) rfl (eff_prop e.nics).2.2 (h4 rfl) hm hL
      (by onop) (by onop) (by onop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
    have : k - 2 + 1 = k - lvW 4#32 := by simp [lvW]; have := h4 rfl; omega
    rw [this] at h2; simpa [Op.SET_PROP] using h2

/-- A binary operator: both operands, then the operator. -/
theorem pk_bin_ok {e e1 e2 : Em} {opn : List (Nat × Nat)} {op : Nat} (h1 : ExprOk e e1 opn 1)
    (h2 : ExprOk e1 e2 opn 1) (ho : 8 ≤ op) (ho' : op ≤ 26)
    (hm : (e2.emitOpEffect op 2 1).maxSp ≤ 30000) (hL : (e2.emitOpEffect op 2 1).len ≤ 65535) :
    ExprOk e (e2.emitOpEffect op 2 1) opn 1 := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := bin_eff ⟨op, by omega⟩ ho
  exact oins_ok (args := []) (h1.trans h2) f2 f3 f4.symm f1 (Nat.le_refl _) hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))

/-- `||`/`&&` up to the right operand: `DUP`, the conditional jump `J`, `POP`. -/
theorem pk_andor_ok {e e1 : Em} {opn : List (Nat × Nat)} {J : Nat} (hJ : J = 34 ∨ J = 35)
    (h1 : ExprOk e e1 opn 1)
    (hm : (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).maxSp ≤ 30000)
    (hL : (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).len ≤ 65535) :
    ExprOk e (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0) ((e1.len + 2, e.sp + 1) :: opn) 0 := by
  have hl2 := emitOpEffect_len e1 2 1 2
  have hL' := hL
  simp only [emitOpEffect_len, emitByte_len] at hL'
  have eq2 : e1.emitIns 2 1 2 [] = e1.emitOpEffect 2 1 2 := rfl
  have hm2 : (e1.emitOpEffect 2 1 2).maxSp ≤ 30000 := by
    simp only [emitOpEffect, emitByte] at hm ⊢; omega
  have ok2 := oins_ok (op := 2) (po := 1) (pu := 2) (args := []) h1 (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) hm2 (by rw [eq2, emitOpEffect_len]; omega) (by onop) (by onop) (by onop)
  obtain ⟨X2, I2, s2, n2, -⟩ := ok2
  have hj : IsJmp J := by rcases hJ with rfl | rfl <;> decide
  have he : effOf J (u16b 65535) = (1, 0) := by
    rcases hJ with rfl | rfl
    · exact (effOf_jif _).1
    · exact (effOf_jif _).2
  obtain ⟨I3, X3⟩ := (e1.emitIns 2 1 2 []).emitJump_inv I2 hj he (by rw [s2]; omega)
    (by rw [eq2, emitOpEffect_len]; omega)
  have e3 : (e1.emitIns 2 1 2 []).emitIns J 1 0 (u16b 65535) =
      ((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8) := rfl
  rw [e3] at I3 X3
  have hs3 : ((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).sp =
      e.sp + 1 := by
    have : (e1.emitIns 2 1 2 []).sp = e.sp + 2 := by rw [s2]
    simp only [emitIns, List.foldl_nil] at this
    simp only [emitByte, emitOpEffect] at this ⊢; omega
  rw [show (e1.emitIns 2 1 2 []).len + 1 = e1.len + 2 by rw [eq2, emitOpEffect_len],
    show (e1.emitIns 2 1 2 []).sp - 1 = e.sp + 1 by rw [s2]; omega] at I3
  obtain ⟨I4, X4⟩ := emitIns_inv' _ I3 (op := 1) (pops := 1) (pushes := 0) (args := []) (by decide)
    (by decide) rfl (by decide) (by rw [hs3]; omega) hm hL (by onop) (by onop) (by onop)
  refine ⟨X2.trans (X3.trans X4), I4, ?_, ?_,
    Or.inl (Em.eI_popSafe (args := []) _ (by decide) (by decide))⟩
  · show (((((e1.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
      1 1 0).sp = e.sp + 0
    simp only [emitOpEffect] at hs3 ⊢; simp only [emitByte, emitOpEffect] at hs3 ⊢; omega
  · rw [← n2]; simp [emitOpEffect, emitByte, emitIns]

/-- The facts about the unary opcodes `27`-`30`. -/
theorem pk_un_eff : ∀ m : Fin 31, 27 ≤ m.val → effOf m.val [] = (1, 1) ∧ m.val < Op.COUNT ∧
    ¬ IsJmp m.val ∧ opArgBytes m.val = 0 ∧ cPops m.val = 1 ∧ cPushes m.val = 1 ∧ m.val ≠ Op.CONST ∧
    m.val ≠ Op.GET_LOCAL ∧ m.val ≠ Op.SET_LOCAL ∧ m.val ≠ Op.GET_GLOBAL ∧ m.val ≠ Op.SET_GLOBAL := by
  decide +kernel

/-- A unary operator: the operand, then the operator. -/
theorem pk_un_ok {e e1 : Em} {opn : List (Nat × Nat)} {op : Nat} (h1 : ExprOk e e1 opn 1)
    (ho : 27 ≤ op) (ho' : op ≤ 30)
    (hm : (e1.emitOpEffect op 1 1).maxSp ≤ 30000) (hL : (e1.emitOpEffect op 1 1).len ≤ 65535) :
    ExprOk e (e1.emitOpEffect op 1 1) opn 1 := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := pk_un_eff ⟨op, by omega⟩ ho
  exact oins_ok (args := []) h1 f2 f3 f4.symm f1 (Nat.le_refl _) hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))

/-- The `DUP`s before a compound assignment's right operand: for an element (`kd = 3`) the
object and the key, `eoe(3, 2, 4)`; for a property (`kd = 4`) the object, `eoe(2, 1, 2)`. -/
theorem pk_dup_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op po pu : Nat}
    (h : ExprOk e0 e opn k) (hop : op = 2 ∨ op = 3) (heff : effOf op [] = (po, pu)) (hpo : po ≤ k)
    (hm : (e.emitOpEffect op po pu).maxSp ≤ 30000) (hL : (e.emitOpEffect op po pu).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect op po pu) opn (k - po + pu) := by
  have := oins_ok (op := op) (po := po) (pu := pu) (args := []) h
    (by rcases hop with rfl | rfl <;> decide) (by rcases hop with rfl | rfl <;> decide)
    (by rcases hop with rfl | rfl <;> rfl) heff hpo hm hL
    (by rcases hop with rfl | rfl <;> onop) (by rcases hop with rfl | rfl <;> onop)
    (by rcases hop with rfl | rfl <;> onop) (Or.inl (by rcases hop with rfl | rfl <;> onset))
    (by rcases hop with rfl | rfl <;> onop)
  exact this

/-- `increment(c, lv, b, pre)` on an lvalue of kind `kd ≠ 0`. -/
theorem pk_incr_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat} {pre : Bool}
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
      have h1 := oins_ok h0 (by decide) (by decide) rfl u1 (Nat.zero_le _) (by pkinv) (by pkinv)
        (by onop) (fun _ => by rw [hu]; exact hl rfl) (by onop)
      have h2 := oins_ok (k := 0 - 0 + 1) h1 (by decide) (by decide) rfl o1 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h3 := oins_ok h2 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h4 := oins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h5 := oins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h6 := oins_ok h5 (by decide) (by decide) rfl u3 (by omega) hm' hL'
        (by onop) (fun _ => by rw [hu]; simp only [emitIns_nl]; exact hl rfl) (by onop) (Or.inr (dup_last _))
      have := pop_dupset h6 (by omega) (Or.inl rfl) h4.2.1.2.2.2.2.2.2.1 (by pkinv) (hdl := h4.2.1.1)
        (hd := dep3 h1.2.1 h2.2.1 h3.2.1) (by
        rw [eI_len, eI_byte _ (by omega), if_pos (by simp [eI_len] <;> omega), eI_byte _ (by decide)]
        simp [eI_len]; decide)
      simpa using this
    · simp only [incr, lvLoad, lvStore, if_true, ee_ins, if_false,
        show ((1#32 : BitVec 32) = 3#32) = False by decide, show ((1#32 : BitVec 32) = 4#32) = False by decide] at hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := oins_ok h0 (by decide) (by decide) rfl u1 (Nat.zero_le _) (by pkinv) (by pkinv)
        (by onop) (fun _ => by rw [hu]; exact hl rfl) (by onop)
      have h4 := oins_ok (args := []) h1 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h5 := oins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h6 := oins_ok h5 (by decide) (by decide) rfl u3 (by omega) hm hL
        (by onop) (fun _ => by rw [hu]; simp only [emitIns_nl]; exact hl rfl) (by onop) (Or.inr (dup_last _))
      simpa [Op.DUP] using h6
  · subst k'
    cases pre
    · obtain ⟨hL', hm'⟩ := hB rfl (by decide) (by decide)
      simp only [incr, incPre, lvLoad, lvStore, if_true, show ((2#32 : BitVec 32) = 1#32) = False by decide, ee_ins, Bool.false_eq_true, if_false,
        show ((2#32 : BitVec 32) = 3#32) = False by decide, show ((2#32 : BitVec 32) = 4#32) = False by decide] at hL' hm' hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := oins_ok h0 (by decide) (by decide) rfl u2 (Nat.zero_le _) (by pkinv) (by pkinv)
        (by onop) (by onop) (fun _ => by rw [hu]; exact hg rfl)
      have h2 := oins_ok (k := 0 - 0 + 1) h1 (by decide) (by decide) rfl o1 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h3 := oins_ok h2 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h4 := oins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h5 := oins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h6 := oins_ok h5 (by decide) (by decide) rfl u4 (by omega) hm' hL'
        (by onop) (by onop) (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
      have := pop_dupset h6 (by omega) (Or.inr rfl) h4.2.1.2.2.2.2.2.2.1 (by pkinv) (hdl := h4.2.1.1)
        (hd := dep3 h1.2.1 h2.2.1 h3.2.1) (by
        rw [eI_len, eI_byte _ (by omega), if_pos (by simp [eI_len] <;> omega), eI_byte _ (by decide)]
        simp [eI_len]; decide)
      simpa using this
    · simp only [incr, lvLoad, lvStore, if_true, show ((2#32 : BitVec 32) = 1#32) = False by decide, ee_ins, if_false,
        show ((2#32 : BitVec 32) = 3#32) = False by decide, show ((2#32 : BitVec 32) = 4#32) = False by decide] at hL hm ⊢
      have h0 : ExprOk e0 e opn 0 := by simpa [lvW] using h
      have h1 := oins_ok h0 (by decide) (by decide) rfl u2 (Nat.zero_le _) (by pkinv) (by pkinv)
        (by onop) (by onop) (fun _ => by rw [hu]; exact hg rfl)
      have h4 := oins_ok (args := []) h1 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h5 := oins_ok h4 (by decide) (by decide) rfl o2 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h6 := oins_ok h5 (by decide) (by decide) rfl u4 (by omega) hm hL
        (by onop) (by onop) (fun _ => by rw [hu]; exact hg rfl) (Or.inr (dup_last _))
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
      have h1 := oins_ok (op := 3) (args := []) h2 (by decide) (by decide) rfl o3 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h3 := oins_ok (op := Op.GET_ELEM) (args := []) h1 (by decide) (by decide) rfl o4 (by omega) (by pkinv)
        (by pkinv) (by onop) (by onop) (by onop)
      have h4 := oins_ok (args := []) h3 o8 o9 (by rw [o10]; rfl) o6 (by omega) (by pkinv) (by pkinv)
        (by onop) (by onop) (by onop)
      have h5 := oins_ok (op := Op.SET_ELEM) (args := []) h4 (by decide) (by decide) rfl o5 (by omega) hm hL
        (by onop) (by onop) (by onop)
      simpa using h5
    cases pre
    · simp only [incr, if_true, Bool.false_eq_true, if_false] at hm hL ⊢
      rw [ee_ins] at hm hL ⊢
      have h5 := hA (by pkinv) (by pkinv)
      have h6 := oins_ok (args := []) h5 o11 o12 (by rw [o13]; rfl) o7 (by omega) hm hL (by onop) (by onop) (by onop)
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
      obtain ⟨sm, sl⟩ := pk_lvStore_mono ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []) 4#32 i
      obtain ⟨lm, ll⟩ := pk_lvLoad_mono (e.emitIns 2 1 2 []) 4#32 i
      have am : ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []).maxSp ≤ 30000 := by omega
      have al : ((lvLoad (e.emitIns 2 1 2 []) 4#32 i).emitIns (32 - b) 1 1 []).len ≤ 65535 := by omega
      have bm : (lvLoad (e.emitIns 2 1 2 []) 4#32 i).maxSp ≤ 30000 := by
        rw [emitIns_maxSp] at am; omega
      have bl : (lvLoad (e.emitIns 2 1 2 []) 4#32 i).len ≤ 65535 := by rw [eI_len] at al; omega
      have h1 := oins_ok (op := 2) (args := []) h1' (by decide) (by decide) rfl o2 (by omega) (by omega)
        (by omega) (by onop) (by onop) (by onop)
      have h2 := pk_lvLoad4_ok h1 (by omega) bm bl
      have h3 := oins_ok (args := []) h2 o8 o9 (by rw [o10]; rfl) o6 (by omega) am al (by onop) (by onop) (by onop)
      have h4 := pk_lvStore_ok h3 ⟨hi, Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩ (by decide) (by omega) (fun h => absurd h (by decide)) (fun _ => by omega) hm hL
      simpa [lvW] using h4
    cases pre
    · simp only [incr, show ((4#32 : BitVec 32) = 3#32) = False by decide, if_true, Bool.false_eq_true,
        if_false] at hm hL ⊢
      rw [ee_ins] at hm hL ⊢
      have h5 := hA (by pkinv) (by pkinv)
      have h6 := oins_ok (args := []) h5 o11 o12 (by rw [o13]; rfl) o7 (by omega) hm hL (by onop) (by onop) (by onop)
      simpa using h6
    · simp only [incr, show ((4#32 : BitVec 32) = 3#32) = False by decide, if_true, if_false] at hm hL ⊢
      exact hA hm hL


end SafeJIT.X86.Sep
