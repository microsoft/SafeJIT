import JuicySteak.Jit.Trace
import JuicySteak.Jit.Encode

/-!
# The final code

`genFixups` and `genStub` patch branches and jumps emitted earlier (`patchW`). Here we describe
the final code buffer `C` in terms of the states the compiler goes through: `Fin C stub lab n s`
says that `C` holds the words of `s` from `n` on, with the pending guards of `s` patched to `stub`
and its jumps to bytecode pcs patched to their code (`lab`).
-/

namespace JuicySteak.Jit
open JuicySteak.Proc

/-- `patchTo`'s new branch word. -/
def retB (w : W) (off : Int) : W := w &&& 0x01fff07f ||| encB off 0 0 0 &&& ~~~0x7f
/-- `patchTo`'s new jump word. -/
def retJ (w : W) (off : Int) : W := w &&& 0xfff ||| encJ off 0 &&& ~~~0xfff

/-- `patchTo` on the word `w`, with byte offset `off`. -/
def patchW (w : W) (off : Int) : W := if w &&& 0x7f = 0x63 then retB w off else retJ w off

/-- `patchTo` succeeds: the offset is in range. -/
def patchOk (w : W) (off : Int) : Bool :=
  if w &&& 0x7f = 0x63 then decide (-4096 ≤ off ∧ off < 4096) else decide (-(2 ^ 20) ≤ off ∧ off < 2 ^ 20)

theorem retB_opc (w : W) (off : Int) : retB w off &&& 0x7f = w &&& 0x7f := by
  simp only [retB, encB]; generalize BitVec.ofInt 13 off = b; unfold W; bv_decide

theorem retJ_opc (w : W) (off : Int) : retJ w off &&& 0x7f = w &&& 0x7f := by
  simp only [retJ, encJ]; generalize BitVec.ofInt 21 off = b; unfold W; bv_decide

theorem retB_idem (w : W) (off : Int) : retB (retB w off) off = retB w off := by
  simp only [retB, encB]; generalize BitVec.ofInt 13 off = b; unfold W; bv_decide

theorem retJ_idem (w : W) (off : Int) : retJ (retJ w off) off = retJ w off := by
  simp only [retJ, encJ]; generalize BitVec.ofInt 21 off = b; unfold W; bv_decide

theorem patchW_opc (w : W) (off : Int) : patchW w off &&& 0x7f = w &&& 0x7f := by
  unfold patchW; split
  · exact retB_opc w off
  · exact retJ_opc w off

@[simp] theorem patchW_idem (w : W) (off : Int) : patchW (patchW w off) off = patchW w off := by
  unfold patchW
  by_cases h : w &&& 0x7f = 0x63
  · rw [if_pos h, if_pos (by rw [retB_opc]; exact h), retB_idem]
  · rw [if_neg h, if_neg (by rw [retJ_opc]; exact h), retJ_idem]

@[simp] theorem patchOk_patchW (w : W) (off off' : Int) : patchOk (patchW w off) off' = patchOk w off' := by
  simp only [patchOk, patchW_opc]

theorem patchW_encB {rs2 rs1 f3 : Nat} (off off' : Int) (h1 : rs2 < 32) (h2 : rs1 < 32) (h3 : f3 < 8) :
    patchW (encB off' rs2 rs1 f3) off = encB off rs2 rs1 f3 := by
  rw [patchW, if_pos (encB_opc _ _ _ _)]; exact encB_patch off off' h1 h2 h3

theorem patchW_encJ {rd : Nat} (off off' : Int) (h1 : rd < 32) :
    patchW (encJ off' rd) off = encJ off rd := by
  rw [patchW, if_neg (encJ_opc _ _)]; exact encJ_patch off off' h1

theorem patchOk_encB (off off' : Int) (rs2 rs1 f3 : Nat) :
    patchOk (encB off' rs2 rs1 f3) off = decide (-4096 ≤ off ∧ off < 4096) := by
  rw [patchOk, if_pos (encB_opc _ _ _ _)]

theorem patchOk_encJ (off off' : Int) (rd : Nat) :
    patchOk (encJ off' rd) off = decide (-(2 ^ 20) ≤ off ∧ off < 2 ^ 20) := by
  rw [patchOk, if_neg (encJ_opc _ _)]

/-- The offset `patchTo at t` uses. -/
abbrev poff (at_ t : Nat) : Int := ((t : Int) - at_) * 4

theorem exec_patchTo (at_ t : Nat) (i : JIn) (s : JS) :
    exec (patchTo at_ t) i s = ((), { s with
      buf := s.buf.set at_ (patchW (s.buf.getD at_ 0) (poff at_ t)),
      failed := s.failed || !patchOk (s.buf.getD at_ 0) (poff at_ t) }) := by
  simp only [patchTo, exec_bind, exec_get, patchW, patchOk, poff]
  by_cases h : s.buf.getD at_ 0 &&& 0x7f = 0x63 <;> simp only [h, if_true, if_false, exec_ite]
  · by_cases ho : ((t : Int) - at_) * 4 < -4096 ∨ 4096 ≤ ((t : Int) - at_) * 4
    · simp only [ho, if_true, exec_bind, fail, exec_modify, retB]
      congr 2; simp; omega
    · simp only [ho, if_false, exec_bind, exec_modify, retB]
      congr 2; simp; omega
  · by_cases ho : ((t : Int) - at_) * 4 < -(2 ^ 20) ∨ 2 ^ 20 ≤ ((t : Int) - at_) * 4
    · simp only [ho, if_true, exec_bind, fail, exec_modify, retJ]
      congr 2; simp; omega
    · simp only [ho, if_false, exec_bind, exec_modify, retJ]
      congr 2; simp; omega

/-- The code index of the bytecode pc `t` (by the pc map of `s`). -/
abbrev tgtOf (s : JS) (t : Nat) : Nat := (s.pcMap.getD t (-1)).toNat

theorem getD_set_ne {l : List W} {a k : Nat} {w : W} (h : a ≠ k) : (l.set a w).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_eq {l : List W} {k : Nat} {w : W} (h : k < l.length) : (l.set k w).getD k 0 = w := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- **`genFixups`** patches each jump to a bytecode pc `t` to the code of `t`, unless it fails. -/
theorem genFixups_exec (fs : List (Nat × Nat)) (i : JIn) (s : JS) (hd : (fs.map Prod.fst).Nodup) :
    let s' := (exec (genFixups fs) i s).2
    s'.pcMap = s.pcMap ∧ s'.buf.length = s.buf.length ∧
    (∀ k, (∀ t, (k, t) ∉ fs) → s'.buf.getD k 0 = s.buf.getD k 0) ∧
    (s'.failed = false → s.failed = false ∧ ∀ k t, (k, t) ∈ fs → k < s.buf.length →
      0 ≤ s.pcMap.getD t (-1) ∧ patchOk (s.buf.getD k 0) (poff k (tgtOf s t)) = true ∧
      s'.buf.getD k 0 = patchW (s.buf.getD k 0) (poff k (tgtOf s t))) := by
  induction fs generalizing s with
  | nil => simp [genFixups, exec]
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [genFixups, exec_bind, exec_get]
    by_cases hneg : s.pcMap.getD t (-1) < 0
    · simp only [if_pos hneg, fail, exec_bind, exec_modify]
      obtain ⟨h1, h2, h3, h4⟩ := ih { s with failed := true } hd.2
      refine ⟨h1, h2, fun k hk => h3 k (fun t' h => hk t' (List.mem_cons_of_mem _ h)), fun hf => ?_⟩
      have := (h4 hf).1; simp at this
    · simp only [if_neg hneg, exec_bind, exec_patchTo]
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hd.2
      refine ⟨h1, by rw [h2, List.length_set], fun k hk => ?_, fun hf => ?_⟩
      · rw [h3 k (fun t' h => hk t' (List.mem_cons_of_mem _ h))]
        exact getD_set_ne (fun he => hk t (he ▸ List.mem_cons_self))
      · obtain ⟨hf1, hf2⟩ := h4 hf
        simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hf1
        refine ⟨hf1.1, fun k t' hm hk => ?_⟩
        rcases List.mem_cons.1 hm with he | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          refine ⟨by omega, hf1.2, ?_⟩
          rw [h3 k (fun t'' h => hd.1 (List.mem_map.2 ⟨_, h, rfl⟩)), getD_set_eq hk]
        · have hne : a ≠ k := fun he => hd.1 (List.mem_map.2 ⟨_, he ▸ hm, rfl⟩)
          have := hf2 k t' hm (by rw [List.length_set]; exact hk)
          simp only [getD_set_ne hne] at this
          exact this

end JuicySteak.Jit
