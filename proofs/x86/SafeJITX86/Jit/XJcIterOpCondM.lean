import SafeJITX86.Jit.Frame

/-! # `xji_case` for `JMP_IF_FALSE`/`JMP_IF_TRUE` (`0x40be66`): `genCondJump`: model lemmas. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep
open Std.Do

/-- `genCondJump` up to its final jump. -/
def xjo14CjPre (pc : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  let s := strategy (← read) pc
  loadStack RDI k
  if s = S_BOOL ∨ (← stypeAt k) = AT_BOOL then
    guardBool RDI k
    ALU ALU_CMP 1 RDI R_FALSE
  else if s = S_INT then
    guardInt RDI k
    TEST 0 RDI RDI
  else
    callHelper H_TRUTHY
    MOVZX8 RAX RAX
    TEST 0 RAX RAX

theorem xjo14_cj_split (pc op : Nat) (d : Int) (t : Nat) :
    genCondJump pc op d t =
      (xjo14CjPre pc d >>= fun _ => jumpToPcIf (some (if op = 35 then 5 else 4)) t) := by
  simp only [genCondJump, xjo14CjPre, bind_assoc, Sep.Op.JMP_IF_TRUE, CC_NE, CC_E]
  refine bind_congr fun i => bind_congr fun _ => bind_congr fun t => ?_
  split <;> (try split) <;> simp only [bind_assoc]

theorem xjo14_cj_jexec (pc op : Nat) (d : Int) (t : Nat) (i : JIn) (s : JS) :
    jexec (genCondJump pc op d t) i s =
      jexec (jumpToPcIf (some (if op = 35 then 5 else 4)) t) i (jexec (xjo14CjPre pc d) i s).2 := by
  rw [xjo14_cj_split, jexec_bind]

@[spec] theorem xjo14_cjPre_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (xjo14CjPre pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [xjo14CjPre]

theorem xjo14_jexec_map {α β} (f : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (f <$> m) i s = (f (jexec m i s).1, (jexec m i s).2) := rfl

theorem xjo14_genInsn_cj (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hb : op = 34 ∨ op = 35)
    (hfk : ¬ (collectsFeedback op = true ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s =
      (0, (jexec (jumpToPcIf (some (if op = 35 then 5 else 4)) (i.fc.u16 (pc + 1))) i
        (jexec (xjo14CjPre pc d) i s).2).2) := by
  have hcf : collectsFeedback op = true := by
    rcases hb with rfl | rfl <;> simp [collectsFeedback, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE]
  have hfk' : ¬ fbAt i pc = 0 := fun e => hfk ⟨hcf, e⟩
  have hn : ¬ (op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 33) := by
    omega
  simp only [not_or] at hn
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n33⟩ := hn
  have hj : (op = 34 ∨ op = 35) = True := eq_true hb
  simp only [genInsn, jexec_bind, jexec_read, hcf, hfk', Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, n0, n1, n2, n3, n4, n5, n6, n7, n33, hj, and_false,
    false_and, if_false, if_true, ite_false, ite_true, true_and, and_true, false_or, or_false,
    not_false_eq_true, not_true_eq_false]
  rw [jexec_pure, xjo14_cj_jexec]

/-- The three paths of `xjo14CjPre`. -/
theorem xjo14_cjPre_eq (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (xjo14CjPre pc d) i s).2 =
      let s1 := (jexec (emit 0 1 0x8b 7 true 3 ((i.fc.nlocals + (d - 1)) * 8)) i s).2
      if strategy i pc = 3 ∨ s1.stype.getD (d - 1).toNat 0 = 3 then
        (jexec (emit 0 1 0x39 15 false 7 0) i (jexec (guardBool 7 (d - 1)) i s1).2).2
      else if strategy i pc = 1 then
        (jexec (emit 0 0 0x85 7 false 7 0) i (jexec (guardInt 7 (d - 1)) i s1).2).2
      else
        (jexec (emit 0 0 0x85 0 false 0 0) i (jexec (emit 0 0 0xfb6 0 false 0 0) i
          (jexec (CALL_M 13 16) i s1).2).2).2 := by
  simp only [xjo14CjPre, jexec_bind, jexec_read, loadStack, stackOff, LOAD, stypeAt, jexec_get]
  simp only [jexec_bind, jexec_pure, jexec_read]
  simp only [ALU, TEST, MOVZX8, callHelper, S_BOOL, AT_BOOL, S_INT, RDI, R_FALSE,
    ALU_CMP, RAX, H_TRUTHY, R_HELPERS, R13, R15, R_SLOTS, RBX, List.getD_eq_getElem?_getD,
    show (7 <<< 3 ||| 1 : Nat) = 57 from rfl, show ((2 : Nat) : Int) * 8 = 16 from rfl]
  split <;> (try split) <;> simp only [jexec_bind] <;> rfl

theorem xjo14_gb_id (r : Nat) (k : Int) (i : JIn) (s : JS) (h : s.stype.getD k.toNat 0 = 3) :
    (jexec (guardBool r k) i s).2 = s := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardBool, jexec_bind, stypeAt, h, AT_BOOL]

end SafeJIT.X86.Jit

