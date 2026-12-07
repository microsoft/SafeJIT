import SafeJIT.X86.Jit.XFinal
import SafeJIT.X86.Jit.XSize

/-! # `genInsn` by cases (for `gen_insn`'s dispatch, `XG/GenInsn`) -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xgins_m_fb (pc op : Nat) (d : Int) (i : JIn) (s : JS) (h : collectsFeedback op ∧ fbAt i pc = 0) :
    jexec (genInsn pc op d) i s = (0, (jexec (deoptIf none) i s).2) := by
  simp only [genInsn, jexec_bind, jexec_read, if_pos h]; rfl

set_option hygiene false in
macro "xgins_m_tac" : tactic => `(tactic| (
  unfold genInsn
  rw [jexec_bind, jexec_read]
  dsimp only
  rw [if_neg h]
  -- `delta` (unlike `simp`) also unfolds the constants in the `Decidable` instances.
  try delta Op.CONST Op.POP Op.DUP Op.DUP2 Op.GET_LOCAL Op.SET_LOCAL Op.GET_GLOBAL Op.SET_GLOBAL Op.JMP Op.JMP_IF_FALSE Op.JMP_IF_TRUE Op.CALL Op.RETURN Op.NEW_ARRAY Op.GET_ELEM Op.SET_ELEM Op.GET_LENGTH
  simp (disch := omega) only [if_pos, if_neg]
  try rw [jexec_bind]
  try rfl))

section
variable (pc : Nat) (d : Int) (i : JIn) (s : JS)

theorem xgins_m_const (h : ¬(collectsFeedback 0 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 0 d) i s = (0, (jexec (genConst (i.consts.getD (i.fc.u16 (pc + 1)) 0) d) i s).2) := by
  xgins_m_tac
theorem xgins_m_pop (h : ¬(collectsFeedback 1 ∧ fbAt i pc = 0)) : jexec (genInsn pc 1 d) i s = (0, s) := by
  xgins_m_tac
theorem xgins_m_dup (h : ¬(collectsFeedback 2 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 2 d) i s = (0, (jexec (genDup d) i s).2) := by xgins_m_tac
theorem xgins_m_dup2 (h : ¬(collectsFeedback 3 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 3 d) i s = (0, (jexec (genDup2 d) i s).2) := by xgins_m_tac
theorem xgins_m_getLocal (h : ¬(collectsFeedback 4 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 4 d) i s = (0, (jexec (genGetLocal (i.fc.u16 (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_setLocal (h : ¬(collectsFeedback 5 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 5 d) i s = (0, (jexec (genSetLocal (i.fc.u16 (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_getGlobal (h : ¬(collectsFeedback 6 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 6 d) i s = (0, (jexec (genGetGlobal (i.fc.u16 (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_setGlobal (h : ¬(collectsFeedback 7 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 7 d) i s = (0, (jexec (genSetGlobal (i.fc.u16 (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_jmp (h : ¬(collectsFeedback 33 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 33 d) i s = (0, (jexec (jumpToPcIf none (i.fc.u16 (pc + 1))) i s).2) := by xgins_m_tac
theorem xgins_m_cond (op : Nat) (hop : op = 34 ∨ op = 35) (h : ¬(collectsFeedback op ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s = (0, (jexec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2) := by
  xgins_m_tac
theorem xgins_m_call (h : ¬(collectsFeedback 36 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 36 d) i s = (0, (jexec (genCall (i.fc.byte (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_return (h : ¬(collectsFeedback 37 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 37 d) i s = (0, (jexec (genReturn d) i s).2) := by xgins_m_tac
theorem xgins_m_newArray (h : ¬(collectsFeedback 38 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 38 d) i s = (0, (jexec (genNewArray (i.fc.u16 (pc + 1)) d) i s).2) := by xgins_m_tac
theorem xgins_m_getElem (h : ¬(collectsFeedback 39 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 39 d) i s = (0, (jexec (genGetElem pc d) i s).2) := by xgins_m_tac
theorem xgins_m_setElem (h : ¬(collectsFeedback 40 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 40 d) i s = (0, (jexec (genSetElem pc d) i s).2) := by xgins_m_tac
theorem xgins_m_getLength (h : ¬(collectsFeedback 41 ∧ fbAt i pc = 0)) :
    jexec (genInsn pc 41 d) i s = (0, (jexec (genGetLength pc d) i s).2) := by xgins_m_tac
theorem xgins_m_obj (op : Nat) (hop : 42 ≤ op ∧ op ≤ 44) (h : ¬(collectsFeedback op ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s = (0, (jexec (genObjOp pc d) i s).2) := by xgins_m_tac
theorem xgins_m_unop (op : Nat) (hop : 27 ≤ op ∧ op ≤ 32) (h : ¬(collectsFeedback op ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s = (0, (jexec (genUnop pc op d) i s).2) := by
  have hb : isBinop op = false := by simp [isBinop]; simp [Op.ADD, Op.SNE]; omega
  xgins_m_tac
  simp only [hb, Bool.false_eq_true, if_false, jexec_bind, jexec_pure]

theorem xgins_m_binop (op : Nat) (hop : 8 ≤ op ∧ op ≤ 26) (h : ¬(collectsFeedback op ∧ fbAt i pc = 0))
    (hf : ¬(isCompare op ∧ pc + opSize op < i.fc.len ∧
      (i.fc.byte (pc + opSize op) = 34 ∨ i.fc.byte (pc + opSize op) = 35) ∧ i.tgts.getD (pc + opSize op) 0 = 0)) :
    jexec (genInsn pc op d) i s = (0, (jexec (genBinop pc op d none) i s).2) := by
  have hb : isBinop op = true := by simp [isBinop]; simp [Op.ADD, Op.SNE]; omega
  xgins_m_tac

theorem xgins_m_fused (op : Nat) (hop : 8 ≤ op ∧ op ≤ 26) (h : ¬(collectsFeedback op ∧ fbAt i pc = 0))
    (hf : isCompare op ∧ pc + opSize op < i.fc.len ∧
      (i.fc.byte (pc + opSize op) = 34 ∨ i.fc.byte (pc + opSize op) = 35) ∧ i.tgts.getD (pc + opSize op) 0 = 0) :
    jexec (genInsn pc op d) i s = (opSize (i.fc.byte (pc + opSize op)),
      let s' := (jexec (genBinop pc op d (some (i.fc.byte (pc + opSize op), i.fc.u16 (pc + opSize op + 1)))) i s).2
      { s' with pcMap := s'.pcMap.set (pc + opSize op) (-1) }) := by
  have hb : isBinop op = true := by simp [isBinop]; simp [Op.ADD, Op.SNE]; omega
  xgins_m_tac

end

end SafeJIT.X86.Jit
