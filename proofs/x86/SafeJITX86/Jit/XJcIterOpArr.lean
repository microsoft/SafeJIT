import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpCond5
import SafeJITX86.Jit.XJcIterOpGG
import SafeJITX86.Jit.XJcIterOpCst
import SafeJITX86.Jit.XSize

/-! # `xji_case` for the array opcodes `NEW_ARRAY` … `GET_LENGTH`: model lemmas and shared helpers -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `storeStack`'s update of the type arrays. -/
def xjo12Sst (s : JS) (k t : Nat) : JS := { s with stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) }

theorem xjo12_genInsn_38 (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 38 d) i s = (0,
      let D := ((i.fc.nlocals : Int) + (d - (i.fc.u16 (pc + 1) : Int))) * 8
      xjo12Sst (jexec (emit 0 1 0x89 0 true 3 D) i (jexec (CALL_M 13 48) i
        (jexec (LI 6 (i.fc.u16 (pc + 1) : Int)) i (jexec (emit 0 1 0x8d 7 true 3 D) i s).2).2).2).2
        (d - (i.fc.u16 (pc + 1) : Int)).toNat 0) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, jexec_emit,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.JMP,
    Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, loadStack, storeStack, stackOff, STORE, LOAD, LEA,
    callHelper, H_NEW_ARRAY, R_HELPERS, RAX, RDI, RSI,
    R_SLOTS, AT_UNKNOWN, xjo12Sst, R13, RBX]

theorem xjo12_genInsn_41 (pc : Nat) (d : Int) (i : JIn) (s : JS) (hfk : ¬ fbAt i pc = 0) :
    jexec (genInsn pc 41 d) i s = (0,
      let D := ((i.fc.nlocals : Int) + (d - 1)) * 8
      let s1 := (jexec (emit 0 1 0x8b 7 true 3 D) i s).2
      if strategy i pc = 4 then
        xjo12Sst (jexec (emit 0 1 0x89 0 true 3 D) i (jexec (boxInt 0) i
          (jexec (emit 0 0 0x8b 0 true 7 4) i (jexec (guardArray 7 (d - 1)) i s1).2).2).2).2 (d - 1).toNat 1
      else
        xjo12Sst (jexec (emit 0 1 0x89 0 true 3 D) i (jexec (CALL_M 13 40) i s1).2).2 (d - 1).toNat 0) := by
  have hcf : collectsFeedback 41 = true := by decide
  simp only [genInsn, jexec_bind, jexec_read, hcf, hfk, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, and_false, false_and, if_false, if_true,
    ite_false, ite_true, true_and, and_true, false_or, or_false, not_false_eq_true, not_true_eq_false,
    Nat.reduceEqDiff, decide_true, decide_false]
  simp only [genGetLength, jexec_bind, jexec_read, loadStack, stackOff, storeStack, LOAD, STORE, LOAD32,
    callHelper, S_ARRAY, RDI, RAX, R_SLOTS, R_HELPERS, R13, RBX, H_GET_LENGTH, AR_LEN, AT_INT, AT_UNKNOWN, jexec_pure]
  by_cases h : strategy i pc = 4
  · simp [h, jexec_bind, xjo12Sst]
  · simp [h, jexec_bind, xjo12Sst]

theorem xjo12_genInsn_39 (pc : Nat) (d : Int) (i : JIn) (s : JS) (hfk : ¬ fbAt i pc = 0) :
    jexec (genInsn pc 39 d) i s = (0,
      let Da := ((i.fc.nlocals : Int) + (d - 2)) * 8
      let s1 := (jexec (emit 0 1 0x8b 6 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) i
        (jexec (emit 0 1 0x8b 7 true 3 Da) i s).2).2
      if strategy i pc = 4 then
        xjo12Sst (jexec (emit 0 1 0x89 0 true 3 Da) i (jexec (emit 0 1 0x8b 0 true 11 0) i
          (jexec elemAddr i (jexec (guardInt 6 (d - 1)) i
            (jexec (guardArray 7 (d - 2)) i s1).2).2).2).2).2 (d - 2).toNat 0
      else
        xjo12Sst (jexec (emit 0 1 0x89 0 true 3 Da) i (jexec (CALL_M 13 24) i s1).2).2 (d - 2).toNat 0) := by
  have hcf : collectsFeedback 39 = true := by decide
  simp only [genInsn, jexec_bind, jexec_read, hcf, hfk, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, and_false, false_and, if_false, if_true,
    ite_false, ite_true, true_and, and_true, false_or, or_false, not_false_eq_true, not_true_eq_false,
    Nat.reduceEqDiff, decide_true, decide_false]
  simp only [genGetElem, jexec_bind, jexec_read, loadStack, stackOff, storeStack, LOAD, STORE,
    callHelper, S_ARRAY, RDI, RSI, RAX, T0, R11, R_SLOTS, R_HELPERS, R13, RBX, H_GET_ELEM, AT_UNKNOWN,
    jexec_pure]
  by_cases h : strategy i pc = 4
  · simp [h, jexec_bind, xjo12Sst]
  · simp [h, jexec_bind, xjo12Sst]

end SafeJIT.X86.Jit
