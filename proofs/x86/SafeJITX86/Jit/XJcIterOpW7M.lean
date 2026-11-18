import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XJcIterStubG
import SafeJITX86.Jit.XStepCode

/-! # `xji_case` for `CALL` and `RETURN`: the model -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The code of `RETURN` before the jump to the epilogue. -/
def xjo7RetS (d : Int) (i : JIn) (s : JS) : JS :=
  (jexec (emit 0 0 0x31 0 false 0 0) i (jexec (emit 0 1 0x89 0 true 5 24) i
    (jexec (emit 0 1 0x8b 0 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) i s).2).2).2

theorem xjo7_genInsn_ret (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 37 d) i s = (0, { xjo7RetS d i s with
      buf := xjSet4 ((xjo7RetS d i s).buf ++ branchFwdB none) ((xjo7RetS d i s).buf.length + 1)
        (relTo ((xjo7RetS d i s).buf.length + 1) (xjo7RetS d i s).epilogue) }) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.JMP,
    Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]
  simp [jumpBack, jumpFwd, branchFwd, jexec_bind, loadStack, stackOff, LOAD, STORE, ALU, ALU_XOR,
    xjexec_patchTo, jexec_emit, xjo7RetS, put8, put32, len, branchFwdB, R_SLOTS, R_FRAME, F_RET, RAX, RBX, RBP]
  have e : ∀ a b c n : Nat, n + (a + (b + (c + 5))) - 4 = n + (a + (b + c)) + 1 := by intros; omega
  simp only [e, stB]
  rfl

/-- The code of `CALL` (`k = d - 1 - argc`). -/
theorem xjo7_genInsn_call (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 36 d) i s = (0, { s with
      buf := s.buf ++ emitB 0 1 0x89 5 false 7 0 ++
        liB 6 ((i.fc.nlocals : Int) + (d - 1 - i.fc.byte (pc + 1))) ++ liB 2 (i.fc.byte (pc + 1)) ++
        callMB R_HELPERS 56 ++ emitB 0 1 0x89 0 true 3 (((i.fc.nlocals : Int) + (d - 1 - i.fc.byte (pc + 1))) * 8),
      stype := s.stype.set (d - 1 - i.fc.byte (pc + 1)).toNat 0,
      ssrc := s.ssrc.set (d - 1 - i.fc.byte (pc + 1)).toNat (-1) }) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.JMP,
    Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, MOV, jexec_emit,
    jexec_LI, callHelper, H_CALL, jexec_CALL_M, storeStack, STORE, stackOff, R_SLOTS, RAX, AT_UNKNOWN,
    R_FRAME, RDI, RSI, RDX, RBX, RBP]

end SafeJIT.X86.Jit
