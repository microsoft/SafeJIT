import SafeJITX86.Jit.XJcIterOpBase

/-! # `xji_case` for the object instructions (`NEW_OBJECT`, `GET_PROP`, `SET_PROP`): the model

The code generators of `genObjOp`, cut at the points where the binary's code is split into
segments. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo10_genInsn (pc op : Nat) (d : Int) (i : JIn) (s : JS) (h1 : 42 ≤ op) (h2 : op ≤ 44) :
    jexec (genInsn pc op d) i s = (0, (jexec (genObjOp pc d) i s).2) := by
  rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;>
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    ]

/-! ## `NEW_OBJECT` -/

theorem xjo10_gen42 (pc : Nat) (d : Int) (i : JIn) (s : JS) (h : i.fc.byte pc = 42) :
    jexec (genObjOp pc d) i s = ((), { s with
      buf := s.buf ++ callMB R_HELPERS 64 ++ emitB 0 1 0x89 0 true 3 (((i.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d.toNat 0, ssrc := s.ssrc.set d.toNat (-1) }) := by
  simp [genObjOp, h, jexec_bind, Sep.Op.NEW_OBJECT, callHelper, H_NEW_OBJECT, jexec_emit, CALL_M,
    storeStack, STORE, stackOff, R_SLOTS, RAX, AT_UNKNOWN, R_HELPERS, RBX, R13]

/-! ## `GET_PROP` -/

/-- `loadStack RDI k; LI RSI ic; genIcCheck RDI RSI`. -/
def xo10GpA (pc : Nat) (d : Int) : JM (List Nat) := do
  loadStack RDI (d - 1)
  LI RSI (icAddr (← read) pc)
  genIcCheck RDI RSI

/-- `LOAD RCX RSI IC_NEXT; TEST RCX RCX; jne`. -/
def xo10GpB : JM Nat := do
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  branchFwd (some CC_NE)

/-- `LOAD32 RCX RSI IC_SLOT; LOAD T0 T0 OB_SLOTS; shl rcx, (3)` without the immediate. -/
def xo10GpC : JM Unit := do
  LOAD32 RCX RSI IC_SLOT
  LOAD T0 T0 OB_SLOTS
  emit 0 1 0xc1 SH_SHL false RCX 0

/-- `add T0, rcx; mov rax, [T0]; jmp`. -/
def xo10GpD : JM Nat := do
  ALU ALU_ADD 1 T0 RCX
  LOAD RAX T0 0
  jumpFwd

/-- `call [r13 + H_GET_PROP*8]; patch done; storeStack RAX (d - 1)`. -/
def xo10GpE (d : Int) (done : Nat) : JM Unit := do
  callHelper H_GET_PROP
  patchHere done
  storeStack RAX (d - 1) AT_UNKNOWN

theorem xjo10_gen43 (pc : Nat) (d : Int) (i : JIn) (s : JS) (h : i.fc.byte pc = 43) :
    jexec (genObjOp pc d) i s =
      let rA := jexec (xo10GpA pc d) i s
      let rB := jexec xo10GpB i rA.2
      let sC := (jexec xo10GpC i rB.2).2
      let rD := jexec xo10GpD i { sC with buf := sC.buf ++ [3] }
      jexec (xo10GpE d rD.1) i (jexec (patchAll (rA.1 ++ [rB.1])) i rD.2).2 := by
  simp only [genObjOp, genGetProp, xo10GpA, xo10GpB, xo10GpC, xo10GpD, xo10GpE, SHIFTI, jexec_bind,
    jexec_read, h, Sep.Op.NEW_OBJECT, Sep.Op.GET_PROP, bind_assoc, jexec_pure, jexec_put8, ↓reduceIte, if_true, show (43 : Nat) ≠ 42 by decide]
  rfl

end SafeJIT.X86.Jit
