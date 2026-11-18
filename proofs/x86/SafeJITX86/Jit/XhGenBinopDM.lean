/-
`gen_binop`, the `S_DOUBLE` path: the model (`Jit.genBinop` with `strategy = S_DOUBLE`) as
appended bytes.
-/
import SafeJITX86.Jit.Xh14LdBase
import SafeJITX86.Jit.XhGenBinopU
import SafeJITX86.Jit.XSize
import SafeJITX86.Jit.XStepCode

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

theorem xgbd_jexec_canonNan (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.canonNan Jit.RAX) i s = ((), { s with buf := s.buf ++ Jit.canonNanB Jit.RAX }) := by
  have hp : ∀ (a : Nat) (i : Jit.JIn) (s : Jit.JS),
      Jit.jexec (Jit.patchHere a) i s = ((), { s with buf := Jit.xjSet4 s.buf a (Jit.relTo a s.buf.length) }) :=
    fun _ _ _ => rfl
  simp only [Jit.canonNan, Jit.jexec_bind, Jit.ALU, Jit.jexec_emit, Jit.jexec_branchFwdB, Jit.jexec_LI, hp]
  simp only [Jit.canonNanB, Jit.branchFwdB, Prod.mk.injEq, true_and]
  congr 1
  generalize Jit.emitB 0 1 (Jit.ALU_CMP <<< 3 ||| 1) Jit.R_INTBOX false Jit.RAX 0 = A
  generalize Jit.liB Jit.RAX Jit.CANON_NAN.toInt = L
  generalize BitVec.ofNat 8 (0x80 ||| Jit.CC_B) = c
  have key : ∀ P : List Byte, Jit.xjSet4 (P ++ ([15, c] ++ Jit.le32 0) ++ L) ((P ++ ([15, c] ++ Jit.le32 0)).length - 4)
      (Jit.relTo ((P ++ ([15, c] ++ Jit.le32 0)).length - 4) (P ++ ([15, c] ++ Jit.le32 0) ++ L).length) =
      P ++ ([15, c] ++ Jit.le32 (BitVec.ofNat 32 L.length) ++ L) := by
    intro P
    have e : (P ++ ([15, c] ++ Jit.le32 0)).length - 4 = (P ++ [15]).length + 1 := by simp [Jit.le32]
    have e2 : Jit.relTo ((P ++ [15]).length + 1) (P ++ ([15, c] ++ Jit.le32 0) ++ L).length =
        BitVec.ofNat 32 L.length := by
      simp only [Jit.relTo, List.length_append, Jit.le32, List.length_cons, List.length_nil]
      rw [← BitVec.ofInt_natCast]; congr 1; omega
    rw [e, e2]
    have := Jit.xjSet4_mid (P ++ [15]) L c (BitVec.ofNat 32 L.length)
    have e3 : P ++ ([15, c] ++ Jit.le32 0) ++ L = P ++ [15] ++ (c :: [0, 0, 0, 0] ++ L) := by simp [Jit.le32]
    rw [e3, this]
    simp
  have := key (s.buf ++ A)
  simp only [List.append_assoc] at this ⊢
  exact this

theorem xgbd_jexec_canonNan0 (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.canonNan 0) i s = ((), { s with buf := s.buf ++ Jit.canonNanB Jit.RAX }) :=
  xgbd_jexec_canonNan i s

/-- `loadDouble` keeps the fixups, the `pcMap` and the types, and appends at most 128 bytes. -/
theorem xgbd_ld (x k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2.fix = s.fix ∧
    (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2.pcMap = s.pcMap ∧
    (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2.stype = s.stype ∧
    (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2.ssrc = s.ssrc ∧
    (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2.buf.length ≤ s.buf.length + 128 := by
  refine ⟨?_, ?_, ?_, ?_, (Jit.xg_loadDouble x k).le i s⟩ <;>
  · rw [xld_model]
    split
    · rfl
    split
    · rfl
    simp only [xldGen, xldDe]
    split <;> rfl

/-- The SSE opcode of `ADDSD`/`SUBSD`/`MULSD`/`DIVSD`. -/
def xgbdOpc (op : Nat) : Nat :=
  if op = 8 then 0xf58 else if op = 9 then 0xf5c else if op = 10 then 0xf59 else 0xf5e

/-- The two `loadDouble`s. -/
def xgbdS2 (i : Jit.JIn) (s : Jit.JS) (d : Nat) : Jit.JS :=
  (Jit.jexec (Jit.loadDouble 1 ((d - 1 : Nat) : Int)) i (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).2).2

/-- The arithmetic bytes after the loads. -/
def xgbdArB (op nl k : Nat) : List Byte :=
  Jit.emitB 0xf2 0 (xgbdOpc op) 0 false 1 0 ++ Jit.emitB 0x66 1 0xf7e 0 false 0 0 ++ Jit.canonNanB Jit.RAX ++
    xgboStB nl k

/-- The compare bytes of `genDblCompare op`. -/
def xgbdCmpB (op : Nat) : List Byte :=
  if op = 19 then Jit.emitB 0x66 0 0xf2e 1 false 0 0 ++ Jit.emitB 0 0 0xf97 0 false 0 0
  else if op = 21 then Jit.emitB 0x66 0 0xf2e 0 false 1 0 ++ Jit.emitB 0 0 0xf97 0 false 0 0
  else if op = 20 then Jit.emitB 0x66 0 0xf2e 1 false 0 0 ++ Jit.emitB 0 0 0xf93 0 false 0 0
  else if op = 22 then Jit.emitB 0x66 0 0xf2e 0 false 1 0 ++ Jit.emitB 0 0 0xf93 0 false 0 0
  else Jit.emitB 0x66 0 0xf2e 0 false 1 0 ++ Jit.emitB 0 0 0xf94 0 false 0 0 ++
    Jit.emitB 0 0 0xf9b 0 false 1 0 ++ Jit.emitB 0 0 0x21 1 false 0 0

/-- `op` negates the equality (`NE`, `SNE`). -/
def xgbdNeg (op : Nat) : Prop := op = 24 ∨ op = 26

instance (op : Nat) : Decidable (xgbdNeg op) := by unfold xgbdNeg; infer_instance

/-- The unfused compare's bytes after the compare. -/
def xgbdUnB (op nl k : Nat) : List Byte :=
  Jit.emitB 0 0 0xfb6 0 false 0 0 ++ (if xgbdNeg op then aluI8B 6 0 0 1 else []) ++
    Jit.emitB 0 1 9 15 false 0 0 ++ xgboStB nl k

abbrev xgbdTestB : List Byte := Jit.emitB 0 0 0xfb6 0 false 0 0 ++ Jit.emitB 0 0 0x85 0 false 0 0

theorem xgbd_jexec_cmp (op : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genDblCompare op) i s).2 = { s with buf := s.buf ++ xgbdCmpB op } := by
  unfold Jit.genDblCompare xgbdCmpB
  simp only [Jit.Op.LT, Jit.Op.GT, Jit.Op.LE, Jit.Op.GE]
  split
  · simp only [Jit.jexec_bind, Jit.UCOMISD, Jit.SETCC, Jit.jexec_emit, List.append_assoc]; rfl
  split
  · simp only [Jit.jexec_bind, Jit.UCOMISD, Jit.SETCC, Jit.jexec_emit, List.append_assoc]; rfl
  split
  · simp only [Jit.jexec_bind, Jit.UCOMISD, Jit.SETCC, Jit.jexec_emit, List.append_assoc]; rfl
  split
  · simp only [Jit.jexec_bind, Jit.UCOMISD, Jit.SETCC, Jit.jexec_emit, List.append_assoc]; rfl
  simp only [Jit.jexec_bind, Jit.UCOMISD, Jit.SETCC, Jit.ALU, Jit.jexec_emit, List.append_assoc]; rfl

/-- Simp set for `genBinop` under `S_DOUBLE`. -/
theorem xgbd_sd : (Jit.S_DOUBLE = Jit.S_INT) = False := by decide

theorem xgbd_jexec_ar {pc op d : Nat} {br : Option (Nat × Nat)} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc = Jit.S_DOUBLE) (hd : 2 ≤ d) (hop : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11) :
    (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2 =
      let s2 := xgbdS2 i s d
      { s2 with buf := s2.buf ++ xgbdArB op i.fc.nlocals (d - 2),
                stype := s2.stype.set (d - 2) 2, ssrc := s2.ssrc.set (d - 2) (-1) } := by
  have e3 : ((i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have hm : ∀ (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS), Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) :=
    fun _ _ _ => rfl
  have e1 : (d : Int) - 2 = ((d - 2 : Nat) : Int) := by omega
  have e2 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold Jit.genBinop
  simp only [Jit.jexec_bind, Jit.jexec_read, hst, e1, e2, xgbd_sd, ite_true, ite_false, SafeJIT.Sep.Op.ADD,
    Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.NE, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.JMP_IF_TRUE, Jit.XMM0,
    Jit.XMM1, Jit.RAX, Jit.AT_DOUBLE, Jit.AT_BOOL, Jit.CC_NE, Jit.CC_E, Jit.ALU_XOR]
  rw [show (Jit.jexec (Jit.loadDouble 1 ((d - 1 : Nat) : Int)) i
      (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).snd).snd = xgbdS2 i s d from rfl]
  generalize xgbdS2 i s d = s2
  rcases hop with rfl | rfl | rfl | rfl <;>
  simp only [Jit.jexec_bind, Jit.ADDSD, Jit.SUBSD, Jit.MULSD, Jit.DIVSD, Jit.MOVQ_RX, Jit.jexec_emit,
    xgbd_jexec_canonNan0, Jit.storeStack, Jit.stackOff, Jit.STORE, Jit.jexec_read, Jit.jexec_pure, e3, hm, xgbdArB,
    Jit.R_SLOTS, Jit.RBX,
    xgboStB, xgbdOpc, List.append_assoc, Int.toNat_natCast, ite_true, ite_false, true_or, or_true, or_false,
    false_or, Nat.reduceEqDiff, reduceIte]
  all_goals rfl

theorem xgbd_jexec_un {pc op d : Nat} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc = Jit.S_DOUBLE) (hd : 2 ≤ d) (hop : ¬ (op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11)) :
    (Jit.jexec (Jit.genBinop pc op (d : Int) none) i s).2 =
      let s2 := xgbdS2 i s d
      { s2 with buf := s2.buf ++ xgbdCmpB op ++ xgbdUnB op i.fc.nlocals (d - 2),
                stype := s2.stype.set (d - 2) 3, ssrc := s2.ssrc.set (d - 2) (-1) } := by
  have e3 : ((i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have hm : ∀ (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS), Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) :=
    fun _ _ _ => rfl
  have e1 : (d : Int) - 2 = ((d - 2 : Nat) : Int) := by omega
  have e2 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold Jit.genBinop
  simp only [Jit.jexec_bind, Jit.jexec_read, hst, e1, e2, xgbd_sd, ite_true, ite_false, SafeJIT.Sep.Op.ADD,
    Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.NE, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.JMP_IF_TRUE, Jit.XMM0,
    Jit.XMM1, Jit.RAX, Jit.AT_DOUBLE, Jit.AT_BOOL, Jit.CC_NE, Jit.CC_E, Jit.ALU_XOR]
  rw [show (Jit.jexec (Jit.loadDouble 1 ((d - 1 : Nat) : Int)) i
      (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).snd).snd = xgbdS2 i s d from rfl]
  rw [if_neg hop]
  generalize xgbdS2 i s d = s2
  by_cases hn : op = 24 ∨ op = 26
  · simp only [hn, ite_true, Jit.jexec_bind, Jit.MOVZX8, Jit.jexec_emit, Jit.xjexec_ALUI8 _ _ _ _ (by decide : (-128 : Int) ≤ 1 ∧ (1 : Int) < 128), Jit.boxBool, Jit.ALU, Jit.ALU_OR, Jit.R_FALSE,
      Jit.storeStack, Jit.stackOff, Jit.STORE, Jit.jexec_read, Jit.jexec_pure, e3, hm, xgbdUnB, Jit.R_SLOTS, Jit.RBX, Jit.R15, xgboStB,
      List.append_assoc, Int.toNat_natCast, xgbd_jexec_cmp, xgbdNeg]
    rfl
  · simp only [hn, ite_false, Jit.jexec_bind, Jit.MOVZX8, Jit.jexec_emit, Jit.boxBool, Jit.ALU, Jit.ALU_OR, Jit.R_FALSE,
      Jit.storeStack, Jit.stackOff, Jit.STORE, Jit.jexec_read, Jit.jexec_pure, e3, hm, xgbdUnB, Jit.R_SLOTS, Jit.RBX, Jit.R15, xgboStB,
      List.append_assoc, Int.toNat_natCast, xgbd_jexec_cmp, xgbdNeg, List.nil_append, List.append_nil]
    rfl

theorem xgbd_jexec_fu {pc op d o t : Nat} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc = Jit.S_DOUBLE) (hd : 2 ≤ d) (hop : ¬ (op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11)) :
    (Jit.jexec (Jit.genBinop pc op (d : Int) (some (o, t))) i s).2 =
      (Jit.jexec (Jit.jumpToPcIf (some (if (o = 35) ≠ xgbdNeg op then 5 else 4)) t) i
        { xgbdS2 i s d with buf := (xgbdS2 i s d).buf ++ xgbdCmpB op ++ xgbdTestB }).2 := by
  have e1 : (d : Int) - 2 = ((d - 2 : Nat) : Int) := by omega
  have e2 : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
  unfold Jit.genBinop
  simp only [Jit.jexec_bind, Jit.jexec_read, hst, e1, e2, xgbd_sd, ite_true, ite_false, SafeJIT.Sep.Op.ADD,
    Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.NE, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.JMP_IF_TRUE, Jit.XMM0,
    Jit.XMM1, Jit.RAX, Jit.AT_DOUBLE, Jit.AT_BOOL, Jit.CC_NE, Jit.CC_E, Jit.ALU_XOR]
  rw [show (Jit.jexec (Jit.loadDouble 1 ((d - 1 : Nat) : Int)) i
      (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).snd).snd = xgbdS2 i s d from rfl]
  rw [if_neg hop]
  generalize xgbdS2 i s d = s2
  simp only [Jit.jexec_bind, Jit.MOVZX8, Jit.TEST, Jit.jexec_emit, xgbd_jexec_cmp, xgbdTestB, List.append_assoc,
    Option.map_some, Option.some.injEq, xgbdNeg]
  rfl

end SafeJIT.X86.Sep
