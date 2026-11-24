import SafeJIT.X86.Jit.Traj

/-!
# The code of the x86 JIT prologue, deopt exit and epilogue

`xjStart_eq`: `genPrologue` emits the fixed code `xjProB i ++ xjDeoptB ++ xjEpiB`, records the
deopt exit and the epilogue, and adds no fixups.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

@[simp] theorem xjexec_len (i : JIn) (s : JS) : jexec len i s = (s.buf.length, s) := rfl
theorem xjexec_modifyS (g : JS → JS) (i : JIn) (s : JS) : jexec (modify g : JM Unit) i s = ((), g s) := rfl
@[simp] theorem xjexec_RET (i : JIn) (s : JS) : jexec «RET» i s = ((), { s with buf := s.buf ++ [0xc3] }) := rfl

/-- Sequencing by a known step (without duplicating the state term, unlike `jexec_bind`). -/
theorem xj_seqv {α β} {m : JM β} {k : β → JM α} {i : JIn} {s s' : JS} {b : β}
    (h : jexec m i s = (b, s')) : jexec (m >>= k) i s = jexec (k b) i s' := by
  rw [jexec_bind, h]

/-- Appending code, as an opaque state update (so that long emission sequences do not build
deeply nested structure instances). -/
def xjAB (s : JS) (bs : List (BitVec 8)) : JS := { s with buf := s.buf ++ bs }

theorem xj_seqA {α} {m : JM Unit} {k : Unit → JM α} {i : JIn} {s : JS} {bs : List (BitVec 8)}
    (h : jexec m i s = ((), { s with buf := s.buf ++ bs })) : jexec (m >>= k) i s = jexec (k ()) i (xjAB s bs) := by
  rw [jexec_bind, h]; rfl

theorem xj_JS_ext {a b : JS} (h1 : a.buf = b.buf) (h2 : a.pcMap = b.pcMap) (h3 : a.fix = b.fix)
    (h4 : a.deoptExit = b.deoptExit) (h5 : a.epilogue = b.epilogue) (h6 : a.guards = b.guards)
    (h7 : a.nguardsTotal = b.nguardsTotal) (h8 : a.stype = b.stype) (h9 : a.ssrc = b.ssrc)
    (h10 : a.ltype = b.ltype) (h11 : a.failed = b.failed) (h12 : a.head = b.head)
    (h13 : a.virt = b.virt) (h14 : a.pb = b.pb) (h15 : a.pkind = b.pkind) (h16 : a.parg = b.parg)
    (h17 : a.spb = b.spb) (h18 : a.spk = b.spk) (h19 : a.spa = b.spa) : a = b := by
  cases a; cases b; simp_all

/-- The bytes of `LI d v`. -/
def xjLiB (d : Nat) (v : Int) : List (BitVec 8) :=
  if 0 ≤ v ∧ v ≤ 0xffffffff then
    (if d ≥ 8 then [0x41] else []) ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ le32 (BitVec.ofInt 32 v)
  else if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then
    emitB 0 1 0xc7 0 false d 0 ++ le32 (BitVec.ofInt 32 v)
  else
    [BitVec.ofNat 8 (0x48 ||| d / 8 % 2), BitVec.ofNat 8 (0xb8 ||| d % 8)] ++
      le32 ((BitVec.ofInt 64 v).extractLsb' 0 32) ++ le32 ((BitVec.ofInt 64 v).extractLsb' 32 32)

theorem xjexec_LI (d : Nat) (v : Int) (i : JIn) (s : JS) :
    jexec (LI d v) i s = ((), { s with buf := s.buf ++ xjLiB d v }) := by
  unfold LI xjLiB
  by_cases h1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : d ≥ 8 <;> simp [h2, jexec_bind]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
    · rw [if_pos h2, if_pos h2]; simp [jexec_bind, jexec_emit]
    · rw [if_neg h2, if_neg h2]; simp [jexec_bind, put64]

/-- The bytes of `PUSH r` / `POP r`. -/
def xjPushB (r : Nat) : List (BitVec 8) :=
  (if r ≥ 8 then [0x41] else []) ++ [BitVec.ofNat 8 (0x50 ||| r % 8)]
def xjPopB (r : Nat) : List (BitVec 8) :=
  (if r ≥ 8 then [0x41] else []) ++ [BitVec.ofNat 8 (0x58 ||| r % 8)]

theorem xjexec_pushAll (rs : List Nat) (i : JIn) (s : JS) :
    jexec (pushAll rs) i s = ((), { s with buf := s.buf ++ (rs.map xjPushB).flatten }) := by
  induction rs generalizing s with
  | nil => simp [pushAll]
  | cons r rs ih =>
    simp only [pushAll, PUSH, jexec_bind]
    by_cases h : r ≥ 8 <;> simp [h, jexec_bind, ih, xjPushB]

theorem xjexec_popAll (rs : List Nat) (i : JIn) (s : JS) :
    jexec (popAll rs) i s = ((), { s with buf := s.buf ++ (rs.map xjPopB).flatten }) := by
  induction rs generalizing s with
  | nil => simp [popAll]
  | cons r rs ih =>
    simp only [popAll, POP, jexec_bind]
    by_cases h : r ≥ 8 <;> simp [h, jexec_bind, ih, xjPopB]

/-- The bytes of `ALUI op w d imm` for a small immediate. -/
def xjAluI8B (op w d : Nat) (imm : Int) : List (BitVec 8) :=
  emitB 0 w 0x83 op false d 0 ++ [BitVec.ofInt 8 imm]

theorem xjexec_ALUI8 (op w d : Nat) (imm : Int) (h : -128 ≤ imm ∧ imm < 128) (i : JIn) (s : JS) :
    jexec (ALUI op w d imm) i s = ((), { s with buf := s.buf ++ xjAluI8B op w d imm }) := by
  unfold ALUI; rw [if_pos h]; simp [jexec_bind, jexec_emit, xjAluI8B]

/-- The prologue: save the callee-saved registers, align the stack, set up the frame registers,
load the register locals and jump to the native target. -/
def xjProB (i : JIn) : List (BitVec 8) :=
  (savedRegs.map xjPushB).flatten ++ xjAluI8B ALU_SUB 1 RSP 8 ++ emitB 0 1 0x89 RDI false R_FRAME 0 ++
    ldB R_SLOTS RDI F_SLOTS ++ fillB 0 (xjNl i) ++ emitB 0 0 0xff 4 false RSI 0

/-- The deopt exit: spill the register locals, store the pc and stack pointer into the frame and
return `1`. -/
def xjDeoptB (i : JIn) : List (BitVec 8) :=
  spillB 0 (xjNl i) ++ emitB 0 0 0x89 RAX true R_FRAME F_PC ++ emitB 0 0 0x89 RCX true R_FRAME F_SP ++
    xjLiB RAX 1

/-- The epilogue: restore the stack and the callee-saved registers and return. -/
def xjEpiB : List (BitVec 8) :=
  xjAluI8B ALU_ADD 1 RSP 8 ++ (savedRegs.reverse.map xjPopB).flatten ++ [0xc3]

theorem xjStart_eq (i : JIn) :
    xjStart i = { xjFaState i (initState i) with
      buf := xjProB i ++ xjDeoptB i ++ xjEpiB, deoptExit := (xjProB i).length,
      epilogue := (xjProB i).length + (xjDeoptB i).length } := by
  unfold xjStart genPrologue MOV LOAD STORE32 JMP_R
  rw [xj_seqA (xjexec_pushAll ..), xj_seqA (xjexec_ALUI8 _ _ _ _ (by decide) ..), xj_seqA (jexec_emit ..),
    xj_seqA (jexec_emit ..), xj_seqA (jexec_fillLocals ..), xj_seqA (jexec_emit ..),
    xj_seqv (xjexec_len ..), xj_seqv (xjexec_modifyS ..), xj_seqA (jexec_spillLocals ..),
    xj_seqA (jexec_emit ..), xj_seqA (jexec_emit ..),
    xj_seqA (xjexec_LI ..), xj_seqv (xjexec_len ..), xj_seqv (xjexec_modifyS ..),
    xj_seqA (xjexec_ALUI8 _ _ _ _ (by decide) ..), xj_seqA (xjexec_popAll ..), xjexec_RET]
  apply xj_JS_ext <;> simp only [xjAB, xjFaState, initState, xjProB, xjDeoptB, xjEpiB, ldB,
    List.nil_append, List.append_assoc, List.length_append]
  all_goals omega

theorem xjStart_fix (i : JIn) : (xjStart i).fix = [] := by
  rw [xjStart_eq]; rfl

end SafeJIT.X86.Jit
