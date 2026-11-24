import SafeJIT.RV.Symbols
import SafeJIT.Sep.Bytecode

/-!
# A model of the JIT compiler

A Lean transcription of `jit_compile` (`src/jit.c`): the state of `struct J` and every code
generation function, as functions in a state monad over that state. The binary's `jit_compile`
is proved to compute `compile`, and the code `compile` produces is proved safe.

The transcription is literal, function by function, so that each C function's binary can be
proved against its model; loops become structural recursions. C `int`s are `Int`s (the binary
proofs show they do not overflow). Instruction words are built by the same bit formulas as
`enc_r`, `enc_i`, … in C.
-/

namespace SafeJIT.Jit
open SafeJIT.Sep

/-! ## Instruction encoding -/

abbrev W := BitVec 32

def encR (f7 rs2 rs1 f3 rd opc : Nat) : W :=
  BitVec.ofNat 32 f7 <<< 25 ||| BitVec.ofNat 32 rs2 <<< 20 ||| BitVec.ofNat 32 rs1 <<< 15 |||
    BitVec.ofNat 32 f3 <<< 12 ||| BitVec.ofNat 32 rd <<< 7 ||| BitVec.ofNat 32 opc

def encI (imm : Int) (rs1 f3 rd opc : Nat) : W :=
  (BitVec.ofInt 12 imm).setWidth 32 <<< 20 ||| BitVec.ofNat 32 rs1 <<< 15 |||
    BitVec.ofNat 32 f3 <<< 12 ||| BitVec.ofNat 32 rd <<< 7 ||| BitVec.ofNat 32 opc

def encS (imm : Int) (rs2 rs1 f3 opc : Nat) : W :=
  ((BitVec.ofInt 12 imm).extractLsb' 5 7).setWidth 32 <<< 25 ||| BitVec.ofNat 32 rs2 <<< 20 |||
    BitVec.ofNat 32 rs1 <<< 15 ||| BitVec.ofNat 32 f3 <<< 12 |||
    ((BitVec.ofInt 12 imm).extractLsb' 0 5).setWidth 32 <<< 7 ||| BitVec.ofNat 32 opc

def encB (imm : Int) (rs2 rs1 f3 : Nat) : W :=
  let b := BitVec.ofInt 13 imm
  (b.extractLsb' 12 1).setWidth 32 <<< 31 ||| (b.extractLsb' 5 6).setWidth 32 <<< 25 |||
    BitVec.ofNat 32 rs2 <<< 20 ||| BitVec.ofNat 32 rs1 <<< 15 ||| BitVec.ofNat 32 f3 <<< 12 |||
    (b.extractLsb' 1 4).setWidth 32 <<< 8 ||| (b.extractLsb' 11 1).setWidth 32 <<< 7 ||| 0x63#32

def encJ (imm : Int) (rd : Nat) : W :=
  let b := BitVec.ofInt 21 imm
  (b.extractLsb' 20 1).setWidth 32 <<< 31 ||| (b.extractLsb' 1 10).setWidth 32 <<< 21 |||
    (b.extractLsb' 11 1).setWidth 32 <<< 20 ||| (b.extractLsb' 12 8).setWidth 32 <<< 12 |||
    BitVec.ofNat 32 rd <<< 7 ||| 0x6f#32

def encU (imm20 : Int) (rd : Nat) : W :=
  (BitVec.ofInt 20 imm20).setWidth 32 <<< 12 ||| BitVec.ofNat 32 rd <<< 7 ||| 0x37#32

/-! ## Registers and constants -/

def ZERO := 0
def RA := 1
def SP := 2
def T0 := 5
def T1 := 6
def A0 := 10
def A1 := 11
def A2 := 12
def A3 := 13
def A4 := 14
def A5 := 15
def A6 := 16
def A7 := 17
def T2 := 7
def T3 := 28
def T4 := 29
def T5 := 30
def T6 := 31
def FT0 := 0
def FT1 := 1
/-- frame slots -/
def S1 := 9
/-- `INT_BOX` -/
def S2 := 18
/-- `V_FALSE` -/
def S3 := 19
/-- `TAG_INT` -/
def S4 := 20
/-- `Frame *` -/
def S5 := 21
/-- the helper table -/
def S6 := 22
/-- `vm_globals` -/
def S7 := 23
def S0 := 8
def S8 := 24
def S9 := 25
def S10 := 26
def S11 := 27

/-- The first `NLREG` locals live in these callee-saved registers. -/
def NLREG := 5
def locRegs : List Nat := [S0, S8, S9, S10, S11]
def locReg (l : Nat) : Nat := locRegs.getD l 0

def BEQ := 0
def BNE := 1
def BLT := 4
def BGE := 5
def BLTU := 6
def BGEU := 7

def TAG_INT : Int := 0xFFF9
def TAG_OBJ : Int := 0xFFFC
def INT_BOX : BitVec 64 := 0xFFF9000000000000
def V_FALSE : BitVec 64 := 0xFFFA000000000000
def V_TRUE : BitVec 64 := 0xFFFA000000000001
def OBJ_ARRAY : Int := 1
def OBJ_OBJECT : Int := 4

/-- `struct Object` field offsets (`h.type` is at 0): `shape`, `slots`. -/
def OB_SHAPE : Int := 8
def OB_SLOTS : Int := 16

/-- `struct IC` field offsets and size. -/
def IC_SHAPE : Int := 0
def IC_NEXT : Int := 8
def IC_SLOT : Int := 20
def IC_SIZE : Nat := 24

/-- The addresses of `helpers` (`.rodata`) and `vm_globals` (`.bss`) in `safejit`. -/
def helpersAddr : BitVec 64 := &helpers
def globalsAddr : BitVec 64 := &vm_globals

/-- Indices into `helpers`. -/
def H_BINOP := 0
def H_UNOP := 1
def H_TRUTHY := 2
def H_GET_ELEM := 3
def H_SET_ELEM := 4
def H_GET_LENGTH := 5
def H_NEW_ARRAY := 6
def H_CALL := 7
def H_NEW_OBJECT := 8
def H_GET_PROP := 9
def H_SET_PROP := 10

/-- `struct Frame` field offsets: `slots`, `pc`, `sp`, `ret`. -/
def F_SLOTS : Int := 8
def F_PC : Int := 16
def F_SP : Int := 20
def F_RET : Int := 24

/-- `struct Array` field offsets: `h.type`, `len`, `data`. -/
def AR_TYPE : Int := 0
def AR_LEN : Int := 4
def AR_DATA : Int := 16

/-- Abstract types (`AT_*`). -/
def AT_UNKNOWN := 0
def AT_INT := 1
def AT_DOUBLE := 2
def AT_BOOL := 3
def AT_ARRAY := 4

/-- Compilation strategies (`S_*`). -/
def S_GENERIC := 0
def S_INT := 1
def S_DOUBLE := 2
def S_BOOL := 3
def S_ARRAY := 4
def S_NO_FEEDBACK := 5

/-- Feedback bits (`FB_*`). -/
def FB_INT := 1
def FB_DOUBLE := 2
def FB_BOOL := 4
def FB_ARRAY := 8

/-! ## Opcodes beyond `Sep.Op` -/

namespace Op
def SUB := 9
def MUL := 10
def DIV := 11
def MOD := 12
def BAND := 13
def BOR := 14
def BXOR := 15
def SHL := 16
def SHR := 17
def USHR := 18
def LT := 19
def LE := 20
def GT := 21
def GE := 22
def EQ := 23
def NE := 24
def SEQ := 25
def NOT := 28
def BNOT := 29
def TONUM := 30
def INC := 31
end Op

def isBinop (op : Nat) : Bool := Sep.Op.ADD ≤ op ∧ op ≤ Sep.Op.SNE
def isCompare (op : Nat) : Bool := Op.LT ≤ op ∧ op ≤ Sep.Op.SNE

/-! ## The compiler's input and state -/

/-- What `jit_compile` reads of the `Function`: its code and metadata, and the type feedback
`fb` (one byte per code byte) at the time of compilation. -/
structure JIn where
  fc : FnCode
  consts : List (BitVec 64)
  tgts : List (BitVec 8)
  fb : List (BitVec 8)
  /-- the addresses of `helpers` and `vm_globals` (parameters only for differential testing
  against differently linked builds; `helpersAddr`, `globalsAddr` in `safejit`) -/
  helpers : BitVec 64 := helpersAddr
  globals : BitVec 64 := globalsAddr
  /-- `fn->ics`, the function's inline caches -/
  ics : BitVec 64
  /-- the loop facts `lf[pc]`: assumed types (4 bits each) of the first `NFACT` locals -/
  lf : List (BitVec 64) := []

/-- `struct J`, minus the fields that stay constant (`fn`) or only matter for memory
management (`cap`, `cap_fix`). -/
structure JS where
  buf : List W
  /-- bytecode pc → instruction index, or `-1` -/
  pcMap : List Int
  /-- `(at, target_pc)` of the jumps to patch at the end -/
  fix : List (Nat × Nat)
  deoptExit : Nat
  epilogue : Nat
  /-- the guard branches of the current instruction -/
  guards : List Nat
  nguardsTotal : Nat
  stype : List Nat
  ssrc : List Int
  ltype : List Nat
  failed : Bool
  /-- the current op keeps its result pending -/
  virt : Bool
  /-- stack slots `[pb, depth)` are pending -/
  pb : Nat
  pkind : List Nat
  /-- the local (`P_LOCAL`) or the value (`P_CONST`) of a pending slot -/
  parg : List (BitVec 64)
  /-- the pending state at the start of the op, for its deopt stub -/
  spb : Nat
  spk : List Nat
  spa : List (BitVec 64)
  /-- bytecode pc → instruction index after its loop-fact checks, or `-1` -/
  head : List Int

abbrev JM := ReaderT JIn (StateM JS)

def len : JM Nat := return (← get).buf.length

def fail : JM Unit := modify fun s => { s with failed := true }

/-! ## Emission -/

def put (w : W) : JM Unit := modify fun s => { s with buf := s.buf ++ [w] }

def ADD (rd a b : Nat) : JM Unit := put (encR 0 b a 0 rd 0x33)
def SUB (rd a b : Nat) : JM Unit := put (encR 0x20 b a 0 rd 0x33)
def SLT (rd a b : Nat) : JM Unit := put (encR 0 b a 2 rd 0x33)
def SLTU (rd a b : Nat) : JM Unit := put (encR 0 b a 3 rd 0x33)
def XOR (rd a b : Nat) : JM Unit := put (encR 0 b a 4 rd 0x33)
def OR (rd a b : Nat) : JM Unit := put (encR 0 b a 6 rd 0x33)
def AND (rd a b : Nat) : JM Unit := put (encR 0 b a 7 rd 0x33)
def MUL (rd a b : Nat) : JM Unit := put (encR 1 b a 0 rd 0x33)
def DIV (rd a b : Nat) : JM Unit := put (encR 1 b a 4 rd 0x33)
def REM (rd a b : Nat) : JM Unit := put (encR 1 b a 6 rd 0x33)
def ADDW (rd a b : Nat) : JM Unit := put (encR 0 b a 0 rd 0x3b)
def SUBW (rd a b : Nat) : JM Unit := put (encR 0x20 b a 0 rd 0x3b)
def SLLW (rd a b : Nat) : JM Unit := put (encR 0 b a 1 rd 0x3b)
def SRLW (rd a b : Nat) : JM Unit := put (encR 0 b a 5 rd 0x3b)
def SRAW (rd a b : Nat) : JM Unit := put (encR 0x20 b a 5 rd 0x3b)
def ADDI (rd a : Nat) (imm : Int) : JM Unit := put (encI imm a 0 rd 0x13)
def SLTIU (rd a : Nat) (imm : Int) : JM Unit := put (encI imm a 3 rd 0x13)
def XORI (rd a : Nat) (imm : Int) : JM Unit := put (encI imm a 4 rd 0x13)
def ANDI (rd a : Nat) (imm : Int) : JM Unit := put (encI imm a 7 rd 0x13)
def SLLI (rd a : Nat) (sh : Int) : JM Unit := put (encI sh a 1 rd 0x13)
def SRLI (rd a : Nat) (sh : Int) : JM Unit := put (encI sh a 5 rd 0x13)
def ADDIW (rd a : Nat) (imm : Int) : JM Unit := put (encI imm a 0 rd 0x1b)
def LD (rd base : Nat) (off : Int) : JM Unit := put (encI off base 3 rd 0x03)
def LWU (rd base : Nat) (off : Int) : JM Unit := put (encI off base 6 rd 0x03)
def SD (rs base : Nat) (off : Int) : JM Unit := put (encS off rs base 3 0x23)
def SW (rs base : Nat) (off : Int) : JM Unit := put (encS off rs base 2 0x23)
def LUI (rd : Nat) (imm20 : Int) : JM Unit := put (encU imm20 rd)
def JALR (rd rs : Nat) (off : Int) : JM Unit := put (encI off rs 0 rd 0x67)
def SEXT_W (rd rs : Nat) : JM Unit := ADDIW rd rs 0

def FADD_D (rd a b : Nat) : JM Unit := put (encR 0x01 b a 7 rd 0x53)
def FSUB_D (rd a b : Nat) : JM Unit := put (encR 0x05 b a 7 rd 0x53)
def FMUL_D (rd a b : Nat) : JM Unit := put (encR 0x09 b a 7 rd 0x53)
def FDIV_D (rd a b : Nat) : JM Unit := put (encR 0x0d b a 7 rd 0x53)
def FNEG_D (rd a : Nat) : JM Unit := put (encR 0x11 a a 1 rd 0x53)
def FLE_D (rd a b : Nat) : JM Unit := put (encR 0x51 b a 0 rd 0x53)
def FLT_D (rd a b : Nat) : JM Unit := put (encR 0x51 b a 1 rd 0x53)
def FEQ_D (rd a b : Nat) : JM Unit := put (encR 0x51 b a 2 rd 0x53)
def FCVT_D_W (rd rs : Nat) : JM Unit := put (encR 0x69 0 rs 0 rd 0x53)
def FMV_X_D (rd rs : Nat) : JM Unit := put (encR 0x71 0 rs 0 rd 0x53)
def FMV_D_X (rd rs : Nat) : JM Unit := put (encR 0x79 0 rs 0 rd 0x53)

/-- `hi >>= 1; shift++` while `hi` is even (`LI`'s loop; `hi ≠ 0` there). -/
def stripEven (hi : Int) (shift : Nat) : Int × Nat :=
  if h : hi ≠ 0 ∧ hi % 2 = 0 then stripEven (hi / 2) (shift + 1) else (hi, shift)
termination_by hi.natAbs
decreasing_by omega

theorem stripEven_le (hi : Int) (shift : Nat) : (stripEven hi shift).1.natAbs ≤ hi.natAbs := by
  induction hi, shift using stripEven.induct with
  | case1 hi shift h ih => rw [stripEven, dif_pos h]; omega
  | case2 hi shift h => rw [stripEven, dif_neg h]; exact Nat.le_refl _

/-- The sign-extended low 12 bits of `v` (`((v & 0xfff) ^ 0x800) - 0x800`). -/
def lo12 (v : Int) : Int := (BitVec.ofInt 12 v).toInt

theorem lo12_bound (v : Int) : -2048 ≤ lo12 v ∧ lo12 v < 2048 := by
  unfold lo12
  have h1 := (BitVec.ofInt 12 v).le_toInt
  have h2 := (BitVec.ofInt 12 v).toInt_lt
  simp only [Nat.add_one_sub_one] at h1 h2
  constructor <;> omega

/-- `hi = (v - lo) >> 12` of `LI`: the subtraction is in `int64_t` and wraps (for `v` just below `2^63`). -/
def liHi (v : Int) : Int := Int.bmod (v - lo12 v) (2 ^ 64) / 4096

theorem bmod64_natAbs_le (x : Int) : (Int.bmod x (2 ^ 64)).natAbs ≤ x.natAbs := by
  unfold Int.bmod; simp only [show ((2 : Int) ^ 64) = 18446744073709551616 from rfl]; split <;> omega

theorem liHi_le (v : Int) : (liHi v).natAbs * 4096 ≤ (v - lo12 v).natAbs := by
  have hm : (v - lo12 v) % 4096 = 0 := by
    unfold lo12; rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega
  have := bmod64_natAbs_le (v - lo12 v)
  have h4 : Int.bmod (v - lo12 v) (2 ^ 64) % 4096 = 0 := by
    unfold Int.bmod; simp only [show ((2 : Int) ^ 64) = 18446744073709551616 from rfl]; split <;> omega
  unfold liHi; generalize Int.bmod (v - lo12 v) (2 ^ 64) = b at this h4; omega

theorem liHi_lt (v : Int) : (liHi v).natAbs < 2 ^ 51 + 1 := by
  have h1 := Int.le_bmod (x := v - lo12 v) (m := 2 ^ 64) (by decide)
  have h2 := Int.bmod_lt (x := v - lo12 v) (m := 2 ^ 64) (by decide)
  unfold liHi; generalize Int.bmod (v - lo12 v) (2 ^ 64) = b at h1 h2; simp at h1 h2; omega

theorem liHi_range (v : Int) : -2 ^ 51 ≤ liHi v ∧ liHi v < 2 ^ 51 := by
  have h1 := Int.le_bmod (x := v - lo12 v) (m := 2 ^ 64) (by decide)
  have h2 := Int.bmod_lt (x := v - lo12 v) (m := 2 ^ 64) (by decide)
  unfold liHi; generalize Int.bmod (v - lo12 v) (2 ^ 64) = b at h1 h2; simp at h1 h2; omega

/-- Load an arbitrary 64-bit constant. -/
def LI (rd : Nat) (v : Int) : JM Unit :=
  if -2048 ≤ v ∧ v < 2048 then ADDI rd ZERO v
  else if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then do
    LUI rd ((v - lo12 v) / 4096)
    if lo12 v ≠ 0 then ADDIW rd rd (lo12 v)
  else do
    LI rd (stripEven (liHi v) 12).1
    SLLI rd rd (stripEven (liHi v) 12).2
    if lo12 v ≠ 0 then ADDI rd rd (lo12 v)
termination_by v.natAbs
decreasing_by
  have := stripEven_le (liHi v) 12
  have := liHi_le v
  have := lo12_bound v
  omega

/-- Loads and stores with offsets that may not fit in 12 bits. -/
def LDX (rd base : Nat) (off : Int) : JM Unit :=
  if -2048 ≤ off ∧ off < 2048 then LD rd base off
  else do LI T6 off; ADD T6 T6 base; LD rd T6 0

def SDX (rs base : Nat) (off : Int) : JM Unit :=
  if -2048 ≤ off ∧ off < 2048 then SD rs base off
  else do LI T6 off; ADD T6 T6 base; SD rs T6 0

/-! ## Branches and jumps -/

def branchFwd (f3 rs1 rs2 : Nat) : JM Nat := do
  put (encB 0 rs2 rs1 f3)
  return (← len) - 1

def jumpFwd : JM Nat := do
  put (encJ 0 ZERO)
  return (← len) - 1

/-- `patch_to(j, at, target)`: point the branch or jump at `at` to `target`. -/
def patchTo (at_ target : Nat) : JM Unit := do
  let off : Int := ((target : Int) - at_) * 4
  let insn := (← get).buf.getD at_ 0
  if insn &&& 0x7f = 0x63 then
    if off < -4096 ∨ 4096 ≤ off then fail
    modify fun s => { s with buf := s.buf.set at_ (insn &&& 0x01fff07f ||| encB off 0 0 0 &&& ~~~0x7f) }
  else
    if off < -(2 ^ 20) ∨ 2 ^ 20 ≤ off then fail
    modify fun s => { s with buf := s.buf.set at_ (insn &&& 0xfff ||| encJ off 0 &&& ~~~0xfff) }

def patchHere (at_ : Nat) : JM Unit := do patchTo at_ (← len)

def jumpBack (target : Nat) : JM Unit := do
  put (encJ 0 ZERO)
  patchTo ((← len) - 1) target

/-! ### Loop facts -/

def NFACT := 16
/-- The type that the facts `f` assume for local `l`. -/
def factOf (f : BitVec 64) (l : Nat) : Nat := ((f >>> (4 * l)) &&& 15).toNat
/-- The number of locals with facts. -/
def nfact (i : JIn) : Nat := min i.fc.nlocals NFACT
/-- The local types `lt` imply the facts `f` (`implies`). -/
def impliesF (lt : List Nat) (n : Nat) (f : BitVec 64) : Bool :=
  (List.range n).all fun l => factOf f l = AT_UNKNOWN ∨ factOf f l = lt.getD l 0

/-- Jump to the code of bytecode `targetPc`: straight to the head of a loop whose facts we know,
or (patched at the end) to its entry. -/
def jumpToPc (targetPc : Nat) : JM Unit := do
  let h := (← get).head.getD targetPc (-1)
  if 0 ≤ h ∧ impliesF (← get).ltype (nfact (← read)) ((← read).lf.getD targetPc 0) then
    jumpBack h.toNat
  else
    let at_ ← len
    modify fun s => { s with fix := s.fix ++ [(at_, targetPc)] }
    put (encJ 0 ZERO)

/-- `if !(rs1 <cond> rs2) goto targetPc`. -/
def jumpToPcUnless (f3 rs1 rs2 targetPc : Nat) : JM Unit := do
  put (encB 8 rs2 rs1 f3)
  jumpToPc targetPc

/-- A speculation guard: `if (rs1 <cond> rs2)` deoptimize. -/
def deoptIf (f3 rs1 rs2 : Nat) : JM Unit := do
  if (← get).guards.length = 64 then fail
  else
    let g ← branchFwd f3 rs1 rs2
    modify fun s => { s with guards := s.guards ++ [g], nguardsTotal := s.nguardsTotal + 1 }

/-- The number of register locals of the function. -/
def nlreg : JM Nat := return min (← read).fc.nlocals NLREG

/-- `sd R(l), 8l(s1)` for the `n` register locals from `l` on. -/
def spillN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | l, n + 1 => do SD (locReg l) S1 (l * 8); spillN (l + 1) n

/-- `ld R(l), 8l(s1)` for the `n` register locals from `l` on. -/
def fillN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | l, n + 1 => do LD (locReg l) S1 (l * 8); fillN (l + 1) n

def spillLocals : JM Unit := do spillN 0 (← nlreg)
def fillLocals : JM Unit := do fillN 0 (← nlreg)

def callHelper (h : Nat) : JM Unit := do
  spillLocals
  LD T0 S6 (h * 8)
  JALR RA T0 0

/-! ## Frame access, boxing, guards -/

def localOff (i : Int) : Int := i * 8
def stackOff (k : Int) : JM Int := return ((← read).fc.nlocals + k) * 8

def boxInt (r : Nat) : JM Unit := do
  SLLI r r 32
  SRLI r r 32
  OR r r S2

def boxBool (r : Nat) : JM Unit := OR r r S3

/-! ## The virtual operand stack -/

def P_MEM := 0
def P_REG := 1
def P_LOCAL := 2
def P_CONST := 3
def NPOOL := 8
/-- `INT_MAX`: `pb` after an op that left nothing pending -/
def INT_MAX : Nat := 2 ^ 31 - 1
def pool : List Nat := [A4, A5, A6, A7, T2, T3, T4, T5]
/-- The register of pending slot `k`. -/
def preg (k : Nat) : Nat := pool.getD (k % NPOOL) 0

def loadLocal (rd : Nat) (l : Int) : JM Unit :=
  if l < NLREG then ADDI rd (locReg l.toNat) 0 else LDX rd S1 (localOff l)

def loadConst (rd : Nat) (v : BitVec 64) : JM Unit :=
  if v >>> 48 = 0xFFF9#64 then do
    LI rd (v.setWidth 32).toInt
    boxInt rd
  else LI rd v.toInt

def loadStack (rd : Nat) (k : Int) : JM Unit := do
  let s ← get
  if k < s.pb ∨ s.virt = false then LDX rd S1 (← stackOff k)
  else if s.pkind.getD k.toNat 0 = P_REG then ADDI rd (preg k.toNat) 0
  else if s.pkind.getD k.toNat 0 = P_LOCAL then loadLocal rd ((s.parg.getD k.toNat 0).setWidth 32).toInt
  else loadConst rd (s.parg.getD k.toNat 0)

def setPending (k : Int) (kind : Nat) (a : BitVec 64) : JM Unit :=
  modify fun s => { s with pkind := s.pkind.set k.toNat kind, parg := s.parg.set k.toNat a,
                           pb := if k < s.pb then k.toNat else s.pb }

def stypeAt (k : Int) : JM Nat := return (← get).stype.getD k.toNat 0

def storeStack (rs : Nat) (k : Int) (t : Nat) : JM Unit := do
  if (← get).virt then
    ADDI (preg k.toNat) rs 0
    setPending k P_REG 0
  else SDX rs S1 (← stackOff k)
  modify fun s => { s with stype := s.stype.set k.toNat t, ssrc := s.ssrc.set k.toNat (-1) }

/-- Write the pending slot `k` (of the given kind) to the frame. -/
def materialize (k : Int) (kind : Nat) (a : BitVec 64) : JM Unit := do
  if kind = P_REG then SDX (preg k.toNat) S1 (← stackOff k)
  else if kind = P_LOCAL ∧ a.toInt < NLREG then SDX (locReg a.toNat) S1 (← stackOff k)
  else
    if kind = P_LOCAL then loadLocal T1 (a.setWidth 32).toInt else loadConst T1 a
    SDX T1 S1 (← stackOff k)

/-- Materialize the `c` pending slots from `k` on. -/
def flushN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | k, c + 1 => do
    let s ← get
    materialize k (s.pkind.getD k 0) (s.parg.getD k 0)
    flushN (k + 1) c

/-- Flush the pending slots below `n`. -/
def flushBelow (n : Int) : JM Unit := do
  let pb := (← get).pb
  flushN pb (min (n - pb).toNat NPOOL)
  if (pb : Int) < n then modify fun s => { s with pb := n.toNat }

def refine (k : Int) (t : Nat) : JM Unit := do
  modify fun s => { s with stype := s.stype.set k.toNat t }
  let src := (← get).ssrc.getD k.toNat (-1)
  if 0 ≤ src then modify fun s => { s with ltype := s.ltype.set src.toNat t }

def forgetAll : JM Unit := do
  let i ← read
  modify fun s => { s with
    stype := List.replicate i.fc.maxStack AT_UNKNOWN
    ltype := List.replicate (max i.fc.nlocals 1) AT_UNKNOWN
    ssrc := List.replicate i.fc.maxStack (-1) }

def guardInt (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) ≠ AT_INT then
    SRLI T0 r 48
    deoptIf BNE T0 S4
    refine k AT_INT
  SEXT_W r r

def guardBool (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) = AT_BOOL then return
  XOR T0 r S3
  SLTIU T0 T0 2
  deoptIf BEQ T0 ZERO
  refine k AT_BOOL

def guardArray (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) ≠ AT_ARRAY then
    SRLI T0 r 48
    ADDI T1 S4 (TAG_OBJ - TAG_INT)
    deoptIf BNE T0 T1
  SLLI r r 16
  SRLI r r 16
  if (← stypeAt k) ≠ AT_ARRAY then
    LWU T0 r AR_TYPE
    ADDI T1 ZERO OBJ_ARRAY
    deoptIf BNE T0 T1
    refine k AT_ARRAY

def loadDouble (freg : Nat) (k : Int) : JM Unit := do
  loadStack T1 k
  let t ← stypeAt k
  if t = AT_INT then
    SEXT_W T1 T1
    FCVT_D_W freg T1
  else if t = AT_DOUBLE then
    FMV_D_X freg T1
  else
    SRLI T0 T1 48
    let notInt ← branchFwd BNE T0 S4
    SEXT_W T1 T1
    FCVT_D_W freg T1
    let done ← jumpFwd
    patchHere notInt
    deoptIf BGEU T0 S4
    FMV_D_X freg T1
    patchHere done

def canonNan (r : Nat) : JM Unit := do
  let ok ← branchFwd BLTU r S2
  LUI r 0x7ff8
  SLLI r r 36
  patchHere ok


/-! ## Strategies -/

def doubleOk (op : Nat) : Bool :=
  op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV ∨ op = Op.LT ∨ op = Op.LE ∨
  op = Op.GT ∨ op = Op.GE ∨ op = Op.EQ ∨ op = Op.NE ∨ op = Op.SEQ ∨ op = Sep.Op.SNE ∨
  op = Sep.Op.NEG ∨ op = Op.INC ∨ op = Sep.Op.DEC ∨ op = Op.TONUM

def collectsFeedback (op : Nat) : Bool :=
  isBinop op ∨ (Sep.Op.NEG ≤ op ∧ op ≤ Sep.Op.DEC) ∨ op = Sep.Op.JMP_IF_FALSE ∨
  op = Sep.Op.JMP_IF_TRUE ∨ op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH

def fbAt (i : JIn) (pc : Nat) : Nat := (i.fb.getD pc 0).toNat

def strategy (i : JIn) (pc : Nat) : Nat :=
  let op := i.fc.byte pc
  let fb := fbAt i pc
  if fb = 0 then S_NO_FEEDBACK
  else if op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH then
    if fb = FB_ARRAY then S_ARRAY else S_GENERIC
  else if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE ∨ op = Op.NOT then
    if fb = FB_BOOL then S_BOOL else if fb = FB_INT then S_INT else S_GENERIC
  else if fb = FB_INT then S_INT
  else if fb &&& 0xfc = 0 ∧ doubleOk op then S_DOUBLE
  else S_GENERIC

/-- Compare kinds as (branch funct3, swap operands). -/
def compareCond (op : Nat) : Nat × Bool :=
  if op = Op.LT then (BLT, false)
  else if op = Op.GE then (BGE, false)
  else if op = Op.GT then (BLT, true)
  else if op = Op.LE then (BGE, true)
  else if op = Op.EQ ∨ op = Op.SEQ then (BEQ, false)
  else (BNE, false)

/-! ## Code generation for each bytecode -/

/-- The integer fast path of a binary arithmetic operation, on the unboxed operands. -/
def genIntArith (op : Nat) : JM Unit := do
  if op = Sep.Op.ADD then
    ADD A2 A0 A1
    ADDW A3 A0 A1
    deoptIf BNE A2 A3
  else if op = Op.SUB then
    SUB A2 A0 A1
    SUBW A3 A0 A1
    deoptIf BNE A2 A3
  else if op = Op.MUL then
    MUL A2 A0 A1
    SEXT_W A3 A2
    deoptIf BNE A2 A3
    let nonzero ← branchFwd BNE A3 ZERO
    OR T0 A0 A1
    deoptIf BLT T0 ZERO
    patchHere nonzero
  else if op = Op.DIV then
    deoptIf BEQ A1 ZERO
    REM A2 A0 A1
    deoptIf BNE A2 ZERO
    let nonzero ← branchFwd BNE A0 ZERO
    deoptIf BLT A1 ZERO
    patchHere nonzero
    DIV A2 A0 A1
    SEXT_W A3 A2
    deoptIf BNE A2 A3
  else if op = Op.MOD then
    deoptIf BEQ A1 ZERO
    REM A3 A0 A1
    let nonzero ← branchFwd BNE A3 ZERO
    deoptIf BLT A0 ZERO
    patchHere nonzero
  else if op = Op.BAND then AND A3 A0 A1
  else if op = Op.BOR then OR A3 A0 A1
  else if op = Op.BXOR then XOR A3 A0 A1
  else if op = Op.SHL then SLLW A3 A0 A1
  else if op = Op.SHR then SRAW A3 A0 A1
  else if op = Op.USHR then
    SRLW A3 A0 A1
    deoptIf BLT A3 ZERO

/-- Binary operation: `a` = slot `d-2`, `b` = slot `d-1`, result → slot `d-2`. With
`branch = some (op', target)` the comparison is fused with the conditional jump `op'`. -/
def genBinop (pc op : Nat) (d : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  let ka := d - 2
  let kb := d - 1
  let s := strategy (← read) pc
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if s = S_INT then
    loadStack A0 ka
    loadStack A1 kb
    guardInt A0 ka
    guardInt A1 kb
    if isCompare op then
      let f3 := (compareCond op).1
      let x := if (compareCond op).2 then A1 else A0
      let y := if (compareCond op).2 then A0 else A1
      match branch with
      | some (_, target) =>
        jumpToPcUnless (if jumpWhen then f3 ^^^ 1 else f3) x y target
      | none =>
        if f3 = BLT then SLT A3 x y
        else if f3 = BGE then
          SLT A3 x y
          XORI A3 A3 1
        else
          XOR A3 x y
          if f3 = BEQ then SLTIU A3 A3 1 else SLTU A3 ZERO A3
        boxBool A3
        storeStack A3 ka AT_BOOL
    else
      genIntArith op
      boxInt A3
      storeStack A3 ka AT_INT
  else if s = S_DOUBLE then
    loadDouble FT0 ka
    loadDouble FT1 kb
    if op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV then
      if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1
      else if op = Op.SUB then FSUB_D FT0 FT0 FT1
      else if op = Op.MUL then FMUL_D FT0 FT0 FT1
      else FDIV_D FT0 FT0 FT1
      FMV_X_D A3 FT0
      canonNan A3
      storeStack A3 ka AT_DOUBLE
    else
      let negate := op = Op.NE ∨ op = Sep.Op.SNE
      if op = Op.LT then FLT_D A3 FT0 FT1
      else if op = Op.GT then FLT_D A3 FT1 FT0
      else if op = Op.LE then FLE_D A3 FT0 FT1
      else if op = Op.GE then FLE_D A3 FT1 FT0
      else FEQ_D A3 FT0 FT1
      match branch with
      | some (_, target) =>
        jumpToPcUnless (if jumpWhen ≠ negate then BEQ else BNE) A3 ZERO target
      | none =>
        if negate then XORI A3 A3 1
        boxBool A3
        storeStack A3 ka AT_BOOL
  else
    LI A0 op
    loadStack A1 ka
    loadStack A2 kb
    callHelper H_BINOP
    match branch with
    | some (_, target) => jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 S3 target
    | none => storeStack A0 ka (if isCompare op then AT_BOOL else AT_UNKNOWN)

def genUnop (pc op : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  let s := strategy (← read) pc
  if s = S_INT then
    loadStack A0 k
    guardInt A0 k
    if op = Op.NOT then
      SLTIU A3 A0 1
      boxBool A3
      storeStack A3 k AT_BOOL
    else
      if op = Sep.Op.NEG then
        deoptIf BEQ A0 ZERO
        SUB A2 ZERO A0
        SEXT_W A3 A2
        deoptIf BNE A2 A3
      else if op = Op.INC ∨ op = Sep.Op.DEC then
        ADDI A2 A0 (if op = Op.INC then 1 else -1)
        ADDIW A3 A0 (if op = Op.INC then 1 else -1)
        deoptIf BNE A2 A3
      else if op = Op.BNOT then XORI A3 A0 (-1)
      else if op = Op.TONUM then ADDI A3 A0 0
      boxInt A3
      storeStack A3 k AT_INT
  else if s = S_BOOL then
    loadStack A0 k
    guardBool A0 k
    XORI A3 A0 1
    storeStack A3 k AT_BOOL
  else if s = S_DOUBLE then
    if op = Op.TONUM then
      let t ← stypeAt k
      if t = AT_INT ∨ t = AT_DOUBLE then return
      loadStack A0 k
      SRLI T0 A0 48
      deoptIf BLTU S4 T0
    else
      loadDouble FT0 k
      if op = Sep.Op.NEG then FNEG_D FT0 FT0
      else
        ADDI T0 ZERO 1
        FCVT_D_W FT1 T0
        if op = Op.INC then FADD_D FT0 FT0 FT1 else FSUB_D FT0 FT0 FT1
      FMV_X_D A3 FT0
      canonNan A3
      storeStack A3 k AT_DOUBLE
  else
    LI A0 op
    loadStack A1 k
    callHelper H_UNOP
    storeStack A0 k (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)

def genCondJump (pc op : Nat) (d : Int) (target : Nat) : JM Unit := do
  let k := d - 1
  let s := strategy (← read) pc
  let jumpWhen := op = Sep.Op.JMP_IF_TRUE
  loadStack A0 k
  if s = S_BOOL ∨ (← stypeAt k) = AT_BOOL then
    guardBool A0 k
    jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 S3 target
  else if s = S_INT then
    guardInt A0 k
    jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 ZERO target
  else
    callHelper H_TRUTHY
    ANDI A0 A0 0xff
    jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 ZERO target

/-- Patch every guard of the current instruction to here. -/
def patchAll : List Nat → JM Unit
  | [] => pure ()
  | g :: gs => do patchHere g; patchAll gs

/-- `&fn->ics[u16]` of the instruction at `pc`, as `LI` sees it. -/
def icAddr (i : JIn) (pc : Nat) : Int := (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))).toInt

/-- The receiver check of the inline caches; returns the branches to the miss path. The
object pointer is left in `T0`. -/
def genIcCheck (obj ic : Nat) : JM (List Nat) := do
  SRLI T0 obj 48
  ADDI T1 S4 (TAG_OBJ - TAG_INT)
  let m1 ← branchFwd BNE T0 T1
  SLLI T0 obj 16
  SRLI T0 T0 16
  LWU T1 T0 AR_TYPE
  ADDI A3 ZERO OBJ_OBJECT
  let m2 ← branchFwd BNE T1 A3
  LD T1 T0 OB_SHAPE
  LD A3 ic IC_SHAPE
  let m3 ← branchFwd BNE T1 A3
  return [m1, m2, m3]

def genGetProp (pc : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  loadStack A0 k
  LI A1 (icAddr (← read) pc)
  let ms ← genIcCheck A0 A1
  LD A3 A1 IC_NEXT
  let m4 ← branchFwd BNE A3 ZERO
  LWU A3 A1 IC_SLOT
  LD T0 T0 OB_SLOTS
  SLLI A3 A3 3
  ADD T0 T0 A3
  LD A0 T0 0
  let done ← jumpFwd
  patchAll (ms ++ [m4])
  callHelper H_GET_PROP
  patchHere done
  storeStack A0 k AT_UNKNOWN

/-- The hit path of `SET_PROP`: store the value into the slot, move to the next shape. -/
def setPropHit : JM Unit := do
  LWU A3 A1 IC_SLOT
  LD T1 T0 OB_SLOTS
  SLLI A3 A3 3
  ADD T1 T1 A3
  SD A2 T1 0
  LD A3 A1 IC_NEXT
  let same ← branchFwd BEQ A3 ZERO
  SD A3 T0 OB_SHAPE
  patchHere same
  ADDI A0 A2 0

/-- Everything of `SET_PROP` after the shape check. -/
def setPropTail (ms : List Nat) : JM Unit := do
  setPropHit
  let done ← jumpFwd
  patchAll ms
  callHelper H_SET_PROP
  patchHere done

/-- Load the operands of `SET_PROP` and check the receiver. -/
def setPropHead (pc : Nat) (d : Int) : JM (List Nat) := do
  loadStack A0 (d - 2)
  LI A1 (icAddr (← read) pc)
  loadStack A2 (d - 1)
  genIcCheck A0 A1

def genSetProp (pc : Nat) (d : Int) : JM Unit := do
  let ko := d - 2
  let kv := d - 1
  let vtype ← stypeAt kv
  let ms ← setPropHead pc d
  setPropTail ms
  storeStack A0 ko vtype

/-- `gen_obj_op` (out of line in `safejit`). -/
def genObjOp (pc : Nat) (d : Int) : JM Unit := do
  let op := (← read).fc.byte pc
  if op = Sep.Op.NEW_OBJECT then
    callHelper H_NEW_OBJECT
    storeStack A0 d AT_UNKNOWN
  else if op = Sep.Op.GET_PROP then genGetProp pc d
  else genSetProp pc d

def genGetElem (pc : Nat) (d : Int) : JM Unit := do
  let ka := d - 2
  let ki := d - 1
  loadStack A0 ka
  loadStack A1 ki
  if strategy (← read) pc ≠ S_ARRAY then
    callHelper H_GET_ELEM
    storeStack A0 ka AT_UNKNOWN
  else
    guardArray A0 ka
    guardInt A1 ki
    LWU T0 A0 AR_LEN
    SLLI A1 A1 32
    SRLI A1 A1 32
    deoptIf BGEU A1 T0
    LD T0 A0 AR_DATA
    SLLI A1 A1 3
    ADD T0 T0 A1
    LD A3 T0 0
    storeStack A3 ka AT_UNKNOWN

def genSetElem (pc : Nat) (d : Int) : JM Unit := do
  let ka := d - 3
  let ki := d - 2
  let kv := d - 1
  loadStack A0 ka
  loadStack A1 ki
  loadStack A2 kv
  let vtype ← stypeAt kv
  if strategy (← read) pc ≠ S_ARRAY then
    callHelper H_SET_ELEM
    storeStack A0 ka vtype
  else
    guardArray A0 ka
    guardInt A1 ki
    LWU T0 A0 AR_LEN
    SLLI A1 A1 32
    SRLI A1 A1 32
    deoptIf BGEU A1 T0
    LD T0 A0 AR_DATA
    SLLI A1 A1 3
    ADD T0 T0 A1
    SD A2 T0 0
    storeStack A2 ka vtype

def genGetLength (pc : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  loadStack A0 k
  if strategy (← read) pc ≠ S_ARRAY then
    callHelper H_GET_LENGTH
    storeStack A0 k AT_UNKNOWN
  else
    guardArray A0 k
    LWU A3 A0 AR_LEN
    boxInt A3
    storeStack A3 k AT_INT

/-- The registers the prologue saves, in order. -/
def savedRegs : List Nat := [RA, S1, S2, S3, S4, S5, S6, S7, S0, S8, S9, S10, S11]

/-- `sd r, 8i(sp)` for the registers `rs` from slot `i` on. -/
def saveRegs : Nat → List Nat → JM Unit
  | _, [] => pure ()
  | i, r :: rs => do SD r SP (i * 8); saveRegs (i + 1) rs

/-- `ld r, 8i(sp)` for the registers `rs` from slot `i` on. -/
def restoreRegs : Nat → List Nat → JM Unit
  | _, [] => pure ()
  | i, r :: rs => do LD r SP (i * 8); restoreRegs (i + 1) rs

/-- Prologue (the entry point), deopt exit and epilogue. -/
def genPrologue : JM Unit := do
  ADDI SP SP (-112)
  saveRegs 0 savedRegs
  ADDI S5 A0 0
  LD S1 A0 F_SLOTS
  LI S2 INT_BOX.toInt
  LI S3 V_FALSE.toInt
  LI S4 TAG_INT
  LI S6 (← read).helpers.toInt
  LI S7 (← read).globals.toInt
  fillLocals
  JALR ZERO A1 0
  let de ← len
  modify fun s => { s with deoptExit := de }
  spillLocals
  SW T0 S5 F_PC
  SW T1 S5 F_SP
  ADDI A0 ZERO 1
  let ep ← len
  modify fun s => { s with epilogue := ep }
  restoreRegs 0 savedRegs
  ADDI SP SP 112
  JALR ZERO RA 0

/-! ## The main loop -/

def setPcMap (pc : Nat) (v : Int) : JM Unit :=
  modify fun s => { s with pcMap := s.pcMap.set pc v }

/-- The check of fact `t` (`AT_INT` … `AT_ARRAY`) about local `l` (`check_facts`). -/
def checkOne (l t : Nat) : JM Unit := do
  loadLocal A0 l
  SRLI T0 A0 48
  if t = AT_INT then deoptIf BNE T0 S4
  else if t = AT_DOUBLE then deoptIf BGEU T0 S4
  else if t = AT_BOOL then do
    XOR T0 A0 S3
    SLTIU T0 T0 2
    deoptIf BEQ T0 ZERO
  else do
    ADDI T1 S4 (TAG_OBJ - TAG_INT)
    deoptIf BNE T0 T1
    SLLI A0 A0 16
    SRLI A0 A0 16
    LWU T0 A0 AR_TYPE
    ADDI T1 ZERO OBJ_ARRAY
    deoptIf BNE T0 T1
  modify fun s => { s with ltype := s.ltype.set l t }

/-- The checks of the facts `f` about the `n` locals from `l`. -/
def checkN (f : BitVec 64) : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | l, n + 1 => do
    let t := factOf f l
    if t = AT_UNKNOWN ∨ AT_ARRAY < t then pure () else checkOne l t
    checkN f (l + 1) n

/-- The checks of the loop facts `f` at a merge point; afterwards we know them. -/
def checkFacts (f : BitVec 64) : JM Unit := do checkN f 0 (nfact (← read))

def setHead (pc : Nat) (v : Int) : JM Unit :=
  modify fun s => { s with head := s.head.set pc v }

/-- `pc_map[i] = -1` for the `n` entries from `a`. -/
def clearPcMap (a : Nat) : Nat → JM Unit
  | 0 => pure ()
  | n + 1 => do setPcMap a (-1); clearPcMap (a + 1) n

/-- Give the pending copies of local `l` among the `c` slots from `k` on their own register. -/
def convLocal (l : Nat) : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | k, c + 1 => do
    let s ← get
    if s.pkind.getD k 0 = P_LOCAL ∧ s.parg.getD k 0 = BitVec.ofNat 64 l then
      loadLocal (preg k) l
      modify fun s => { s with pkind := s.pkind.set k P_REG }
    convLocal l (k + 1) c

/-- The code of the instruction `op` at `pc` (operand stack depth `d`). Returns the size of a
conditional jump fused into it (or `0`). -/
def genInsn (pc op : Nat) (d : Int) : JM Nat := do
  let i ← read
  let fc := i.fc
  let next := pc + opSize op
  let u16 := fc.u16 (pc + 1)
  if collectsFeedback op ∧ fbAt i pc = 0 then
    deoptIf BEQ ZERO ZERO
    return 0
  if op = Sep.Op.CONST then
    let v := i.consts.getD u16 0
    let t := if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
      else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN
    setPending d P_CONST v
    modify fun s => { s with stype := s.stype.set d.toNat t, ssrc := s.ssrc.set d.toNat (-1) }
  else if op = Sep.Op.POP then pure ()
  else if op = Sep.Op.DUP then
    loadStack (preg d.toNat) (d - 1)
    setPending d P_REG 0
    modify fun s => { s with stype := s.stype.set d.toNat (s.stype.getD (d - 1).toNat 0),
                             ssrc := s.ssrc.set d.toNat (s.ssrc.getD (d - 1).toNat (-1)) }
  else if op = Sep.Op.DUP2 then
    loadStack (preg d.toNat) (d - 2)
    setPending d P_REG 0
    modify fun s => { s with stype := s.stype.set d.toNat (s.stype.getD (d - 2).toNat 0),
                             ssrc := s.ssrc.set d.toNat (s.ssrc.getD (d - 2).toNat (-1)) }
    loadStack (preg (d + 1).toNat) (d - 1)
    setPending (d + 1) P_REG 0
    modify fun s => { s with
      stype := s.stype.set (d + 1).toNat (s.stype.getD (d - 1).toNat 0),
      ssrc := s.ssrc.set (d + 1).toNat (s.ssrc.getD (d - 1).toNat (-1)) }
  else if op = Sep.Op.GET_LOCAL then
    setPending d P_LOCAL (BitVec.ofNat 64 u16)
    modify fun s => { s with stype := s.stype.set d.toNat (s.ltype.getD u16 0),
                             ssrc := s.ssrc.set d.toNat u16 }
  else if op = Sep.Op.SET_LOCAL then
    convLocal u16 (← get).pb (min (d - 1 - (← get).pb).toNat NPOOL)
    if u16 < NLREG then loadStack (locReg u16) (d - 1)
    else
      loadStack T0 (d - 1)
      SDX T0 S1 (localOff u16)
    modify fun s => { s with
      ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
        if (k : Int) < d - 1 ∧ s.ssrc.getD k (-1) = (u16 : Int) then -1 else s.ssrc.getD k (-1)
      ltype := s.ltype.set u16 (s.stype.getD (d - 1).toNat 0) }
  else if op = Sep.Op.GET_GLOBAL then
    LDX T0 S7 (u16 * 8)
    storeStack T0 d AT_UNKNOWN
  else if op = Sep.Op.SET_GLOBAL then
    loadStack T0 (d - 1)
    SDX T0 S7 (u16 * 8)
  else if op = Sep.Op.JMP then jumpToPc u16
  else if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE then genCondJump pc op d u16
  else if op = Sep.Op.CALL then
    let argc := fc.byte (pc + 1)
    let k := d - 1 - argc
    ADDI A0 S5 0
    LI A1 (fc.nlocals + k)
    LI A2 argc
    callHelper H_CALL
    storeStack A0 k AT_UNKNOWN
  else if op = Sep.Op.RETURN then
    loadStack A0 (d - 1)
    SD A0 S5 F_RET
    ADDI A0 ZERO 0
    jumpBack (← get).epilogue
  else if op = Sep.Op.NEW_ARRAY then
    let k := d - u16
    LI T0 (← stackOff k)
    ADD A0 S1 T0
    LI A1 u16
    callHelper H_NEW_ARRAY
    storeStack A0 k AT_UNKNOWN
  else if op = Sep.Op.GET_ELEM then genGetElem pc d
  else if op = Sep.Op.SET_ELEM then genSetElem pc d
  else if op = Sep.Op.GET_LENGTH then genGetLength pc d
  else if 42 ≤ op ∧ op ≤ 44 then genObjOp pc d
  else if isBinop op then
    let nop := fc.byte next
    if isCompare op ∧ next < fc.len ∧ (nop = Sep.Op.JMP_IF_FALSE ∨ nop = Sep.Op.JMP_IF_TRUE) ∧
        i.tgts.getD next 0 = 0 then
      genBinop pc op d (some (nop, fc.u16 (next + 1)))
      setPcMap next (-1)
      return opSize nop
    else genBinop pc op d none
  else genUnop pc op d
  return 0

/-- Materialize the `c` slots of the snapshot from slot `k` on. -/
def stubN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | k, c + 1 => do
    let s ← get
    materialize k (s.spk.getD (k - s.spb) 0) (s.spa.getD (k - s.spb) 0)
    stubN (k + 1) c

/-- How many of the top stack slots the op at `pc` (depth `d`) can take pending, or `-1`
if it needs all slots flushed. -/
def virtKeep (pc op : Nat) (d : Int) : JM Int := do
  let i ← read
  let fc := i.fc
  if collectsFeedback op ∧ fbAt i pc = 0 then return -1
  let s := strategy i pc
  if op = Sep.Op.CONST ∨ op = Sep.Op.POP ∨ op = Sep.Op.DUP ∨ op = Sep.Op.DUP2 ∨
      op = Sep.Op.GET_LOCAL ∨ op = Sep.Op.SET_LOCAL ∨ op = Sep.Op.GET_GLOBAL ∨
      op = Sep.Op.SET_GLOBAL then return d
  if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE then
    return if s = S_BOOL ∨ s = S_INT ∨ (← stypeAt (d - 1)) = AT_BOOL then 1 else -1
  if op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH then
    return if s = S_ARRAY then d else -1
  if op = Sep.Op.JMP ∨ op = Sep.Op.CALL ∨ op = Sep.Op.RETURN ∨ op = Sep.Op.NEW_ARRAY ∨
      (42 ≤ op ∧ op ≤ 44) then return -1
  if isBinop op then
    if s ≠ S_INT ∧ s ≠ S_DOUBLE then return -1
    let next := pc + opSize op
    let nop := fc.byte next
    if isCompare op ∧ next < fc.len ∧ (nop = Sep.Op.JMP_IF_FALSE ∨ nop = Sep.Op.JMP_IF_TRUE) ∧
        i.tgts.getD next 0 = 0 then return 2
    return d
  return if s = S_INT ∨ s = S_BOOL ∨ s = S_DOUBLE then d else -1

/-- Copy the pending kinds of the `c` slots from `k` on into the snapshot. -/
def snapN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | k, c + 1 => do
    modify fun s => { s with spk := s.spk.set (k - s.pb) (s.pkind.getD k 0),
                             spa := s.spa.set (k - s.pb) (s.parg.getD k 0) }
    snapN (k + 1) c

/-- The deopt stub shared by the guards of the instruction at `guardPc`. -/
def genStub (guardPc : Nat) : JM Unit := do
  if (← get).guards.length ≠ 0 then
    let over ← jumpFwd
    patchAll (← get).guards
    let s ← get
    stubN s.spb (min ((← read).fc.depthAt guardPc - s.spb).toNat NPOOL)
    LI T0 guardPc
    LI T1 ((← read).fc.depthAt guardPc)
    jumpBack (← get).deoptExit
    patchHere over

/-- The code of the reachable instruction at `pc` (after its `pc_map` entry is set): the flush
of the slots it can't take pending, the op, the flush before a following merge point and the
deopt stub. Returns the extra bytecode bytes consumed (by a fused jump). -/
def genBody (pc op : Nat) (d : Int) : JM Nat := do
  let fc := (← read).fc
  let keep ← virtKeep pc op d
  modify fun s => { s with virt := decide (0 ≤ keep) }
  let keep := if keep < 0 then 0 else keep
  let keep := if keep > (NPOOL - 2 : Nat) then ((NPOOL - 2 : Nat) : Int) else keep
  flushBelow (d - keep)
  modify fun s => { s with spb := s.pb }
  snapN (← get).pb (min (d - (← get).pb).toNat NPOOL)
  let extra ← genInsn pc op d
  if !(← get).virt then modify fun s => { s with pb := INT_MAX }
  let next := pc + opSize op + extra
  if next < fc.len ∧ (← read).tgts.getD next 0 ≠ 0 then flushBelow (fc.depthAt next)
  genStub pc
  return extra

/-- One iteration of the main loop: the code of the instruction at `pc` (if reachable).
Returns the number of bytecode bytes consumed. -/
def genStep (pc : Nat) : JM {k : Nat // 0 < k} := do
  let fc := (← read).fc
  let op := fc.byte pc
  setPcMap pc (-1)
  let d := fc.depthAt pc
  if d < 0 then
    clearPcMap (pc + 1) (opSize op - 1)
    return ⟨opSize op, by simp only [opSize]; omega⟩
  else
    modify fun s => { s with guards := [] }
    if d < (← get).pb then modify fun s => { s with pb := d.toNat }
    if (← read).tgts.getD pc 0 ≠ 0 then
      modify fun s => { s with pb := d.toNat }
      forgetAll
    setPcMap pc (← len)
    if (← read).tgts.getD pc 0 ≠ 0 then checkFacts ((← read).lf.getD pc 0)
    setHead pc (← len)
    let extra ← genBody pc op d
    clearPcMap (pc + 1) (opSize op + extra - 1)
    return ⟨opSize op + extra, by simp only [opSize]; omega⟩

/-- The main loop, from `pc` (`L` is the code length). -/
def genFrom (L pc : Nat) : JM Unit := do
  if pc < L then
    let k ← genStep pc
    genFrom L (pc + k.1)
termination_by L - pc
decreasing_by have := k.2; omega

/-- Patch the jumps to bytecode pcs. -/
def genFixups : List (Nat × Nat) → JM Unit
  | [] => pure ()
  | f :: fs => do
    let target := (← get).pcMap.getD f.2 (-1)
    if target < 0 then fail else patchTo f.1 target.toNat
    genFixups fs

/-- The state `jit_compile` starts from (`pc_map`, `stype`, … are uninitialized there). -/
def initState (i : JIn) : JS :=
  { buf := [], pcMap := List.replicate i.fc.len 0, fix := [], deoptExit := 0, epilogue := 0,
    guards := [], nguardsTotal := 0, stype := List.replicate i.fc.maxStack 0,
    ssrc := List.replicate i.fc.maxStack 0, ltype := List.replicate (max i.fc.nlocals 1) 0,
    failed := false, virt := false, pb := 0, pkind := List.replicate (max i.fc.maxStack 1) 0,
    parg := List.replicate (max i.fc.maxStack 1) 0, spb := 0, spk := List.replicate 8 0,
    spa := List.replicate 8 0, head := List.replicate i.fc.len (-1) }

/-- The whole compiler. -/
def compileM : JM Unit := do
  forgetAll
  genPrologue
  genFrom (← read).fc.len 0
  genFixups (← get).fix

/-- The result of `jit_compile`: the final state (code in `buf`, unless `failed`). -/
def compile (i : JIn) : JS := ((compileM.run i).run (initState i)).2

end SafeJIT.Jit
