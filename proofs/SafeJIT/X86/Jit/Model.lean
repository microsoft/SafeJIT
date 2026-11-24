import SafeJIT.X86.Symbols
import SafeJIT.Sep.Bytecode

/-!
# A model of the x86-64 JIT compiler

A Lean transcription of `jit_compile` of the x86-64 backend (`src/x86_64/jit.c`): the state of
`struct J` and every code generation function, as functions in a state monad over that state,
as `SafeJIT.Jit.compile` is for the RV64 backend (`src/jit.c`). The code buffer holds bytes;
branches are `rel32` fields, recorded by the offset of the field.

The transcription is literal, function by function, so that each C function's binary can be
proved against its model; loops become structural recursions. C `int`s are `Int`s (or `Nat`s
where they are register numbers, opcodes or offsets that are never negative).

The bytecode-level part (constants, struct offsets, opcodes, `strategy`, …) is the same as RV64's
(the C file is a copy of `src/jit.c`'s); it is restated here because the RV64 model imports the
RV64 symbol table, whose `&sym` notation clashes with the x86 one.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-! ## Registers, condition codes and instruction fields -/

def RAX := 0
def RCX := 1
def RDX := 2
def RBX := 3
def RSP := 4
def RBP := 5
def RSI := 6
def RDI := 7
def R8 := 8
def R9 := 9
def R10 := 10
def R11 := 11
def R12 := 12
def R13 := 13
def R14 := 14
def R15 := 15
def XMM0 := 0
def XMM1 := 1

/-- Condition codes: the low nibble of `Jcc`/`SETcc`; `cc ^^^ 1` is the negation. -/
def CC_O := 0x0
def CC_NO := 0x1
def CC_B := 0x2
def CC_AE := 0x3
def CC_E := 0x4
def CC_NE := 0x5
def CC_BE := 0x6
def CC_A := 0x7
def CC_S := 0x8
def CC_NS := 0x9
def CC_P := 0xa
def CC_NP := 0xb
def CC_L := 0xc
def CC_GE := 0xd
def CC_LE := 0xe
def CC_G := 0xf

/-- The `/digit` of the group-1 ALU instructions. -/
def ALU_ADD := 0
def ALU_OR := 1
def ALU_AND := 4
def ALU_SUB := 5
def ALU_XOR := 6
def ALU_CMP := 7
def SH_SHL := 4
def SH_SHR := 5
def SH_SAR := 7

/-- Frame slots. -/
def R_SLOTS := RBX
/-- `Frame *`. -/
def R_FRAME := RBP
def T0 := R11
def T1 := R10

/-- The first `NLREG` locals live in these callee-saved registers. -/
def NLREG := 4
def locRegs : List Nat := [R12, R13, R14, R15]
def locReg (l : Nat) : Nat := locRegs.getD l 0

/-! ## Bytecode-level constants (as in `SafeJIT.Jit`) -/

def TAG_INT : Int := 0xFFF9
def TAG_OBJ : Int := 0xFFFC
def INT_BOX : BitVec 64 := 0xFFF9000000000000
def V_FALSE : BitVec 64 := 0xFFFA000000000000
def V_TRUE : BitVec 64 := 0xFFFA000000000001
def CANON_NAN : BitVec 64 := 0x7FF8000000000000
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

/-- The addresses of `helpers` (`.rodata`) and `vm_globals` (`.bss`) in `safejit-x86_64`. -/
def helpersAddr : BitVec 64 := &helpers#64
def globalsAddr : BitVec 64 := &vm_globals#64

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
  against differently linked builds; `helpersAddr`, `globalsAddr` in `safejit-x86_64`) -/
  helpers : BitVec 64 := helpersAddr
  globals : BitVec 64 := globalsAddr
  /-- `fn->ics`, the function's inline caches -/
  ics : BitVec 64
  /-- the loop facts `lf[pc]`: assumed types (4 bits each) of the first `NFACT` locals -/
  lf : List (BitVec 64) := []

/-- `struct J`, minus the fields that stay constant (`fn`) or only matter for memory
management (`cap`, `cap_fix`). Branch positions (`fix`, `guards`, `deoptExit`, …) are byte
offsets; those of branches are the offsets of their `rel32` fields. -/
structure JS where
  buf : List (BitVec 8)
  /-- bytecode pc → byte offset, or `-1` -/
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
  /-- bytecode pc → byte offset of the code after its fact checks, or `-1` -/
  head : List Int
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

abbrev JM := ReaderT JIn (StateM JS)

def len : JM Nat := return (← get).buf.length

def fail : JM Unit := modify fun s => { s with failed := true }

/-! ## Emission -/

/-- `put8(j, b)`. -/
def put8 (b : BitVec 8) : JM Unit := modify fun s => { s with buf := s.buf ++ [b] }

/-- `put32(j, v)`: little-endian. -/
def put32 (v : BitVec 32) : JM Unit := do
  put8 (v.extractLsb' 0 8)
  put8 (v.extractLsb' 8 8)
  put8 (v.extractLsb' 16 8)
  put8 (v.extractLsb' 24 8)

/-- `put64(j, v)`: little-endian. -/
def put64 (v : BitVec 64) : JM Unit := do
  put32 (v.extractLsb' 0 32)
  put32 (v.extractLsb' 32 32)

/-- The `mod` field `emit` picks for `[rm + disp]`: `rbp`/`r13` always take a displacement. -/
def modOf (rm : Nat) (disp : Int) : Nat :=
  if disp = 0 ∧ rm % 8 ≠ RBP then 0 else if -128 ≤ disp ∧ disp < 128 then 1 else 2

/-- The REX byte of `emit` (`0x40` means none). -/
def rexOf (w reg rm : Nat) : Nat := 0x40 ||| w <<< 3 ||| (reg / 8 % 2) <<< 2 ||| (rm / 8 % 2)

/-- `emit(j, pfx, w, opc, reg, mem, rm, disp)`: `[pfx] [REX] opcode ModRM [SIB] [disp]`, with a
`0x0F xx` opcode if `opc > 0xff`. The r/m operand is `rm` if `mem` is false, else
`[rm + disp]`. -/
def emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) : JM Unit := do
  if pfx ≠ 0 then put8 (BitVec.ofNat 8 pfx)
  let rex := rexOf w reg rm
  if rex ≠ 0x40 then put8 (BitVec.ofNat 8 rex)
  if opc > 0xff then put8 (BitVec.ofNat 8 (opc / 256))
  put8 (BitVec.ofNat 8 (opc % 256))
  if !mem then
    put8 (BitVec.ofNat 8 (0xc0 ||| (reg % 8) <<< 3 ||| rm % 8))
  else
    let md := modOf rm disp
    put8 (BitVec.ofNat 8 (md <<< 6 ||| (reg % 8) <<< 3 ||| rm % 8))
    if rm % 8 = RSP then put8 0x24
    if md = 1 then put8 (BitVec.ofInt 8 disp)
    if md = 2 then put32 (BitVec.ofInt 32 disp)

/-- `emit_abs(j, w, opc, reg, addr)`: `[REX] opcode ModRM SIB disp32` with the absolute address
`addr` (below `2^31`) as the r/m operand (`mod` 00, `rm` 100, SIB `0x25`: no base, no index). -/
def emitAbs (w opc reg : Nat) (addr : BitVec 64) : JM Unit := do
  let rex := rexOf w reg 0
  if rex ≠ 0x40 then put8 (BitVec.ofNat 8 rex)
  put8 (BitVec.ofNat 8 opc)
  put8 (BitVec.ofNat 8 ((reg % 8) <<< 3 ||| RSP))
  put8 0x25
  put32 (addr.setWidth 32)

/-! ### Integer instructions -/

def MOV (d s : Nat) : JM Unit := emit 0 1 0x89 s false d 0
/-- `mov r32, r32` (zero-extends). -/
def MOV32 (d s : Nat) : JM Unit := emit 0 0 0x89 s false d 0
def LOAD (d base : Nat) (off : Int) : JM Unit := emit 0 1 0x8b d true base off
def LOAD32 (d base : Nat) (off : Int) : JM Unit := emit 0 0 0x8b d true base off
def STORE (base : Nat) (off : Int) (s : Nat) : JM Unit := emit 0 1 0x89 s true base off
def STORE32 (base : Nat) (off : Int) (s : Nat) : JM Unit := emit 0 0 0x89 s true base off
def LOAD_ABS (d : Nat) (addr : BitVec 64) : JM Unit := emitAbs 1 0x8b d addr
def STORE_ABS (addr : BitVec 64) (s : Nat) : JM Unit := emitAbs 1 0x89 s addr
def LEA (d base : Nat) (off : Int) : JM Unit := emit 0 1 0x8d d true base off
def ALU (op w d s : Nat) : JM Unit := emit 0 w (op <<< 3 ||| 1) s false d 0
def ALUI (op w d : Nat) (imm : Int) : JM Unit :=
  if -128 ≤ imm ∧ imm < 128 then do
    emit 0 w 0x83 op false d 0
    put8 (BitVec.ofInt 8 imm)
  else do
    emit 0 w 0x81 op false d 0
    put32 (BitVec.ofInt 32 imm)
def TEST (w a b : Nat) : JM Unit := emit 0 w 0x85 b false a 0
def IMUL (w d s : Nat) : JM Unit := emit 0 w 0x0faf d false s 0
def IDIV (w s : Nat) : JM Unit := emit 0 w 0xf7 7 false s 0
def CQO : JM Unit := do put8 0x48; put8 0x99
def NEG (w r : Nat) : JM Unit := emit 0 w 0xf7 3 false r 0
def NOT (w r : Nat) : JM Unit := emit 0 w 0xf7 2 false r 0
def SHIFT_CL (kind w r : Nat) : JM Unit := emit 0 w 0xd3 kind false r 0
def SHIFTI (kind w r sh : Nat) : JM Unit := do
  emit 0 w 0xc1 kind false r 0
  put8 (BitVec.ofNat 8 sh)
/-- Complement bit `bit` of `r` (64-bit). -/
def BTC (r bit : Nat) : JM Unit := do
  emit 0 1 0x0fba 7 false r 0
  put8 (BitVec.ofNat 8 bit)
def MOVSXD (d s : Nat) : JM Unit := emit 0 1 0x63 d false s 0
/-- `setcc`/`movzx` on a byte register: only `al`..`bl`, which need no REX prefix. -/
def SETCC (cc r : Nat) : JM Unit := emit 0 0 (0x0f90 ||| cc) 0 false r 0
def MOVZX8 (d s : Nat) : JM Unit := emit 0 0 0x0fb6 d false s 0

/-- `LI(j, d, v)`: load the 64-bit constant `v`. -/
def LI (d : Nat) (v : Int) : JM Unit :=
  if 0 ≤ v ∧ v ≤ 0xffffffff then do
    -- `mov r32, imm32` (zero-extends)
    if d ≥ 8 then put8 0x41
    put8 (BitVec.ofNat 8 (0xb8 ||| d % 8))
    put32 (BitVec.ofInt 32 v)
  else if -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then do
    -- `mov r/m64, imm32` (sign-extends)
    emit 0 1 0xc7 0 false d 0
    put32 (BitVec.ofInt 32 v)
  else do
    -- `movabs`
    put8 (BitVec.ofNat 8 (0x48 ||| d / 8 % 2))
    put8 (BitVec.ofNat 8 (0xb8 ||| d % 8))
    put64 (BitVec.ofInt 64 v)

def PUSH (r : Nat) : JM Unit := do
  if r ≥ 8 then put8 0x41
  put8 (BitVec.ofNat 8 (0x50 ||| r % 8))
def POP (r : Nat) : JM Unit := do
  if r ≥ 8 then put8 0x41
  put8 (BitVec.ofNat 8 (0x58 ||| r % 8))
def RET : JM Unit := put8 0xc3
def JMP_R (r : Nat) : JM Unit := emit 0 0 0xff 4 false r 0
def CALL_ABS (addr : BitVec 64) : JM Unit := emitAbs 0 0xff 2 addr

/-! ### SSE2 -/

def MOVQ_XR (x r : Nat) : JM Unit := emit 0x66 1 0x0f6e x false r 0
def MOVQ_RX (r x : Nat) : JM Unit := emit 0x66 1 0x0f7e x false r 0
def ADDSD (d s : Nat) : JM Unit := emit 0xf2 0 0x0f58 d false s 0
def MULSD (d s : Nat) : JM Unit := emit 0xf2 0 0x0f59 d false s 0
def SUBSD (d s : Nat) : JM Unit := emit 0xf2 0 0x0f5c d false s 0
def DIVSD (d s : Nat) : JM Unit := emit 0xf2 0 0x0f5e d false s 0
def CVTSI2SD32 (x r : Nat) : JM Unit := emit 0xf2 0 0x0f2a x false r 0
def UCOMISD (a b : Nat) : JM Unit := emit 0x66 0 0x0f2e a false b 0

/-! ## Branches and jumps -/

/-- `branch_fwd(j, cc)`: a jump (`cc = none`, `CC_ALWAYS`) or conditional jump with a `rel32`
to be patched; returns the offset of the `rel32` field. -/
def branchFwd (cc : Option Nat) : JM Nat := do
  match cc with
  | none => put8 0xe9
  | some c =>
    put8 0x0f
    put8 (BitVec.ofNat 8 (0x80 ||| c))
  put32 0
  return (← len) - 4

def jumpFwd : JM Nat := branchFwd none

/-- The `rel32` that `patch_to(j, at, target)` stores. -/
def relTo (at_ target : Nat) : BitVec 32 := BitVec.ofInt 32 ((target : Int) - (at_ + 4))

/-- `patch_to(j, at, target)`: point the `rel32` field at `at` to `target`. -/
def patchTo (at_ target : Nat) : JM Unit :=
  let rel := relTo at_ target
  modify fun s => { s with buf := ((s.buf.set at_ (rel.extractLsb' 0 8)).set (at_ + 1)
    (rel.extractLsb' 8 8) |>.set (at_ + 2) (rel.extractLsb' 16 8)).set (at_ + 3) (rel.extractLsb' 24 8) }

def patchHere (at_ : Nat) : JM Unit := do patchTo at_ (← len)

def jumpBack (target : Nat) : JM Unit := do patchTo (← jumpFwd) target

/-! ### Loop facts -/

def NFACT := 16
/-- The type that the facts `f` assume for local `l`. -/
def factOf (f : BitVec 64) (l : Nat) : Nat := ((f >>> (4 * l)) &&& 15).toNat
/-- The number of locals with facts. -/
def nfact (i : JIn) : Nat := min i.fc.nlocals NFACT
/-- The local types `lt` imply the facts `f` (`implies`). -/
def impliesF (lt : List Nat) (n : Nat) (f : BitVec 64) : Bool :=
  (List.range n).all fun l => factOf f l = AT_UNKNOWN ∨ factOf f l = lt.getD l 0

/-- `jump_to_pc_if(j, cc, target_pc)`: jump (if `cc`) to the code of bytecode `targetPc`:
straight to the head of a loop whose facts we know, or (patched at the end) to its entry.
(`note_jump` only records hints for the next pass, so it is not modeled.) -/
def jumpToPcIf (cc : Option Nat) (targetPc : Nat) : JM Unit := do
  let h := (← get).head.getD targetPc (-1)
  if 0 ≤ h ∧ impliesF (← get).ltype (nfact (← read)) ((← read).lf.getD targetPc 0) then
    patchTo (← branchFwd cc) h.toNat
  else
    let at_ ← branchFwd cc
    modify fun s => { s with fix := s.fix ++ [(at_, targetPc)] }

/-- A speculation guard: `if (cc)` deoptimize. -/
def deoptIf (cc : Option Nat) : JM Unit := do
  if (← get).guards.length = 64 then fail
  else
    let g ← branchFwd cc
    modify fun s => { s with guards := s.guards ++ [g], nguardsTotal := s.nguardsTotal + 1 }

/-- The number of register locals of the function. -/
def nlreg : JM Nat := return min (← read).fc.nlocals NLREG

/-- `mov [rbx + 8l], R(l)` for the `n` register locals from `l` on. -/
def spillN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | l, n + 1 => do STORE R_SLOTS (l * 8) (locReg l); spillN (l + 1) n

/-- `mov R(l), [rbx + 8l]` for the `n` register locals from `l` on. -/
def fillN : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | l, n + 1 => do LOAD (locReg l) R_SLOTS (l * 8); fillN (l + 1) n

def spillLocals : JM Unit := do spillN 0 (← nlreg)
def fillLocals : JM Unit := do fillN 0 (← nlreg)

/-- Arguments in `rdi`, `rsi`, `rdx`; result in `rax`. -/
def callHelper (h : Nat) : JM Unit := do
  spillLocals
  CALL_ABS ((← read).helpers + BitVec.ofNat 64 (h * 8))

/-! ## Frame access, boxing, guards -/

def localOff (i : Int) : Int := i * 8
def stackOff (k : Int) : JM Int := return ((← read).fc.nlocals + k) * 8

/-! ## The virtual operand stack -/

def P_MEM := 0
def P_REG := 1
def P_LOCAL := 2
def P_CONST := 3
def NPOOL := 4
/-- `INT_MAX`: `pb` after an op that left nothing pending -/
def INT_MAX : Nat := 2 ^ 31 - 1
def pool : List Nat := [RSI, RDI, R8, R9]
/-- The register of pending slot `k`. -/
def preg (k : Nat) : Nat := pool.getD (k % NPOOL) 0

def loadLocal (rd l : Nat) : JM Unit :=
  if l < NLREG then MOV rd (locReg l) else LOAD rd R_SLOTS (localOff l)

/-- The value `CONST` loads: a boxed int is re-boxed from its low 32 bits. -/
def constVal (v : BitVec 64) : BitVec 64 :=
  if v >>> 48 = 0xFFF9#64 then INT_BOX ||| (v.setWidth 32).setWidth 64 else v

def loadConst (rd : Nat) (v : BitVec 64) : JM Unit := LI rd (constVal v).toInt

def loadStack (rd : Nat) (k : Int) : JM Unit := do
  let s ← get
  if k < s.pb ∨ s.virt = false then LOAD rd R_SLOTS (← stackOff k)
  else if s.pkind.getD k.toNat 0 = P_REG then MOV rd (preg k.toNat)
  else if s.pkind.getD k.toNat 0 = P_LOCAL then loadLocal rd (s.parg.getD k.toNat 0).toNat
  else loadConst rd (s.parg.getD k.toNat 0)

def setPending (k : Int) (kind : Nat) (a : BitVec 64) : JM Unit :=
  modify fun s => { s with pkind := s.pkind.set k.toNat kind, parg := s.parg.set k.toNat a,
                           pb := if k < s.pb then k.toNat else s.pb }

def stypeAt (k : Int) : JM Nat := return (← get).stype.getD k.toNat 0

def storeStack (rs : Nat) (k : Int) (t : Nat) : JM Unit := do
  if (← get).virt then
    MOV (preg k.toNat) rs
    setPending k P_REG 0
  else STORE R_SLOTS (← stackOff k) rs
  modify fun s => { s with stype := s.stype.set k.toNat t, ssrc := s.ssrc.set k.toNat (-1) }

/-- Write the pending slot `k` (of the given kind) to the frame. -/
def materialize (k : Int) (kind : Nat) (a : BitVec 64) : JM Unit := do
  if kind = P_REG then STORE R_SLOTS (← stackOff k) (preg k.toNat)
  else if kind = P_LOCAL ∧ a.toNat < NLREG then STORE R_SLOTS (← stackOff k) (locReg a.toNat)
  else
    if kind = P_LOCAL then LOAD T1 R_SLOTS (localOff a.toNat) else loadConst T1 a
    STORE R_SLOTS (← stackOff k) T1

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

/-- The tag (top 16 bits) of `r` into `T0`. -/
def tagOf (r : Nat) : JM Unit := do
  MOV T0 r
  SHIFTI SH_SHR 1 T0 48

def guardInt (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) ≠ AT_INT then
    tagOf r
    ALUI ALU_CMP 0 T0 TAG_INT
    deoptIf (some CC_NE)
    refine k AT_INT
  MOVSXD r r

def guardBool (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) = AT_BOOL then return
  LI T0 V_FALSE.toInt
  ALU ALU_XOR 1 T0 r
  ALUI ALU_CMP 1 T0 2
  deoptIf (some CC_AE)
  refine k AT_BOOL

def guardArray (r : Nat) (k : Int) : JM Unit := do
  if (← stypeAt k) ≠ AT_ARRAY then
    tagOf r
    ALUI ALU_CMP 0 T0 TAG_OBJ
    deoptIf (some CC_NE)
  SHIFTI SH_SHL 1 r 16
  SHIFTI SH_SHR 1 r 16
  if (← stypeAt k) ≠ AT_ARRAY then
    LOAD32 T0 r AR_TYPE
    ALUI ALU_CMP 0 T0 OBJ_ARRAY
    deoptIf (some CC_NE)
    refine k AT_ARRAY

/-- The check of fact `t` (`AT_INT` … `AT_ARRAY`) about local `l` (`check_facts`). -/
def checkOne (l t : Nat) : JM Unit := do
  loadLocal T1 l
  if t = AT_BOOL then
    LI T0 V_FALSE.toInt
    ALU ALU_XOR 1 T0 T1
    ALUI ALU_CMP 1 T0 2
    deoptIf (some CC_AE)
  else
    tagOf T1
    ALUI ALU_CMP 0 T0 (if t = AT_ARRAY then TAG_OBJ else TAG_INT)
    deoptIf (some (if t = AT_DOUBLE then CC_AE else CC_NE))
    if t = AT_ARRAY then
      SHIFTI SH_SHL 1 T1 16
      SHIFTI SH_SHR 1 T1 16
      LOAD32 T0 T1 AR_TYPE
      ALUI ALU_CMP 0 T0 OBJ_ARRAY
      deoptIf (some CC_NE)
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

def loadDouble (x : Nat) (k : Int) : JM Unit := do
  loadStack T1 k
  let t ← stypeAt k
  if t = AT_INT then CVTSI2SD32 x T1
  else if t = AT_DOUBLE then MOVQ_XR x T1
  else
    tagOf T1
    ALUI ALU_CMP 0 T0 TAG_INT
    let notInt ← branchFwd (some CC_NE)
    CVTSI2SD32 x T1
    let done ← jumpFwd
    patchHere notInt
    deoptIf (some CC_AE)
    MOVQ_XR x T1
    patchHere done

def canonNan (r : Nat) : JM Unit := do
  LI T0 INT_BOX.toInt
  ALU ALU_CMP 1 r T0
  let ok ← branchFwd (some CC_B)
  LI r CANON_NAN.toInt
  patchHere ok

def boxInt (r : Nat) : JM Unit := do
  MOV32 r r
  LI T0 INT_BOX.toInt
  ALU ALU_OR 1 r T0

def boxBool (r : Nat) : JM Unit := do
  LI T0 V_FALSE.toInt
  ALU ALU_OR 1 r T0

/-- `rax` = boxed `cc ? true : false`. -/
def setBool (cc : Nat) : JM Unit := do
  SETCC cc RAX
  MOVZX8 RAX RAX
  boxBool RAX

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

/-- The signed condition of a comparison: `a <op> b` after `cmp a, b`. -/
def compareCc (op : Nat) : Nat :=
  if op = Op.LT then CC_L
  else if op = Op.GE then CC_GE
  else if op = Op.GT then CC_G
  else if op = Op.LE then CC_LE
  else if op = Op.EQ ∨ op = Op.SEQ then CC_E
  else CC_NE

/-! ## Code generation for each bytecode -/

/-- The integer fast path of a binary arithmetic operation, on the unboxed operands in `rax`,
`rcx`; the result is in `eax`. -/
def genIntArith (op : Nat) : JM Unit := do
  if op = Sep.Op.ADD then
    ALU ALU_ADD 0 RAX RCX
    deoptIf (some CC_O)
  else if op = Op.SUB then
    ALU ALU_SUB 0 RAX RCX
    deoptIf (some CC_O)
  else if op = Op.MUL then
    MOV RDX RAX
    IMUL 0 RDX RCX
    deoptIf (some CC_O)
    TEST 0 RDX RDX
    let nonzero ← branchFwd (some CC_NE)
    MOV T0 RAX
    ALU ALU_OR 0 T0 RCX
    deoptIf (some CC_S)
    patchHere nonzero
    MOV RAX RDX
  else if op = Op.DIV then
    TEST 1 RCX RCX
    deoptIf (some CC_E)
    TEST 1 RAX RAX
    let nonzero ← branchFwd (some CC_NE)
    TEST 1 RCX RCX
    deoptIf (some CC_S)
    patchHere nonzero
    CQO
    IDIV 1 RCX
    TEST 1 RDX RDX
    deoptIf (some CC_NE)
    MOVSXD T0 RAX
    ALU ALU_CMP 1 T0 RAX
    deoptIf (some CC_NE)
  else if op = Op.MOD then
    TEST 1 RCX RCX
    deoptIf (some CC_E)
    MOV T0 RAX
    CQO
    IDIV 1 RCX
    TEST 1 RDX RDX
    let nonzero ← branchFwd (some CC_NE)
    TEST 1 T0 T0
    deoptIf (some CC_S)
    patchHere nonzero
    MOV RAX RDX
  else if op = Op.BAND then ALU ALU_AND 0 RAX RCX
  else if op = Op.BOR then ALU ALU_OR 0 RAX RCX
  else if op = Op.BXOR then ALU ALU_XOR 0 RAX RCX
  else if op = Op.SHL then SHIFT_CL SH_SHL 0 RAX
  else if op = Op.SHR then SHIFT_CL SH_SAR 0 RAX
  else if op = Op.USHR then
    SHIFT_CL SH_SHR 0 RAX
    TEST 0 RAX RAX
    deoptIf (some CC_S)

/-- The double comparison of `xmm0`, `xmm1` into `al` (`ucomisd` sets ZF, PF and CF when
unordered: "above"/"above or equal" are false then, and equality also checks "not parity"). -/
def genDblCompare (op : Nat) : JM Unit := do
  if op = Op.LT then
    UCOMISD XMM1 XMM0
    SETCC CC_A RAX
  else if op = Op.GT then
    UCOMISD XMM0 XMM1
    SETCC CC_A RAX
  else if op = Op.LE then
    UCOMISD XMM1 XMM0
    SETCC CC_AE RAX
  else if op = Op.GE then
    UCOMISD XMM0 XMM1
    SETCC CC_AE RAX
  else
    UCOMISD XMM0 XMM1
    SETCC CC_E RAX
    SETCC CC_NP RCX
    ALU ALU_AND 0 RAX RCX

/-- Binary operation: `a` = slot `d-2`, `b` = slot `d-1`, result → slot `d-2`. With
`branch = some (op', target)` the comparison is fused with the conditional jump `op'`. -/
def genBinopInt (op : Nat) (d : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  let ka := d - 2
  let kb := d - 1
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  loadStack RAX ka
  loadStack RCX kb
  guardInt RAX ka
  guardInt RCX kb
  if isCompare op then
    let cc := compareCc op
    ALU ALU_CMP 1 RAX RCX
    match branch with
    | some (_, target) => jumpToPcIf (some (if jumpWhen then cc else cc ^^^ 1)) target
    | none =>
      setBool cc
      storeStack RAX ka AT_BOOL
  else
    genIntArith op
    boxInt RAX
    storeStack RAX ka AT_INT

def genBinopDouble (op : Nat) (d : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  let ka := d - 2
  let kb := d - 1
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  loadDouble XMM0 ka
  loadDouble XMM1 kb
  if op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV then
    if op = Sep.Op.ADD then ADDSD XMM0 XMM1
    else if op = Op.SUB then SUBSD XMM0 XMM1
    else if op = Op.MUL then MULSD XMM0 XMM1
    else DIVSD XMM0 XMM1
    MOVQ_RX RAX XMM0
    canonNan RAX
    storeStack RAX ka AT_DOUBLE
  else
    let negate := op = Op.NE ∨ op = Sep.Op.SNE
    genDblCompare op
    MOVZX8 RAX RAX
    match branch with
    | some (_, target) =>
      TEST 0 RAX RAX
      jumpToPcIf (some (if jumpWhen ≠ negate then CC_NE else CC_E)) target
    | none =>
      if negate then ALUI ALU_XOR 0 RAX 1
      boxBool RAX
      storeStack RAX ka AT_BOOL

def genBinopGeneric (op : Nat) (d : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  let ka := d - 2
  let kb := d - 1
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  LI RDI op
  loadStack RSI ka
  loadStack RDX kb
  callHelper H_BINOP
  match branch with
  | some (_, target) =>
    LI T0 V_FALSE.toInt
    ALU ALU_CMP 1 RAX T0
    jumpToPcIf (some (if jumpWhen then CC_NE else CC_E)) target
  | none => storeStack RAX ka (if isCompare op then AT_BOOL else AT_UNKNOWN)

/-- Binary operation: `a` = slot `d-2`, `b` = slot `d-1`, result in slot `d-2`; a comparison
is fused with the conditional jump `branch` (op, target), if any. -/
def genBinop (pc op : Nat) (d : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  let s := strategy (← read) pc
  if s = S_INT then genBinopInt op d branch
  else if s = S_DOUBLE then genBinopDouble op d branch
  else genBinopGeneric op d branch

def genUnopInt (op : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  loadStack RAX k
  guardInt RAX k
  if op = Op.NOT then
    TEST 0 RAX RAX
    setBool CC_E
    storeStack RAX k AT_BOOL
  else
    if op = Sep.Op.NEG then
      TEST 0 RAX RAX
      deoptIf (some CC_E)
      NEG 0 RAX
      deoptIf (some CC_O)
    else if op = Op.INC ∨ op = Sep.Op.DEC then
      ALUI (if op = Op.INC then ALU_ADD else ALU_SUB) 0 RAX 1
      deoptIf (some CC_O)
    else if op = Op.BNOT then NOT 0 RAX
    boxInt RAX
    storeStack RAX k AT_INT

def genUnopBool (d : Int) : JM Unit := do
  let k := d - 1
  loadStack RAX k
  guardBool RAX k
  ALUI ALU_XOR 1 RAX 1
  storeStack RAX k AT_BOOL

def genUnopDouble (op : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  if op = Op.TONUM then
    let t ← stypeAt k
    if t = AT_INT ∨ t = AT_DOUBLE then return
    loadStack RAX k
    tagOf RAX
    ALUI ALU_CMP 0 T0 TAG_INT
    deoptIf (some CC_A)
  else
    loadDouble XMM0 k
    if op = Sep.Op.NEG then
      MOVQ_RX RAX XMM0
      BTC RAX 63
    else
      LI T0 1
      CVTSI2SD32 XMM1 T0
      if op = Op.INC then ADDSD XMM0 XMM1 else SUBSD XMM0 XMM1
      MOVQ_RX RAX XMM0
    canonNan RAX
    storeStack RAX k AT_DOUBLE

def genUnopGeneric (op : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  LI RDI op
  loadStack RSI k
  callHelper H_UNOP
  storeStack RAX k (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)

def genUnop (pc op : Nat) (d : Int) : JM Unit := do
  let s := strategy (← read) pc
  if s = S_INT then genUnopInt op d
  else if s = S_BOOL then genUnopBool d
  else if s = S_DOUBLE then genUnopDouble op d
  else genUnopGeneric op d

def genCondJump (pc op : Nat) (d : Int) (target : Nat) : JM Unit := do
  let k := d - 1
  let s := strategy (← read) pc
  let jumpWhen := op = Sep.Op.JMP_IF_TRUE
  if s = S_BOOL ∨ (← stypeAt k) = AT_BOOL then
    loadStack RAX k
    guardBool RAX k
    LI T0 V_FALSE.toInt
    ALU ALU_CMP 1 RAX T0
  else if s = S_INT then
    loadStack RAX k
    guardInt RAX k
    TEST 0 RAX RAX
  else
    loadStack RDI k
    callHelper H_TRUTHY
    MOVZX8 RAX RAX
    TEST 0 RAX RAX
  jumpToPcIf (some (if jumpWhen then CC_NE else CC_E)) target

/-- Bounds-check the int32 index in `rcx` against the Array in `rax` and leave the address of
the element in `T0`. -/
def elemAddr : JM Unit := do
  LOAD32 T0 RAX AR_LEN
  MOV32 RCX RCX
  ALU ALU_CMP 1 RCX T0
  deoptIf (some CC_AE)
  LOAD T0 RAX AR_DATA
  SHIFTI SH_SHL 1 RCX 3
  ALU ALU_ADD 1 T0 RCX

def genGetElem (pc : Nat) (d : Int) : JM Unit := do
  let ka := d - 2
  let ki := d - 1
  if strategy (← read) pc ≠ S_ARRAY then
    loadStack RDI ka
    loadStack RSI ki
    callHelper H_GET_ELEM
    storeStack RAX ka AT_UNKNOWN
  else
    loadStack RAX ka
    loadStack RCX ki
    guardArray RAX ka
    guardInt RCX ki
    elemAddr
    LOAD RAX T0 0
    storeStack RAX ka AT_UNKNOWN

def genSetElem (pc : Nat) (d : Int) : JM Unit := do
  let ka := d - 3
  let ki := d - 2
  let kv := d - 1
  let vtype ← stypeAt kv
  if strategy (← read) pc ≠ S_ARRAY then
    loadStack RDI ka
    loadStack RSI ki
    loadStack RDX kv
    callHelper H_SET_ELEM
    storeStack RAX ka vtype
  else
    loadStack RAX ka
    loadStack RCX ki
    loadStack RDX kv
    guardArray RAX ka
    guardInt RCX ki
    elemAddr
    STORE T0 0 RDX
    storeStack RDX ka vtype

/-- Patch every branch of `gs` to here. -/
def patchAll : List Nat → JM Unit
  | [] => pure ()
  | g :: gs => do patchHere g; patchAll gs

/-- `&fn->ics[u16]` of the instruction at `pc`, as `LI` sees it. -/
def icAddr (i : JIn) (pc : Nat) : Int := (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))).toInt

/-- The receiver check of the inline caches; returns the branches to the miss path. Leaves the
object pointer in `T0` on the hit path; clobbers `T1` and `rcx` only. -/
def genIcCheck (obj ic : Nat) : JM (List Nat) := do
  tagOf obj
  ALUI ALU_CMP 0 T0 TAG_OBJ
  let m1 ← branchFwd (some CC_NE)
  MOV T0 obj
  SHIFTI SH_SHL 1 T0 16
  SHIFTI SH_SHR 1 T0 16
  LOAD32 T1 T0 AR_TYPE
  ALUI ALU_CMP 0 T1 OBJ_OBJECT
  let m2 ← branchFwd (some CC_NE)
  LOAD T1 T0 OB_SHAPE
  LOAD RCX ic IC_SHAPE
  ALU ALU_CMP 1 T1 RCX
  let m3 ← branchFwd (some CC_NE)
  return [m1, m2, m3]

def genGetProp (pc : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  loadStack RDI k
  LI RSI (icAddr (← read) pc)
  let ms ← genIcCheck RDI RSI
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  let m4 ← branchFwd (some CC_NE)
  LOAD32 RCX RSI IC_SLOT
  LOAD T0 T0 OB_SLOTS
  SHIFTI SH_SHL 1 RCX 3
  ALU ALU_ADD 1 T0 RCX
  LOAD RAX T0 0
  let done ← jumpFwd
  patchAll (ms ++ [m4])
  callHelper H_GET_PROP
  patchHere done
  storeStack RAX k AT_UNKNOWN

def genSetProp (pc : Nat) (d : Int) : JM Unit := do
  let ko := d - 2
  let kv := d - 1
  let vtype ← stypeAt kv
  loadStack RDI ko
  LI RSI (icAddr (← read) pc)
  loadStack RDX kv
  let ms ← genIcCheck RDI RSI
  LOAD32 RCX RSI IC_SLOT
  LOAD T1 T0 OB_SLOTS
  SHIFTI SH_SHL 1 RCX 3
  ALU ALU_ADD 1 T1 RCX
  STORE T1 0 RDX
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  let same ← branchFwd (some CC_E)
  STORE T0 OB_SHAPE RCX
  patchHere same
  MOV RAX RDX
  let done ← jumpFwd
  patchAll ms
  callHelper H_SET_PROP
  patchHere done
  storeStack RAX ko vtype

def genObjOp (pc : Nat) (d : Int) : JM Unit := do
  let op := (← read).fc.byte pc
  if op = Sep.Op.NEW_OBJECT then
    callHelper H_NEW_OBJECT
    storeStack RAX d AT_UNKNOWN
  else if op = Sep.Op.GET_PROP then genGetProp pc d
  else genSetProp pc d

def genGetLength (pc : Nat) (d : Int) : JM Unit := do
  let k := d - 1
  if strategy (← read) pc ≠ S_ARRAY then
    loadStack RDI k
    callHelper H_GET_LENGTH
    storeStack RAX k AT_UNKNOWN
  else
    loadStack RAX k
    guardArray RAX k
    LOAD32 RAX RAX AR_LEN
    boxInt RAX
    storeStack RAX k AT_INT

/-- The registers the prologue saves, in order. -/
def savedRegs : List Nat := [RBX, RBP, R12, R13, R14, R15]

def pushAll : List Nat → JM Unit
  | [] => pure ()
  | r :: rs => do PUSH r; pushAll rs

def popAll : List Nat → JM Unit
  | [] => pure ()
  | r :: rs => do POP r; popAll rs

/-- Prologue (the entry point, called as `int entry(Frame *f, void *native_target)`), deopt
exit and epilogue. -/
def genPrologue : JM Unit := do
  pushAll savedRegs
  ALUI ALU_SUB 1 RSP 8
  MOV R_FRAME RDI
  LOAD R_SLOTS RDI F_SLOTS
  fillLocals
  JMP_R RSI
  let de ← len
  modify fun s => { s with deoptExit := de }
  spillLocals
  STORE32 R_FRAME F_PC RAX
  STORE32 R_FRAME F_SP RCX
  LI RAX 1
  let ep ← len
  modify fun s => { s with epilogue := ep }
  ALUI ALU_ADD 1 RSP 8
  popAll savedRegs.reverse
  RET

/-! ## The main loop -/

def setPcMap (pc : Nat) (v : Int) : JM Unit :=
  modify fun s => { s with pcMap := s.pcMap.set pc v }

/-- `pc_map[i] = -1` for the `n` entries from `a`. -/
def clearPcMap (a : Nat) : Nat → JM Unit
  | 0 => pure ()
  | n + 1 => do setPcMap a (-1); clearPcMap (a + 1) n

def genConst (v : BitVec 64) (d : Int) : JM Unit := do
  let t := if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
    else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN
  setPending d P_CONST v
  modify fun s => { s with stype := s.stype.set d.toNat t, ssrc := s.ssrc.set d.toNat (-1) }

def genDup (d : Int) : JM Unit := do
  loadStack (preg d.toNat) (d - 1)
  setPending d P_REG 0
  modify fun s => { s with stype := s.stype.set d.toNat (s.stype.getD (d - 1).toNat 0),
                           ssrc := s.ssrc.set d.toNat (s.ssrc.getD (d - 1).toNat (-1)) }

def genDup2 (d : Int) : JM Unit := do
  loadStack (preg d.toNat) (d - 2)
  setPending d P_REG 0
  modify fun s => { s with stype := s.stype.set d.toNat (s.stype.getD (d - 2).toNat 0),
                           ssrc := s.ssrc.set d.toNat (s.ssrc.getD (d - 2).toNat (-1)) }
  loadStack (preg (d + 1).toNat) (d - 1)
  setPending (d + 1) P_REG 0
  modify fun s => { s with
    stype := s.stype.set (d + 1).toNat (s.stype.getD (d - 1).toNat 0),
    ssrc := s.ssrc.set (d + 1).toNat (s.ssrc.getD (d - 1).toNat (-1)) }

def genGetLocal (l : Nat) (d : Int) : JM Unit := do
  setPending d P_LOCAL (BitVec.ofNat 64 l)
  modify fun s => { s with stype := s.stype.set d.toNat (s.ltype.getD l 0),
                           ssrc := s.ssrc.set d.toNat l }

/-- Give the pending copies of local `l` among the `c` slots from `k` on their own register. -/
def convLocal (l : Nat) : Nat → Nat → JM Unit
  | _, 0 => pure ()
  | k, c + 1 => do
    let s ← get
    if s.pkind.getD k 0 = P_LOCAL ∧ s.parg.getD k 0 = BitVec.ofNat 64 l then
      loadLocal (preg k) l
      modify fun s => { s with pkind := s.pkind.set k P_REG }
    convLocal l (k + 1) c

def genSetLocal (l : Nat) (d : Int) : JM Unit := do
  convLocal l (← get).pb (min (d - 1 - (← get).pb).toNat NPOOL)
  if l < NLREG then loadStack (locReg l) (d - 1)
  else
    loadStack T0 (d - 1)
    STORE R_SLOTS (localOff l) T0
  modify fun s => { s with
    ssrc := (List.range s.ssrc.length).map fun (k : Nat) =>
      if (k : Int) < d - 1 ∧ s.ssrc.getD k (-1) = (l : Int) then -1 else s.ssrc.getD k (-1)
    ltype := s.ltype.set l (s.stype.getD (d - 1).toNat 0) }

def genGetGlobal (g : Nat) (d : Int) : JM Unit := do
  LOAD_ABS T0 ((← read).globals + BitVec.ofNat 64 (g * 8))
  storeStack T0 d AT_UNKNOWN

def genSetGlobal (g : Nat) (d : Int) : JM Unit := do
  loadStack T0 (d - 1)
  STORE_ABS ((← read).globals + BitVec.ofNat 64 (g * 8)) T0

def genCall (argc : Nat) (d : Int) : JM Unit := do
  let k := d - 1 - argc
  MOV RDI R_FRAME
  LI RSI ((← read).fc.nlocals + k)
  LI RDX argc
  callHelper H_CALL
  storeStack RAX k AT_UNKNOWN

def genReturn (d : Int) : JM Unit := do
  loadStack RAX (d - 1)
  STORE R_FRAME F_RET RAX
  ALU ALU_XOR 0 RAX RAX
  jumpBack (← get).epilogue

def genNewArray (n : Nat) (d : Int) : JM Unit := do
  let k := d - n
  LEA RDI R_SLOTS (← stackOff k)
  LI RSI n
  callHelper H_NEW_ARRAY
  storeStack RAX k AT_UNKNOWN

/-- The code of the instruction `op` at `pc` (operand stack depth `d`). Returns the size of a
conditional jump fused into it (or `0`). -/
def genInsn (pc op : Nat) (d : Int) : JM Nat := do
  let i ← read
  let fc := i.fc
  let next := pc + opSize op
  let u16 := fc.u16 (pc + 1)
  if collectsFeedback op ∧ fbAt i pc = 0 then
    deoptIf none
    return 0
  if op = Sep.Op.CONST then genConst (i.consts.getD u16 0) d
  else if op = Sep.Op.POP then pure ()
  else if op = Sep.Op.DUP then genDup d
  else if op = Sep.Op.DUP2 then genDup2 d
  else if op = Sep.Op.GET_LOCAL then genGetLocal u16 d
  else if op = Sep.Op.SET_LOCAL then genSetLocal u16 d
  else if op = Sep.Op.GET_GLOBAL then genGetGlobal u16 d
  else if op = Sep.Op.SET_GLOBAL then genSetGlobal u16 d
  else if op = Sep.Op.JMP then jumpToPcIf none u16
  else if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE then genCondJump pc op d u16
  else if op = Sep.Op.CALL then genCall (fc.byte (pc + 1)) d
  else if op = Sep.Op.RETURN then genReturn d
  else if op = Sep.Op.NEW_ARRAY then genNewArray u16 d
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

/-- Materialize the `c` pending slots from `k` on, as the snapshot `spb`/`spk`/`spa` has them. -/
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

/-- The deopt stub shared by the guards of the instruction at `guardPc`:
`jmp over; stub: (materialize pending slots); eax = pc; ecx = depth; jmp deopt_exit; over:`. -/
def genStub (guardPc : Nat) : JM Unit := do
  if (← get).guards.length ≠ 0 then
    let over ← jumpFwd
    patchAll (← get).guards
    let s ← get
    stubN s.spb (min ((← read).fc.depthAt guardPc - s.spb).toNat NPOOL)
    LI RAX guardPc
    LI RCX ((← read).fc.depthAt guardPc)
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

def setHead (pc : Nat) (v : Int) : JM Unit :=
  modify fun s => { s with head := s.head.set pc v }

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
    head := List.replicate i.fc.len (-1), failed := false, virt := false, pb := 0,
    pkind := List.replicate (max i.fc.maxStack 1) 0, parg := List.replicate (max i.fc.maxStack 1) 0,
    spb := 0, spk := List.replicate NPOOL 0, spa := List.replicate NPOOL 0 }

/-- One pass of the compiler (`compile_pass`), with the loop facts `lf` of the input. `jit_compile`
runs it with the facts that a first pass finds; any facts are sound. -/
def compileM : JM Unit := do
  forgetAll
  genPrologue
  genFrom (← read).fc.len 0
  genFixups (← get).fix

/-- The result of `jit_compile`: the final state (code in `buf`, unless `failed`). -/
def compile (i : JIn) : JS := ((compileM.run i).run (initState i)).2

end SafeJIT.X86.Jit
