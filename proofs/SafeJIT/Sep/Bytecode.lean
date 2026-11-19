/-!
# Bytecode well-formedness

The compiler records, for each code byte, the operand stack depth before the instruction
starting there (`-1` for operand bytes). `CodeWF` is the invariant the compiler establishes
by construction (see `finish_function` in `src/compiler.c`). The interpreter and the JIT are
proved safe for every function satisfying it.
-/

namespace SafeJIT.Sep

namespace Op
def CONST := 0
def POP := 1
def DUP := 2
def DUP2 := 3
def GET_LOCAL := 4
def SET_LOCAL := 5
def GET_GLOBAL := 6
def SET_GLOBAL := 7
def ADD := 8
def SNE := 26
def NEG := 27
def DEC := 32
def JMP := 33
def JMP_IF_FALSE := 34
def JMP_IF_TRUE := 35
def CALL := 36
def RETURN := 37
def NEW_ARRAY := 38
def GET_ELEM := 39
def SET_ELEM := 40
def GET_LENGTH := 41
def NEW_OBJECT := 42
def GET_PROP := 43
def SET_PROP := 44
def COUNT := 45
end Op

/-- Operand bytes after the opcode (`op_operand_bytes`). -/
def opArgBytes (op : Nat) : Nat :=
  if op = 0 ∨ (4 ≤ op ∧ op ≤ 7) ∨ (33 ≤ op ∧ op ≤ 35) ∨ op = 38 ∨ op = 43 ∨ op = 44 then 2
  else if op = 36 then 1 else 0

def opSize (op : Nat) : Nat := 1 + opArgBytes op

/-- The bytecode of a function together with the metadata the interpreter relies on. -/
structure FnCode where
  code : List (BitVec 8)
  /-- `depth[pc]` as recorded by the compiler (`int16_t`) -/
  depth : List (BitVec 16)
  nlocals : Nat
  nconsts : Nat
  maxStack : Nat
  deriving DecidableEq

namespace FnCode
variable (m : FnCode)

def len : Nat := m.code.length

def byte (i : Nat) : Nat := (m.code.getD i 0).toNat

/-- The little-endian `u16` operand at `i`. -/
def u16 (i : Nat) : Nat := m.byte i + 256 * m.byte (i + 1)

/-- The recorded depth at `pc`, or `-1` past the end. -/
def depthAt (pc : Nat) : Int := if pc < m.len then (m.depth.getD pc 0).toInt else -1

/-- The instruction at `pc` pops `pops` and pushes `pushes` values (`RETURN` pushes nothing). -/
def effect (pc : Nat) : Nat × Nat :=
  let op := m.byte pc
  if op = Op.CONST ∨ op = Op.GET_LOCAL ∨ op = Op.GET_GLOBAL then (0, 1)
  else if op = Op.POP ∨ op = Op.SET_LOCAL ∨ op = Op.SET_GLOBAL ∨ op = Op.JMP_IF_FALSE ∨
    op = Op.JMP_IF_TRUE ∨ op = Op.RETURN then (1, 0)
  else if op = Op.DUP then (1, 2)
  else if op = Op.DUP2 then (2, 4)
  else if Op.ADD ≤ op ∧ op ≤ Op.SNE then (2, 1)
  else if op = Op.JMP then (0, 0)
  else if op = Op.CALL then (m.byte (pc + 1) + 1, 1)
  else if op = Op.NEW_ARRAY then (m.u16 (pc + 1), 1)
  else if op = Op.GET_ELEM then (2, 1)
  else if op = Op.SET_ELEM then (3, 1)
  -- `NEW_OBJECT`, `SET_PROP` (as numerals, so that `simp` decides these tests at other opcodes)
  else if op = 42 then (0, 1)
  else if op = 44 then (2, 1)
  else (1, 1)

/-- The well-formedness of the instruction at `pc`, entered with operand stack depth `d`. -/
def InstWF (pc : Nat) (d : Nat) : Prop :=
  let op := m.byte pc
  let pops := (m.effect pc).1
  let d' := d - pops + (m.effect pc).2
  op < Op.COUNT ∧ pc + opSize op ≤ m.len ∧ pops ≤ d ∧ d ≤ m.maxStack ∧ d' ≤ m.maxStack ∧
  (∀ j < opArgBytes op, m.depthAt (pc + 1 + j) = -1) ∧
  (op = Op.CONST → m.u16 (pc + 1) < m.nconsts) ∧
  (op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → m.u16 (pc + 1) < m.nlocals) ∧
  (op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → m.u16 (pc + 1) < 4096) ∧
  (op = Op.JMP ∨ op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE → m.depthAt (m.u16 (pc + 1)) = d') ∧
  (op ≠ Op.JMP ∧ op ≠ Op.RETURN → m.depthAt (pc + opSize op) = d') ∧
  (pc + opSize op < m.len → 0 ≤ m.depthAt (pc + opSize op))

instance (pc d : Nat) : Decidable (m.InstWF pc d) := by unfold InstWF; infer_instance

/-- Every instruction start (a byte with a nonnegative recorded depth) is well-formed, and
execution starts at `pc = 0` with an empty operand stack. The instruction starts are exactly
the points of the linear decoding from `0`, which is how the JIT walks the code. -/
def CodeWF : Prop :=
  m.depthAt 0 = 0 ∧ m.len ≤ 65535 ∧ m.nlocals ≤ 65535 ∧ m.maxStack ≤ 30001 ∧
  m.depth.length = m.len ∧
  ∀ pc, 0 ≤ m.depthAt pc → m.InstWF pc (m.depthAt pc).toNat

/-- The points of the linear decoding of the code from `0`, which is how the JIT walks it
(including unreachable code, whose bytes need not be instructions the interpreter runs). -/
inductive Walk : Nat → Prop
  | zero : Walk 0
  | step {pc : Nat} : Walk pc → pc < m.len → Walk (pc + opSize (m.byte pc))

/-- The linear decoding from `0` only meets valid opcodes and stays within the code. -/
def WalkWF : Prop :=
  ∀ pc, m.Walk pc → pc < m.len → m.byte pc < Op.COUNT ∧ pc + opSize (m.byte pc) ≤ m.len ∧
    0 ≤ m.depthAt pc

/-- `tgts` (the compiler's `is_target`) marks the target of every reachable jump. The JIT
resets its abstract types only at marked pcs, so its type facts hold at every jump target. -/
def TgtWF (tgts : List (BitVec 8)) : Prop :=
  ∀ pc, 0 ≤ m.depthAt pc →
    (m.byte pc = Op.JMP ∨ m.byte pc = Op.JMP_IF_FALSE ∨ m.byte pc = Op.JMP_IF_TRUE) →
    tgts.getD (m.u16 (pc + 1)) 0 ≠ 0

end FnCode

/-! Sanity checks on a small function: `CONST 0; RETURN`. -/

example : FnCode.CodeWF ⟨[0, 0, 0, 37], [0, -1, -1, 1], 0, 1, 2⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro pc hpc
  match pc, hpc with
  | 0, _ => decide
  | 3, _ => decide
  | 1, h | 2, h => exact absurd h (by decide)
  | n + 4, h => exact absurd h (by unfold FnCode.depthAt; rw [if_neg (by simp [FnCode.len])]; decide)

end SafeJIT.Sep
