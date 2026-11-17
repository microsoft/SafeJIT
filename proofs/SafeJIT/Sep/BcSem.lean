import SafeJIT.Sep.Bytecode

/-!
# A reference semantics of the bytecode

`Bc.Step fc cs` is one step of a function with code `fc` and constants `cs` on its frame: the pc,
the locals and the operand stack (`Bc.St`). It is exact about everything the frame determines:
which instruction runs next, the values moved between the constants, the locals and the operand
stack, and the values left untouched. The values that the runtime computes (arithmetic, property
and element reads, calls, globals) are unconstrained: this semantics does not model the heap, and
floating point is opaque in the ISA model, so neither the interpreter nor the JIT can be shown to
compute any particular one of them. Only the truthiness of booleans, `null`, `undefined` and
int32s is fixed (`Bc.Truthy`), as `rt_truthy` decides it without the heap or floating point.

The interpreter and the JIT code are both proved to follow `Bc.Steps`: in particular every
deoptimization hands the interpreter a frame that the bytecode reaches from the frame at entry.
-/

namespace SafeJIT.Sep.Bc

/-- The frame of an activation: the pc, the locals and the operand stack (bottom first). -/
structure St where
  pc : Nat
  ls : List (BitVec 64)
  st : List (BitVec 64)

def vFalse : BitVec 64 := 0xFFFA000000000000#64
def vTrue : BitVec 64 := 0xFFFA000000000001#64
def vNull : BitVec 64 := 0xFFFA000000000002#64
def vUndef : BitVec 64 := 0xFFFA000000000003#64

/-- An int32 value (`is_int`). -/
def IsInt (v : BitVec 64) : Prop := v >>> 48 = 0xFFF9#64

/-- `rt_truthy(v) = b`, where the frame decides it: booleans, `null`, `undefined` and int32s. Any
other value may be truthy or not here. -/
def Truthy (v : BitVec 64) (b : Bool) : Prop :=
  (v = vTrue → b = true) ∧ (v = vFalse ∨ v = vNull ∨ v = vUndef → b = false) ∧
  (IsInt v → b = decide (v.extractLsb' 0 32 ≠ 0))

/-- One instruction (see `run` in `src/interp.c`). `RETURN` has no step (see `Ret`). -/
inductive Step (fc : FnCode) (cs : List (BitVec 64)) : St → St → Prop
  | const {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.CONST → cs[fc.u16 (pc + 1)]? = some v →
      Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [v]⟩
  | pop {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.POP → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 1, ls, st⟩
  | dup {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.DUP → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 1, ls, st ++ [v, v]⟩
  | dup2 {pc : Nat} {ls st : List (BitVec 64)} {u v : BitVec 64} :
      fc.byte pc = Op.DUP2 → Step fc cs ⟨pc, ls, st ++ [u, v]⟩ ⟨pc + 1, ls, st ++ [u, v, u, v]⟩
  | getLocal {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.GET_LOCAL → ls[fc.u16 (pc + 1)]? = some v →
      Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [v]⟩
  | setLocal {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.SET_LOCAL → fc.u16 (pc + 1) < ls.length →
      Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 3, ls.set (fc.u16 (pc + 1)) v, st⟩
  | getGlobal {pc : Nat} {ls st : List (BitVec 64)} (r : BitVec 64) :
      fc.byte pc = Op.GET_GLOBAL → Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [r]⟩
  | setGlobal {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.SET_GLOBAL → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 3, ls, st⟩
  | binop {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64} (r : BitVec 64) :
      Op.ADD ≤ fc.byte pc → fc.byte pc ≤ Op.SNE →
      Step fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨pc + 1, ls, st ++ [r]⟩
  | unop {pc : Nat} {ls st : List (BitVec 64)} {a : BitVec 64} (r : BitVec 64) :
      Op.NEG ≤ fc.byte pc → fc.byte pc ≤ Op.DEC →
      Step fc cs ⟨pc, ls, st ++ [a]⟩ ⟨pc + 1, ls, st ++ [r]⟩
  | jmp {pc : Nat} {ls st : List (BitVec 64)} :
      fc.byte pc = Op.JMP → Step fc cs ⟨pc, ls, st⟩ ⟨fc.u16 (pc + 1), ls, st⟩
  /-- `JMP_IF_FALSE`/`JMP_IF_TRUE`: jump iff the truthiness `b` of the popped value says so. -/
  | jmpIf {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} (b : Bool) :
      (fc.byte pc = Op.JMP_IF_FALSE ∨ fc.byte pc = Op.JMP_IF_TRUE) → Truthy v b →
      Step fc cs ⟨pc, ls, st ++ [v]⟩
        ⟨if b = decide (fc.byte pc = Op.JMP_IF_TRUE) then fc.u16 (pc + 1) else pc + 3, ls, st⟩
  /-- `CALL argc`: pops the callee and its `argc` arguments, pushes the result. -/
  | call {pc : Nat} {ls st : List (BitVec 64)} {c : BitVec 64} {args : List (BitVec 64)}
      (r : BitVec 64) :
      fc.byte pc = Op.CALL → args.length = fc.byte (pc + 1) →
      Step fc cs ⟨pc, ls, st ++ c :: args⟩ ⟨pc + 2, ls, st ++ [r]⟩
  | newArray {pc : Nat} {ls st : List (BitVec 64)} {vs : List (BitVec 64)} (r : BitVec 64) :
      fc.byte pc = Op.NEW_ARRAY → vs.length = fc.u16 (pc + 1) →
      Step fc cs ⟨pc, ls, st ++ vs⟩ ⟨pc + 3, ls, st ++ [r]⟩
  | getElem {pc : Nat} {ls st : List (BitVec 64)} {a i : BitVec 64} (r : BitVec 64) :
      fc.byte pc = Op.GET_ELEM → Step fc cs ⟨pc, ls, st ++ [a, i]⟩ ⟨pc + 1, ls, st ++ [r]⟩
  /-- `SET_ELEM` leaves the stored value on the stack. -/
  | setElem {pc : Nat} {ls st : List (BitVec 64)} {a i v : BitVec 64} :
      fc.byte pc = Op.SET_ELEM → Step fc cs ⟨pc, ls, st ++ [a, i, v]⟩ ⟨pc + 1, ls, st ++ [v]⟩
  | getLength {pc : Nat} {ls st : List (BitVec 64)} {a : BitVec 64} (r : BitVec 64) :
      fc.byte pc = Op.GET_LENGTH → Step fc cs ⟨pc, ls, st ++ [a]⟩ ⟨pc + 1, ls, st ++ [r]⟩
  | newObject {pc : Nat} {ls st : List (BitVec 64)} (r : BitVec 64) :
      fc.byte pc = Op.NEW_OBJECT → Step fc cs ⟨pc, ls, st⟩ ⟨pc + 1, ls, st ++ [r]⟩
  | getProp {pc : Nat} {ls st : List (BitVec 64)} {o : BitVec 64} (r : BitVec 64) :
      fc.byte pc = Op.GET_PROP → Step fc cs ⟨pc, ls, st ++ [o]⟩ ⟨pc + 3, ls, st ++ [r]⟩
  | setProp {pc : Nat} {ls st : List (BitVec 64)} {o v : BitVec 64} (r : BitVec 64) :
      fc.byte pc = Op.SET_PROP → Step fc cs ⟨pc, ls, st ++ [o, v]⟩ ⟨pc + 3, ls, st ++ [r]⟩

/-- Any number of steps. -/
inductive Steps (fc : FnCode) (cs : List (BitVec 64)) : St → St → Prop
  | refl (s : St) : Steps fc cs s s
  | step {s t u : St} : Step fc cs s t → Steps fc cs t u → Steps fc cs s u

/-- The frame `s` returns `r`. -/
def Ret (fc : FnCode) (s : St) (r : BitVec 64) : Prop :=
  fc.byte s.pc = Op.RETURN ∧ s.st.getLast? = some r

/-- From the frame `s`, the function may return `r`. -/
def Returns (fc : FnCode) (cs : List (BitVec 64)) (s : St) (r : BitVec 64) : Prop :=
  ∃ t, Steps fc cs s t ∧ Ret fc t r

namespace Steps
variable {fc : FnCode} {cs : List (BitVec 64)}

theorem single {s t : St} (h : Step fc cs s t) : Steps fc cs s t := .step h (.refl t)

theorem trans {s t u : St} (h1 : Steps fc cs s t) (h2 : Steps fc cs t u) : Steps fc cs s u := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem tail {s t u : St} (h1 : Steps fc cs s t) (h2 : Step fc cs t u) : Steps fc cs s u :=
  h1.trans (single h2)

end Steps

theorem Returns.of_steps {fc : FnCode} {cs : List (BitVec 64)} {s t : St} {r : BitVec 64}
    (h : Steps fc cs s t) (hr : Returns fc cs t r) : Returns fc cs s r :=
  let ⟨u, h1, h2⟩ := hr; ⟨u, h.trans h1, h2⟩

theorem Truthy.true_ : Truthy vTrue true := ⟨fun _ => rfl, fun h => by
  rcases h with h | h | h <;> exact absurd h (by decide), fun h => absurd h (by unfold IsInt; decide)⟩

theorem Truthy.false_ : Truthy vFalse false := ⟨fun h => absurd h (by decide), fun _ => rfl,
  fun h => absurd h (by unfold IsInt; decide)⟩

/-- A value that is neither a boolean, `null`, `undefined` nor an int32 may have either
truthiness. -/
theorem Truthy.other {v : BitVec 64} (b : Bool) (h1 : v ≠ vTrue) (h2 : v ≠ vFalse) (h3 : v ≠ vNull)
    (h4 : v ≠ vUndef) (h5 : ¬ IsInt v) : Truthy v b :=
  ⟨fun h => absurd h h1, fun h => by rcases h with h | h | h <;> contradiction,
    fun h => absurd h h5⟩

end SafeJIT.Sep.Bc
