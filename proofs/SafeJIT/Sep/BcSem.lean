import SafeJIT.Sep.Bytecode

/-!
# A reference semantics of the bytecode

`Bc.Step fc cs` is one step of a function with code `fc` and constants `cs` on its frame: the pc,
the locals and the operand stack (`Bc.St`). It is exact about everything the frame determines:
which instruction runs next, the values moved between the constants, the locals and the operand
stack, and the values left untouched. The values that the runtime computes (arithmetic, property
and element reads, calls, globals) are unconstrained: this semantics does not model the heap, and
floating point is opaque in the ISA model, so neither the interpreter nor the JIT can be shown to
compute any particular one of them, except that comparisons and `NOT` give booleans (`Bc.BinRes`,
`Bc.UnRes`). Only the truthiness of booleans is fixed (`Bc.Truthy`): the
JIT tests the truthiness of values that its type state calls int32s by their low 32 bits, and that
type state is not (yet) proved to be sound for int32s, so it is only known to agree with
`rt_truthy` on booleans.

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

/-- `b` is the truthiness of `v` as far as it is fixed here: `true` and `false`. Any other value
may be truthy or not. -/
def Truthy (v : BitVec 64) (b : Bool) : Prop :=
  (v = vTrue → b = true) ∧ (v = vFalse → b = false)

/-- A boolean. -/
def IsBool (v : BitVec 64) : Prop := v = vTrue ∨ v = vFalse

/-- What is fixed about the result `r` of the binary operator `op` on `a` and `b`: the comparisons
(`LT` … `SNE`) give a boolean. -/
def BinRes (op : Nat) (_a _b r : BitVec 64) : Prop := 19 ≤ op → IsBool r

/-- What is fixed about the result `r` of the unary operator `op` on `a`: `NOT` gives a boolean. -/
def UnRes (op : Nat) (_a r : BitVec 64) : Prop := op = 28 → IsBool r

/-- The value `w` that `CONST` pushes for the constant `c`: `c` itself, or for an int32 the
canonical boxing of its low 32 bits (the JIT reboxes int32 constants, so constants whose bits
32 to 47 are not zero, which the compiler never makes, become canonical). -/
def ConstVal (c w : BitVec 64) : Prop :=
  w = c ∨ (IsInt c ∧ w = (c &&& 0xFFFFFFFF#64) ||| 0xFFF9000000000000#64)

/-- One instruction (see `run` in `src/interp.c`). `RETURN` has no step (see `Ret`). -/
inductive Step (fc : FnCode) (cs : List (BitVec 64)) : St → St → Prop
  | const {pc : Nat} {ls st : List (BitVec 64)} {w : BitVec 64} :
      fc.byte pc = Op.CONST → ConstVal (cs.getD (fc.u16 (pc + 1)) 0) w →
      Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [w]⟩
  | pop {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.POP → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 1, ls, st⟩
  | dup {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.DUP → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 1, ls, st ++ [v, v]⟩
  | dup2 {pc : Nat} {ls st : List (BitVec 64)} {u v : BitVec 64} :
      fc.byte pc = Op.DUP2 → Step fc cs ⟨pc, ls, st ++ [u, v]⟩ ⟨pc + 1, ls, st ++ [u, v, u, v]⟩
  | getLocal {pc : Nat} {ls st : List (BitVec 64)} :
      fc.byte pc = Op.GET_LOCAL → fc.u16 (pc + 1) < ls.length →
      Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [ls.getD (fc.u16 (pc + 1)) 0]⟩
  | setLocal {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.SET_LOCAL → fc.u16 (pc + 1) < ls.length →
      Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 3, ls.set (fc.u16 (pc + 1)) v, st⟩
  | getGlobal {pc : Nat} {ls st : List (BitVec 64)} (r : BitVec 64) :
      fc.byte pc = Op.GET_GLOBAL → Step fc cs ⟨pc, ls, st⟩ ⟨pc + 3, ls, st ++ [r]⟩
  | setGlobal {pc : Nat} {ls st : List (BitVec 64)} {v : BitVec 64} :
      fc.byte pc = Op.SET_GLOBAL → Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 3, ls, st⟩
  | binop {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64} (r : BitVec 64) :
      Op.ADD ≤ fc.byte pc → fc.byte pc ≤ Op.SNE → BinRes (fc.byte pc) a b r →
      Step fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨pc + 1, ls, st ++ [r]⟩
  | unop {pc : Nat} {ls st : List (BitVec 64)} {a : BitVec 64} (r : BitVec 64) :
      Op.NEG ≤ fc.byte pc → fc.byte pc ≤ Op.DEC → UnRes (fc.byte pc) a r →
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

theorem drop_one {α} {l : List α} {n : Nat} {v : α} (h : l.length = n + 1) (hv : l[n]? = some v) :
    l.drop n = [v] := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_drop]
  rcases j with _ | j
  · simpa using hv
  · simp only [List.getElem?_cons_succ, List.getElem?_nil]; exact List.getElem?_eq_none (by omega)
theorem drop_two {α} {l : List α} {n : Nat} {a b : α} (h : l.length = n + 2) (ha : l[n]? = some a)
    (hb : l[n + 1]? = some b) : l.drop n = [a, b] := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_drop]
  rcases j with _ | _ | j
  · simpa using ha
  · simpa using hb
  · simp only [List.getElem?_cons_succ, List.getElem?_nil]; exact List.getElem?_eq_none (by omega)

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

theorem Truthy.true_ : Truthy vTrue true := ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

theorem Truthy.false_ : Truthy vFalse false := ⟨fun h => absurd h (by decide), fun _ => rfl⟩

theorem Truthy.other {v : BitVec 64} (b : Bool) (h1 : v ≠ vTrue) (h2 : v ≠ vFalse) : Truthy v b :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

theorem isBool_ite (b : Bool) : IsBool (if b then vTrue else vFalse) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A boolean with truthiness `b`. -/
theorem truthy_of (b : Bool) : Truthy (if b then vTrue else vFalse) b := by
  cases b
  · exact Truthy.false_
  · exact Truthy.true_
/-- A comparison followed by a conditional jump, for a comparison result that sends the jump
either way. -/
theorem fused_steps {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : Op.ADD ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE) (bb : Bool) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩
      ⟨if bb = decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE) then fc.u16 (pc + 2) else pc + 4, ls, st⟩ :=
  .step (.binop (if bb then vTrue else vFalse) h1 h2 (fun _ => isBool_ite bb)) (.single (.jmpIf (pc := pc + 1) bb hj (truthy_of bb)))
theorem fused_fall {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : Op.ADD ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨pc + 4, ls, st⟩ := by
  have := fused_steps (cs := cs) (ls := ls) (st := st) (a := a) (b := b) h1 h2 hj
    (!decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE))
  rwa [if_neg (by cases decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE) <;> decide)] at this
theorem fused_jump {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : Op.ADD ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨fc.u16 (pc + 2), ls, st⟩ := by
  have := fused_steps (cs := cs) (ls := ls) (st := st) (a := a) (b := b) h1 h2 hj
    (decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE))
  rwa [if_pos rfl] at this
theorem cj_fall {fc : FnCode} {cs : List (BitVec 64)} {pc c : Nat} {ls st : List (BitVec 64)} {v : BitVec 64}
    (hop : fc.byte pc = c) (hc : c = Op.JMP_IF_FALSE ∨ c = Op.JMP_IF_TRUE)
    (ht : Truthy v (!decide (c = Op.JMP_IF_TRUE))) : Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨pc + 3, ls, st⟩ := by
  have := Step.jmpIf (fc := fc) (cs := cs) (pc := pc) (ls := ls) (st := st) _ (by rw [hop]; exact hc) ht
  rwa [hop, if_neg (by cases decide (c = Op.JMP_IF_TRUE) <;> decide)] at this
theorem cj_jump {fc : FnCode} {cs : List (BitVec 64)} {pc c : Nat} {ls st : List (BitVec 64)} {v : BitVec 64}
    (hop : fc.byte pc = c) (hc : c = Op.JMP_IF_FALSE ∨ c = Op.JMP_IF_TRUE)
    (ht : Truthy v (decide (c = Op.JMP_IF_TRUE))) : Step fc cs ⟨pc, ls, st ++ [v]⟩ ⟨fc.u16 (pc + 1), ls, st⟩ := by
  have := Step.jmpIf (fc := fc) (cs := cs) (pc := pc) (ls := ls) (st := st) _ (by rw [hop]; exact hc) ht
  rwa [hop, if_pos rfl] at this

end SafeJIT.Sep.Bc
