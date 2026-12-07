import SafeJIT.Sep.Bytecode

/-!
# The compiler's emitter, abstractly

A pure model of the bytecode buffer of a function being compiled (`FnState` in
`src/compiler.c`): the code, the recorded depths and jump-target flags, the static stack
depth, the peephole bookkeeping, and the operations the compiler performs on them. The
invariant `Inv` is preserved by every operation the compiler performs, and at
`finish_function` it yields the well-formedness the interpreter and the JIT rely on
(`CodeWF`, `WalkWF`, `TgtWF`). Forward jumps whose target is not yet known are tracked
by a ghost list of open operand positions with the depth their target must have.
-/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Sep

namespace Op
def TONUM := 30
def INC := 31
end Op

/-- The jump opcodes. -/
def IsJmp (op : Nat) : Prop := op = Op.JMP ∨ op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE

instance (op : Nat) : Decidable (IsJmp op) := by unfold IsJmp; infer_instance

/-- The emitter state of a function being compiled. -/
structure Em where
  code : List (BitVec 8)
  depth : List (BitVec 16)
  tgt : List (BitVec 8)
  sp : Nat
  maxSp : Nat
  pt : Bool
  barrier : Nat
  lastOp : Int
  prevOp : Int
  nconsts : Nat
  nlocals : Nat
  nics : Nat

namespace Em
variable (e : Em)

def len : Nat := e.code.length

/-- The function's code as the interpreter sees it. -/
def fc : FnCode := ⟨e.code, e.depth, e.nlocals, e.nconsts, e.maxSp + 1⟩

def byte (i : Nat) : Nat := (e.code.getD i 0).toNat

/-- The recorded depth at `q`. -/
def dep (q : Nat) : Int := (e.depth.getD q 0).toInt

/-- The depth at `q`, where the end of the code has the current depth: the next instruction
will be emitted there. -/
def dA (q : Nat) : Int := if q < e.len then e.dep q else if q = e.len then e.sp else -1

/-- A label at `t` with depth `d`: jumps may target it. -/
def JT0 (t d : Nat) : Prop := e.dA t = d ∧ t ≤ e.barrier

/-- A jump target `t` with depth `d`, marked as such in `tgt` (or pending if it is the next
instruction). -/
def JT (t d : Nat) : Prop :=
  e.JT0 t d ∧ (t < e.len → e.tgt.getD t 0 ≠ 0) ∧ (t = e.len → e.pt = true)

/-- The jump at `pc` with depth `d` after it is open (in `opn`) or targets a jump target. -/
def JC (opn : List (Nat × Nat)) (pc d : Nat) : Prop :=
  if pc + 1 ∈ opn.map Prod.fst then (pc + 1, d) ∈ opn else e.JT (e.fc.u16 (pc + 1)) d

/-- The well-formedness of the instruction at `pc`, entered with depth `d`, in the code
emitted so far (cf. `FnCode.InstWF`). -/
def IW (opn : List (Nat × Nat)) (pc d : Nat) : Prop :=
  let m := e.fc
  let op := m.byte pc
  let pops := (m.effect pc).1
  let d' := d - pops + (m.effect pc).2
  op < Op.COUNT ∧ pc + opSize op ≤ e.len ∧ pops ≤ d ∧ d ≤ e.maxSp ∧ d' ≤ e.maxSp ∧
  (∀ j < opArgBytes op, e.dA (pc + 1 + j) = -1) ∧
  (op = Op.CONST → m.u16 (pc + 1) < e.nconsts) ∧
  (op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → m.u16 (pc + 1) < e.nlocals) ∧
  (op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → m.u16 (pc + 1) < 4096) ∧
  (IsJmp op → e.JC opn pc d') ∧
  (op ≠ Op.JMP ∧ op ≠ Op.RETURN → e.dA (pc + opSize op) = d') ∧
  0 ≤ e.dA (pc + opSize op) ∧
  (op = Op.GET_PROP ∨ op = Op.SET_PROP → m.u16 (pc + 1) < e.nics)

/-- The invariant of the emitter state, with the open forward jumps `opn`: pairs of the
operand position of a jump whose target is not known yet and the depth after the jump. -/
def Inv (opn : List (Nat × Nat)) : Prop :=
  e.depth.length = e.len ∧ e.tgt.length = e.len ∧ e.len ≤ 65535 ∧
  e.sp ≤ e.maxSp ∧ e.maxSp ≤ 30000 ∧ e.dA 0 = 0 ∧
  e.barrier ≤ e.len ∧ (e.pt = true → e.barrier = e.len) ∧
  (∀ pc < e.len, 0 ≤ e.dep pc → e.IW opn pc (e.dep pc).toNat) ∧
  ((e.lastOp = -1 ∧ e.len = 0) ∨
    ∃ l : Nat, e.lastOp = l ∧ l < e.len ∧ 0 ≤ e.dep l ∧ l + opSize (e.byte l) = e.len) ∧
  (e.prevOp = -1 ∨
    ∃ p : Nat, e.prevOp = p ∧ p < e.len ∧ 0 ≤ e.dep p ∧ p + opSize (e.byte p) = e.lastOp) ∧
  (opn.map Prod.fst).Nodup ∧
  (∀ a d, (a, d) ∈ opn → ∃ pc, a = pc + 1 ∧ pc < e.len ∧ 0 ≤ e.dep pc ∧ IsJmp (e.byte pc))

/-- The first peephole of `emit_pop` applies only to real instructions. -/
def PopSafe : Prop := ∀ l : Nat, e.lastOp = l → 3 ≤ l → e.barrier ≤ l - 3 →
  (e.byte l = Op.SET_LOCAL ∨ e.byte l = Op.SET_GLOBAL) → e.byte (l - 3) = Op.TONUM →
  e.byte (l - 2) = Op.DUP → (e.byte (l - 1) = Op.INC ∨ e.byte (l - 1) = Op.DEC) →
  0 ≤ e.dep (l - 3) ∧ 0 ≤ e.dep (l - 2) ∧ 0 ≤ e.dep (l - 1)

/-! ## The operations -/

/-- `emit_byte(c, b)` -/
def emitByte (b : BitVec 8) : Em :=
  { e with
    code := e.code ++ [b]
    depth := e.depth ++ [-1]
    tgt := e.tgt ++ [0] }

/-- `emit_op_effect(c, op, pops, pushes)` (when it does not fail) -/
def emitOpEffect (op pops pushes : Nat) : Em :=
  { e with
    code := e.code ++ [BitVec.ofNat 8 op]
    depth := e.depth ++ [BitVec.ofNat 16 e.sp]
    tgt := e.tgt ++ [if e.pt then 1 else 0]
    prevOp := e.lastOp
    lastOp := e.len
    pt := false
    sp := e.sp - pops + pushes
    maxSp := max e.maxSp (e.sp - pops + pushes) }

/-- An instruction: `emit_op_effect` followed by its operand bytes. -/
def emitIns (op pops pushes : Nat) (args : List (BitVec 8)) : Em :=
  args.foldl emitByte (e.emitOpEffect op pops pushes)

/-- The little-endian bytes of a `u16` operand. -/
def u16b (a : Nat) : List (BitVec 8) := [BitVec.ofNat 8 a, BitVec.ofNat 8 (a / 256)]

/-- `label(c)` -/
def label : Em := { e with
    barrier := e.len }

/-- `patch_jump(c, at)`: the jump operand at `a` targets the next instruction. -/
def patch (a : Nat) : Em :=
  { e with
    code := (e.code.set a (BitVec.ofNat 8 e.len)).set (a + 1) (BitVec.ofNat 8 (e.len / 256))
    barrier := e.len
    pt := true }

/-- `emit_jump_back(c, t)` -/
def jumpBack (t : Nat) : Em :=
  let e1 := e.emitIns Op.JMP 0 0 (u16b t)
  { e1 with
    tgt := e1.tgt.set t 1 }

/-- `c->fs->sp = s` -/
def setSp (s : Nat) : Em := { e with
    sp := s }

/-- The first peephole of `emit_pop` at `l = last_op`: `TONUM DUP INC SET x` → `INC SET x`. -/
def peep1 (l : Nat) : Em :=
  { e with
    code := e.code.take (l - 3) ++ [e.code.getD (l - 1) 0] ++ e.code.drop l
    depth := e.depth.take (l - 2) ++ [e.depth.getD (l - 3) 0, -1, -1]
    tgt := e.tgt.take (l + 1)
    sp := e.sp - 1
    lastOp := (l : Int) - 2
    prevOp := -1 }

/-- The second peephole of `emit_pop` at `p = prev_op`: `DUP SET x` → `SET x`. -/
def peep2 (p : Nat) : Em :=
  { e with
    code := e.code.take p ++ e.code.drop (p + 1)
    depth := e.depth.take (p + 1) ++ [-1, -1]
    tgt := e.tgt.take (p + 3)
    sp := e.sp - 1
    lastOp := p
    prevOp := -1 }

def IsSet (op : Nat) : Prop := op = Op.SET_LOCAL ∨ op = Op.SET_GLOBAL

instance (op : Nat) : Decidable (IsSet op) := by unfold IsSet; infer_instance

/-- Whether the first peephole of `emit_pop` applies. -/
def P1 : Prop := ∃ l : Nat, e.lastOp = l ∧ 3 ≤ l ∧ e.barrier ≤ l - 3 ∧ IsSet (e.byte l) ∧
  e.byte (l - 3) = Op.TONUM ∧ e.byte (l - 2) = Op.DUP ∧ (e.byte (l - 1) = Op.INC ∨ e.byte (l - 1) = Op.DEC)

/-- Whether the second peephole of `emit_pop` applies. -/
def P2 : Prop := ∃ p : Nat, e.prevOp = p ∧ e.lastOp = p + 1 ∧ e.byte p = Op.DUP ∧ e.barrier ≤ p ∧
  IsSet (e.byte (p + 1))

open Classical in
/-- `emit_pop(c)` -/
noncomputable def emitPop : Em :=
  if e.P1 then e.peep1 e.lastOp.toNat
  else if e.P2 then e.peep2 e.prevOp.toNat
  else e.emitIns Op.POP 1 0 []

/-- How the state evolves: labels and jump targets stay so, with the same depth. -/
def Ext (e' : Em) : Prop :=
  e.barrier ≤ e'.barrier ∧ (∀ t d, e.JT0 t d → e'.JT0 t d) ∧ (∀ t d, e.JT t d → e'.JT t d) ∧
  e.nconsts ≤ e'.nconsts ∧ e.nlocals ≤ e'.nlocals ∧ e.maxSp ≤ e'.maxSp

theorem Ext.refl : e.Ext e := ⟨Nat.le_refl _, fun _ _ h => h, fun _ _ h => h, Nat.le_refl _,
  Nat.le_refl _, Nat.le_refl _⟩

theorem Ext.trans {e e' e'' : Em} (h1 : e.Ext e') (h2 : e'.Ext e'') : e.Ext e'' :=
  ⟨Nat.le_trans h1.1 h2.1, fun t d h => h2.2.1 t d (h1.2.1 t d h),
    fun t d h => h2.2.2.1 t d (h1.2.2.1 t d h), Nat.le_trans h1.2.2.2.1 h2.2.2.2.1,
    Nat.le_trans h1.2.2.2.2.1 h2.2.2.2.2.1, Nat.le_trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

/-- What a sub-expression keeps of `PopSafe`: either it holds, or the stack depth did not change
and `PopSafe` carries over. Any state with more values on the stack is `PopSafe`. -/
def PS (e' : Em) : Prop := e'.PopSafe ∨ (e'.sp = e.sp ∧ (e.PopSafe → e'.PopSafe))

theorem PS.refl : e.PS e := Or.inr ⟨rfl, id⟩

theorem PS.trans {e e' e'' : Em} (h1 : e.PS e') (h2 : e'.PS e'') : e.PS e'' := by
  rcases h2 with h2 | ⟨s2, p2⟩
  · exact Or.inl h2
  rcases h1 with h1 | ⟨s1, p1⟩
  · exact Or.inl (p2 h1)
  · exact Or.inr ⟨s2.trans s1, p2 ∘ p1⟩

theorem PS.of_sp {e e' : Em} (h : e.PS e') (hs : e'.sp ≠ e.sp) : e'.PopSafe := by
  rcases h with h | ⟨h, -⟩
  · exact h
  · exact absurd h hs

theorem popSafe_nset (h : ∀ l : Nat, e.lastOp = l → ¬ IsSet (e.byte l)) : e.PopSafe :=
  fun l hl _ _ hs => absurd hs (h l hl)

theorem popSafe_bar (h : ∀ l : Nat, e.lastOp = l → l < e.barrier + 3) : e.PopSafe :=
  fun l hl _ hb => absurd hb (by have := h l hl; omega)

theorem lastOp_lt {opn : List (Nat × Nat)} (hI : e.Inv opn) (l : Nat) (hl : e.lastOp = l) : l < e.len := by
  rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨h, -⟩ | ⟨l', h, hl', -⟩
  · omega
  · omega

theorem patch_popSafe {opn : List (Nat × Nat)} (hI : e.Inv opn) (a : Nat) : (e.patch a).PopSafe :=
  popSafe_bar _ fun l hl => by
    have := e.lastOp_lt hI l hl
    show l < e.len + 3; omega

theorem label_popSafe {opn : List (Nat × Nat)} (hI : e.Inv opn) : e.label.PopSafe :=
  popSafe_bar _ fun l hl => by
    have := e.lastOp_lt hI l hl
    show l < e.len + 3; omega

theorem popSafe_nincdec (h : ∀ l : Nat, e.lastOp = l →
    ¬ (e.byte (l - 1) = Op.INC ∨ e.byte (l - 1) = Op.DEC)) : e.PopSafe :=
  fun l hl _ _ _ _ _ hi => absurd hi (h l hl)

end Em

/-! ## List and bit-vector helpers -/

namespace CompEm

theorem getD_app {α} (l l' : List α) (d : α) (n : Nat) :
    (l ++ l').getD n d = if n < l.length then l.getD n d else l'.getD (n - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_set {α} (l : List α) (d : α) (n i : Nat) (v : α) :
    (l.set i v).getD n d = if n = i ∧ n < l.length then v else l.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = n
  · subst h; by_cases h2 : i < l.length <;> simp [h2]
  · simp [h, Ne.symm h]

theorem getD_take {α} (l : List α) (d : α) (n i : Nat) :
    (l.take i).getD n d = if n < i then l.getD n d else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp

theorem getD_drop {α} (l : List α) (d : α) (n i : Nat) :
    (l.drop i).getD n d = l.getD (i + n) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_ge {α} (l : List α) (d : α) (n : Nat) (h : l.length ≤ n) : l.getD n d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_replicate {α} (k : Nat) (v d : α) (n : Nat) :
    (List.replicate k v).getD n d = if n < k then v else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem toInt16 (n : Nat) (h : n < 32768) : (BitVec.ofNat 16 n).toInt = n := by
  simp [BitVec.toInt, BitVec.toNat_ofNat]; omega

theorem toInt16_m1 : (-1 : BitVec 16).toInt = -1 := by decide

theorem toNat8 (n : Nat) (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by
  simp [BitVec.toNat_ofNat]; omega

end CompEm

open CompEm

/-! ## Congruence of the instruction decoding -/

theorem FnCode.effect_congr (m m' : FnCode) (pc pc' : Nat)
    (h : ∀ i < opSize (m.byte pc), m'.byte (pc' + i) = m.byte (pc + i)) :
    m'.effect pc' = m.effect pc := by
  have h0 := h 0 (by unfold opSize; omega)
  simp only [Nat.add_zero] at h0
  by_cases hc : m.byte pc = Op.CALL
  · have h1 := h 1 (by rw [hc]; decide)
    simp [effect, h0, h1, hc, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM]
  by_cases hn : m.byte pc = Op.NEW_ARRAY
  · have h1 := h 1 (by rw [hn]; decide)
    have h2 := h 2 (by rw [hn]; decide)
    simp [effect, u16, h0, hn, h1, h2, Nat.add_assoc, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM]
  simp only [effect, h0]
  simp only [Op.CALL, Op.NEW_ARRAY] at hc hn
  simp only [Op.CALL, Op.NEW_ARRAY, hc, hn, if_false]

theorem FnCode.u16_congr (m m' : FnCode) (pc pc' : Nat)
    (h : ∀ i < 3, m'.byte (pc' + i) = m.byte (pc + i)) : m'.u16 (pc' + 1) = m.u16 (pc + 1) := by
  simp only [u16, Nat.add_assoc, h 1 (by omega), h 2 (by omega)]

namespace Em
variable (e : Em)

theorem fc_byte (i : Nat) : e.fc.byte i = e.byte i := rfl
theorem fc_len : e.fc.len = e.len := rfl

theorem IW_transfer {e e' : Em} {opn opn' : List (Nat × Nat)} {pc d : Nat} (h : e.IW opn pc d)
    (hb : e'.byte pc = e.byte pc) (heff : e'.fc.effect pc = e.fc.effect pc)
    (hu : opArgBytes (e.byte pc) = 2 → ¬ IsJmp (e.byte pc) → e'.fc.u16 (pc + 1) = e.fc.u16 (pc + 1))
    (hlen : pc + opSize (e.byte pc) ≤ e'.len)
    (hdA : ∀ q, pc < q → q ≤ pc + opSize (e.byte pc) → e'.dA q = e.dA q)
    (hmax : e.maxSp ≤ e'.maxSp) (hnc : e.nconsts ≤ e'.nconsts) (hnl : e.nlocals ≤ e'.nlocals)
    (hj : IsJmp (e.byte pc) → ∀ d', e.JC opn pc d' → e'.JC opn' pc d')
    (hni : e.nics ≤ e'.nics := by first | exact Nat.le_refl _ | omega | simp_all) :
    e'.IW opn' pc d := by
  simp only [IW, fc_byte] at h ⊢
  rw [hb, heff]
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hnj : ∀ {o}, (o = Op.CONST ∨ o = Op.GET_LOCAL ∨ o = Op.SET_LOCAL ∨ o = Op.GET_GLOBAL ∨
      o = Op.SET_GLOBAL ∨ o = Op.GET_PROP ∨ o = Op.SET_PROP) → opArgBytes o = 2 ∧ ¬ IsJmp o := by
    intro o ho; simp only [IsJmp, opArgBytes, Op.CONST, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL,
      Op.SET_GLOBAL, Op.GET_PROP, Op.SET_PROP, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at ho ⊢
    refine ⟨?_, by omega⟩; rw [if_pos (by omega)]
  refine ⟨h1, hlen, h3, by omega, by omega, fun j hj => ?_, fun hc => ?_, fun hc => ?_,
    fun hc => ?_, fun hjm => hj hjm _ (h10 hjm), fun hc => ?_, ?_, fun hc => ?_⟩
  · rw [hdA _ (by omega) (by unfold opSize; omega)]; exact h6 j hj
  · rw [hu (hnj (.inl hc)).1 (hnj (.inl hc)).2]; exact Nat.lt_of_lt_of_le (h7 hc) hnc
  · rw [hu (hnj (by omega)).1 (hnj (by omega)).2]; exact Nat.lt_of_lt_of_le (h8 hc) hnl
  · rw [hu (hnj (by omega)).1 (hnj (by omega)).2]; exact h9 hc
  · rw [hdA _ (by unfold opSize; omega) (Nat.le_refl _)]; exact h11 hc
  · rw [hdA _ (by unfold opSize; omega) (Nat.le_refl _)]; exact h12
  · rw [hu (hnj (by omega)).1 (hnj (by omega)).2]; exact Nat.lt_of_lt_of_le (h13 hc) hni

theorem foldl_emitByte (s : Em) (args : List (BitVec 8)) :
    args.foldl emitByte s = { s with
      code := s.code ++ args
      depth := s.depth ++ List.replicate args.length (-1)
      tgt := s.tgt ++ List.replicate args.length 0 } := by
  induction args generalizing s with
  | nil => simp
  | cons b args ih =>
    simp only [List.foldl_cons, ih, emitByte, List.append_assoc, List.length_cons,
      List.replicate_succ, List.singleton_append]

theorem emitIns_eq (op pops pushes : Nat) (args : List (BitVec 8)) :
    e.emitIns op pops pushes args = { e with
      code := e.code ++ (BitVec.ofNat 8 op :: args)
      depth := e.depth ++ (BitVec.ofNat 16 e.sp :: List.replicate args.length (-1))
      tgt := e.tgt ++ ((if e.pt then 1 else 0) :: List.replicate args.length 0)
      prevOp := e.lastOp
      lastOp := e.len
      pt := false
      sp := e.sp - pops + pushes
      maxSp := max e.maxSp (e.sp - pops + pushes) } := by
  simp only [emitIns, foldl_emitByte, emitOpEffect, List.append_assoc, List.singleton_append]

/-- The `u16` operand in operand bytes `args`. -/
def u16l (args : List (BitVec 8)) : Nat := (args.getD 0 0).toNat + 256 * (args.getD 1 0).toNat

section emitIns
variable {op pops pushes : Nat} {args : List (BitVec 8)}

theorem eI_len : (e.emitIns op pops pushes args).len = e.len + 1 + args.length := by
  simp [emitIns_eq, len]; omega

theorem eI_code (i : Nat) : (e.emitIns op pops pushes args).code.getD i 0 =
    if i < e.len then e.code.getD i 0 else if i = e.len then BitVec.ofNat 8 op
    else args.getD (i - e.len - 1) 0 := by
  simp only [emitIns_eq, getD_app, len]
  by_cases h1 : i < e.code.length
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    by_cases h2 : i = e.code.length
    · subst_vars; simp
    · simp only [h2, if_false]
      obtain ⟨k, hk⟩ : ∃ k, i - e.code.length = k + 1 := ⟨i - e.code.length - 1, by omega⟩
      rw [hk]; simp only [List.getD_cons_succ]; congr 1

theorem eI_byte (hop : op < 256) (i : Nat) : (e.emitIns op pops pushes args).byte i =
    if i < e.len then e.byte i else if i = e.len then op
    else (args.getD (i - e.len - 1) 0).toNat := by
  simp only [byte, eI_code]
  split
  · rfl
  · split
    · exact toNat8 _ hop
    · rfl

theorem eI_dep (hd : e.depth.length = e.len) (hs : e.sp < 32768) (i : Nat) :
    (e.emitIns op pops pushes args).dep i =
    if i < e.len then e.dep i else if i = e.len then (e.sp : Int)
    else if i < e.len + 1 + args.length then -1 else 0 := by
  simp only [dep, emitIns_eq, getD_app, hd]
  split
  · rfl
  · split
    · subst_vars; simp [toInt16 _ hs]
    · rename_i h1 h2
      obtain ⟨k, hk⟩ : ∃ k, i - e.len = k + 1 := ⟨i - e.len - 1, by omega⟩
      rw [hk]; simp only [List.getD_cons_succ, getD_replicate]
      split
      · rw [if_pos (by omega)]; exact toInt16_m1
      · rw [if_neg (by omega)]; rfl

theorem eI_dA (hd : e.depth.length = e.len) (hs : e.sp < 32768) (q : Nat) :
    (e.emitIns op pops pushes args).dA q =
    if q ≤ e.len then e.dA q else if q < e.len + 1 + args.length then -1
    else if q = e.len + 1 + args.length then ((e.sp - pops + pushes : Nat) : Int) else -1 := by
  have hl := e.eI_len (op := op) (pops := pops) (pushes := pushes) (args := args)
  simp only [dA, hl, eI_dep e hd hs]
  by_cases h1 : q < e.len
  · simp [h1, show q < e.len + 1 + args.length by omega, show q ≤ e.len by omega]
  by_cases h2 : q = e.len
  · subst h2; simp; omega
  rw [if_neg (show ¬ q ≤ e.len by omega)]
  by_cases h3 : q < e.len + 1 + args.length
  · simp [h1, h2, h3]
  · simp only [h3, if_false]
    by_cases h4 : q = e.len + 1 + args.length
    · simp [h4, emitIns_eq]
    · simp [h4]

theorem eI_tgt (hd : e.tgt.length = e.len) (q : Nat) :
    (e.emitIns op pops pushes args).tgt.getD q 0 =
    if q < e.len then e.tgt.getD q 0 else if q = e.len then (if e.pt then 1 else 0) else 0 := by
  simp only [emitIns_eq, getD_app, hd]
  by_cases h1 : q < e.len
  · simp [h1]
  by_cases h2 : q = e.len
  · subst h2; simp
  obtain ⟨k, hk⟩ : ∃ k, q - e.len = k + 1 := ⟨q - e.len - 1, by omega⟩
  simp only [h1, h2, if_false, hk, List.getD_cons_succ, getD_replicate]; split <;> rfl

theorem eI_popSafe (hop : op < 256) (hs : ¬ IsSet op) : (e.emitIns op pops pushes args).PopSafe := by
  apply popSafe_nset
  intro l hl
  have : l = e.len := by simp [emitIns_eq] at hl; omega
  subst this
  rw [eI_byte _ hop, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact hs

theorem eI_popSafe' (hop : op < 256) (hd : ¬ (e.byte (e.len - 1) = Op.INC ∨ e.byte (e.len - 1) = Op.DEC)) :
    (e.emitIns op pops pushes args).PopSafe := by
  intro l hl h3 _ _ _ _ hi
  have : l = e.len := by simp [emitIns_eq] at hl; omega
  subst this
  rw [eI_byte _ hop, if_pos (by omega)] at hi; exact absurd hi hd

end emitIns

theorem opSize_le (op : Nat) : opSize op ≤ 3 := by
  unfold opSize opArgBytes; split <;> (try split) <;> omega

/-- Discharges the inline-cache side condition for an instruction that is not a property access. -/
macro "nprop" : tactic => `(tactic| first
  | (intro h; simp only [Op.GET_PROP, Op.SET_PROP] at h; omega)
  | (intro h; exact absurd h (by decide))
  | (intro h; simp_all [Op.GET_PROP, Op.SET_PROP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.GET_LOCAL, Op.GET_GLOBAL]))

theorem eI_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {op pops pushes : Nat}
    {args : List (BitVec 8)} (tg : List (BitVec 8)) (nw : Bool)
    (hop : op < Op.COUNT) (hargs : args.length = opArgBytes op)
    (heff : (FnCode.mk (BitVec.ofNat 8 op :: args) [] 0 0 0).effect 0 = (pops, pushes))
    (hpops : pops ≤ e.sp) (hsp : e.sp - pops + pushes ≤ 30000)
    (hlen : e.len + opSize op ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics)
    (htl : tg.length = e.len + opSize op)
    (htg : ∀ q, (e.emitIns op pops pushes args).tgt.getD q 0 ≠ 0 → tg.getD q 0 ≠ 0)
    (hnw : nw = true → IsJmp op)
    (hjc : IsJmp op → { e.emitIns op pops pushes args with tgt := tg }.JC
      (if nw then (e.len + 1, e.sp - pops + pushes) :: opn else opn) e.len (e.sp - pops + pushes)) :
    { e.emitIns op pops pushes args with tgt := tg }.Inv
      (if nw then (e.len + 1, e.sp - pops + pushes) :: opn else opn) ∧
    e.Ext { e.emitIns op pops pushes args with tgt := tg } := by
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  have hop' : op < 256 := by unfold Op.COUNT at hop; omega
  have hs : e.sp < 32768 := by omega
  have hsz : opSize op = 1 + args.length := by unfold opSize; omega
  generalize hE : ({ e.emitIns op pops pushes args with tgt := tg } : Em) = e' at hjc ⊢
  have hlen' : e'.len = e.len + 1 + args.length := by rw [← hE]; exact e.eI_len
  have hbyte : ∀ i, e'.byte i = if i < e.len then e.byte i else if i = e.len then op
      else (args.getD (i - e.len - 1) 0).toNat := by
    intro i; rw [← hE]; exact e.eI_byte hop' i
  have hdA : ∀ q, e'.dA q = if q ≤ e.len then e.dA q else if q < e.len + 1 + args.length then -1
      else if q = e.len + 1 + args.length then ((e.sp - pops + pushes : Nat) : Int) else -1 := by
    intro q; rw [← hE]; exact e.eI_dA hdl hs q
  have hdep : ∀ i, e'.dep i = if i < e.len then e.dep i else if i = e.len then (e.sp : Int)
      else if i < e.len + 1 + args.length then -1 else 0 := by
    intro i; rw [← hE]; exact e.eI_dep hdl hs i
  have htg' : ∀ q, e.tgt.getD q 0 ≠ 0 → q < e.len → e'.tgt.getD q 0 ≠ 0 := by
    intro q h hq; rw [← hE]; apply htg; rw [eI_tgt e htl0, if_pos hq]; exact h
  have hfld : e'.barrier = e.barrier ∧ e'.sp = e.sp - pops + pushes ∧
      e'.maxSp = max e.maxSp (e.sp - pops + pushes) ∧ e'.pt = false ∧ e'.lastOp = e.len ∧
      e'.prevOp = e.lastOp ∧ e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics ∧
      e'.depth.length = e'.len ∧ e'.tgt.length = e'.len := by
    rw [← hE]; simp [emitIns_eq, len, hdl.symm]; refine ⟨hdl, ?_⟩; rw [htl, hsz]; simp only [len]; omega
  obtain ⟨hb', hsp', hm', hpt', hlo', hpo', hnc', hnl', hni', hdl', htl'⟩ := hfld
  -- jump targets survive
  have hext : e.Ext e' := by
    refine ⟨by omega, fun t d ⟨h1, h2⟩ => ⟨?_, by omega⟩, fun t d ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨?_, by omega⟩, ?_, ?_⟩,
      by omega, by omega, by omega⟩
    · rw [hdA, if_pos (by omega)]; exact h1
    · rw [hdA, if_pos (by omega)]; exact h1
    · intro ht
      by_cases ht' : t < e.len
      · exact htg' t (h3 ht') ht'
      · have : t = e.len := by omega
        subst this
        rw [← hE]; apply htg; rw [eI_tgt e htl0, if_neg (by omega), if_pos rfl, h4 rfl]; decide
    · intro ht; omega
  refine ⟨⟨hdl', htl', by omega, by omega, by omega, ?_, by omega, by simp [hpt'], ?_, ?_, ?_, ?_, ?_⟩, hext⟩
  · rw [hdA, if_pos (by omega)]; exact hd0
  · -- every instruction
    intro pc hpc hd
    rw [hdep] at hd ⊢
    by_cases h1 : pc < e.len
    · rw [if_pos h1] at hd ⊢
      have hiw := hiw pc h1 hd
      have hsz' : pc + opSize (e.byte pc) ≤ e.len := hiw.2.1
      have hbe : ∀ i < opSize (e.byte pc), e'.fc.byte (pc + i) = e.fc.byte (pc + i) := by
        intro i hi; simp only [fc_byte]; rw [hbyte, if_pos (by omega)]
      have hu3 : opArgBytes (e.byte pc) = 2 → e'.fc.u16 (pc + 1) = e.fc.u16 (pc + 1) := by
        intro h2; apply FnCode.u16_congr; intro i hi; apply hbe; unfold opSize; omega
      refine IW_transfer hiw (by have := hbe 0 (by unfold opSize; omega); rwa [Nat.add_zero] at this)
        (FnCode.effect_congr _ _ _ _ hbe) (fun h _ => hu3 h) (by omega)
        (fun q _ hq => by rw [hdA, if_pos (by omega)]) (by omega) (by omega) (by omega) ?_ (by omega)
      intro hj d' hjc0
      have h2 : opArgBytes (e.byte pc) = 2 := by
        simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at hj
        simp only [opArgBytes]; rw [if_pos (by omega)]
      unfold JC at hjc0 ⊢
      rw [hu3 h2]
      have hmem : (pc + 1 ∈ (if nw then (e.len + 1, e.sp - pops + pushes) :: opn else opn).map
          Prod.fst) ↔ pc + 1 ∈ opn.map Prod.fst := by
        split <;> simp; omega
      by_cases hk : pc + 1 ∈ opn.map Prod.fst
      · rw [if_pos hk] at hjc0; rw [if_pos (hmem.2 hk)]; split <;> simp [hjc0]
      · rw [if_neg hk] at hjc0; rw [if_neg (fun h => hk (hmem.1 h))]; exact hext.2.2.1 _ _ hjc0
    by_cases h2 : pc = e.len
    · subst h2
      simp only [Nat.lt_irrefl, if_false, if_true] at hd ⊢
      have hbL : e'.byte e.len = op := by rw [hbyte]; simp
      have hbe : ∀ i < opSize (FnCode.mk (BitVec.ofNat 8 op :: args) [] 0 0 0 |>.byte 0),
          e'.fc.byte (e.len + i) = (FnCode.mk (BitVec.ofNat 8 op :: args) [] 0 0 0).byte (0 + i) := by
        intro i hi
        rw [show e'.fc.byte (e.len + i) = e'.byte (e.len + i) from rfl, hbyte]
        simp only [FnCode.byte, List.getD_cons_zero, toNat8 _ hop', Nat.zero_add] at hi ⊢
        rcases i with _ | i
        · simp [toNat8 _ hop']
        · simp [show ¬ e.len + (i + 1) < e.len by omega, show e.len + (i + 1) ≠ e.len by omega]
      have heff' := FnCode.effect_congr _ _ _ _ hbe
      rw [heff] at heff'
      have hu : e'.fc.u16 (e.len + 1) = u16l args := by
        simp only [FnCode.u16, fc_byte, hbyte, u16l]
        simp [show e.len + 1 + 1 - e.len - 1 = 1 by omega, show ¬ e.len + 1 < e.len by omega,
          show ¬ e.len + 1 + 1 < e.len by omega, show e.len + 1 + 1 ≠ e.len by omega,
          show e.len + 1 ≠ e.len by omega]
      simp only [IW, fc_byte, hbL, heff', hu, Int.toNat_natCast, Nat.sub_add_cancel] at ⊢
      refine ⟨hop, by omega, hpops, by omega, by omega, fun j hj => ?_, fun h => hnc' ▸ hc h,
        fun h => hnl' ▸ hl h, hg, hjc, ?_, ?_, fun h => hni' ▸ hp h⟩
      · rw [hdA, if_neg (by omega), if_pos (by omega)]
      · intro _; rw [hdA, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · rw [hdA, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h1, if_neg h2, if_pos (by omega)] at hd; omega
  · right; refine ⟨e.len, by simp [hlo'], by omega, ?_, ?_⟩
    · rw [hdep]; simp
    · rw [hbyte]; simp; omega
  · rcases hprev with h | ⟨p, hp, hp1, hp2, hp3⟩
    · rcases hlast with ⟨hl1, -⟩ | ⟨l, hl1, hl2, hl3, hl4⟩
      · left; rw [hpo', hl1]
      · right; refine ⟨l, by rw [hpo', hl1], by omega, ?_, ?_⟩
        · rw [hdep, if_pos hl2]; exact hl3
        · rw [hbyte, if_pos hl2, hlo']; omega
    · rcases hlast with ⟨hl1, -⟩ | ⟨l, hl1, hl2, hl3, hl4⟩
      · omega
      · right; refine ⟨l, by rw [hpo', hl1], by omega, ?_, ?_⟩
        · rw [hdep, if_pos hl2]; exact hl3
        · rw [hbyte, if_pos hl2, hlo']; omega
  · cases nw
    · simpa using hnd
    · simp only [if_true, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, hnd⟩
      obtain ⟨⟨a, d⟩, hm, h1⟩ := List.mem_map.1 h
      obtain ⟨pc, h2, hpc, -⟩ := hopn _ _ hm
      simp at h1; omega
  · intro a d had
    have hold : ∀ a d, (a, d) ∈ opn → ∃ pc, a = pc + 1 ∧ pc < e'.len ∧ 0 ≤ e'.dep pc ∧
        IsJmp (e'.byte pc) := by
      intro a d h
      obtain ⟨pc, rfl, hpc, h1, h2⟩ := hopn _ _ h
      exact ⟨pc, rfl, by omega, by rw [hdep, if_pos hpc]; exact h1, by rw [hbyte, if_pos hpc]; exact h2⟩
    cases nw
    · exact hold a d (by simpa using had)
    · simp only [if_true, List.mem_cons, Prod.mk.injEq] at had
      rcases had with ⟨rfl, rfl⟩ | h
      · exact ⟨e.len, rfl, by omega, by rw [hdep]; simp, by rw [hbyte]; simpa using hnw rfl⟩
      · exact hold a d h

/-- The effect of an instruction given by its opcode and operand bytes. -/
def effOf (op : Nat) (args : List (BitVec 8)) : Nat × Nat :=
  (FnCode.mk (BitVec.ofNat 8 op :: args) [] 0 0 0).effect 0

/-- Emitting an instruction other than a jump. -/
theorem emitIns_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {op pops pushes : Nat}
    {args : List (BitVec 8)} (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (pops, pushes))
    (hpops : pops ≤ e.sp) (hsp : e.sp - pops + pushes ≤ 30000)
    (hlen : e.len + opSize op ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics := by nprop) :
    (e.emitIns op pops pushes args).Inv opn ∧ e.Ext (e.emitIns op pops pushes args) := by
  have := e.eI_inv hI (e.emitIns op pops pushes args).tgt false hop hargs heff hpops hsp hlen hc hl hg hp
    (by rw [show (e.emitIns op pops pushes args).tgt.length = (e.emitIns op pops pushes args).len
      by simp [emitIns_eq, len, hI.2.1] <;> omega, eI_len]; unfold opSize; omega)
    (fun _ h => h) (by simp) (fun h => absurd h hnj)
  exact this

theorem u16l_u16b (t : Nat) (ht : t < 65536) : u16l (u16b t) = t := by
  simp [u16l, u16b, BitVec.toNat_ofNat]; omega

theorem effOf_jmp (args : List (BitVec 8)) : effOf Op.JMP args = (0, 0) := by
  simp [effOf, FnCode.effect, FnCode.byte, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL,
    Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN]

theorem effOf_jif (args : List (BitVec 8)) : effOf Op.JMP_IF_FALSE args = (1, 0) ∧
    effOf Op.JMP_IF_TRUE args = (1, 0) := by
  simp [effOf, FnCode.effect, FnCode.byte, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL,
    Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN]

/-- `emit_jump(c, op)`: a forward jump whose target is not known yet. -/
theorem emitJump_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {op pops : Nat} (hj : IsJmp op)
    (heff : effOf op (u16b 65535) = (pops, 0)) (hpops : pops ≤ e.sp)
    (hlen : e.len + 3 ≤ 65535) :
    (e.emitIns op pops 0 (u16b 65535)).Inv ((e.len + 1, e.sp - pops) :: opn) ∧
    e.Ext (e.emitIns op pops 0 (u16b 65535)) := by
  have hop : op < Op.COUNT := by simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at hj; unfold Op.COUNT; omega
  have hab : opArgBytes op = 2 := by
    simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at hj
    simp only [opArgBytes]; rw [if_pos (by omega)]
  have hnc : ∀ {o}, o = op → ¬ (o = Op.CONST ∨ o = Op.GET_LOCAL ∨ o = Op.SET_LOCAL ∨
      o = Op.GET_GLOBAL ∨ o = Op.SET_GLOBAL) := by
    rintro o rfl h
    simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CONST, Op.GET_LOCAL,
      Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL] at hj h; omega
  have := e.eI_inv hI (e.emitIns op pops 0 (u16b 65535)).tgt true hop (by simp [u16b, hab]) heff
    hpops (by have := hI.2.2.2.2.1; have := hI.2.2.2.1; omega) (by unfold opSize; omega)
    (fun h => absurd (.inl h) (hnc rfl)) (fun h => absurd (by omega) (hnc rfl))
    (fun h => absurd (by omega) (hnc rfl))
    (fun h => by simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.GET_PROP, Op.SET_PROP] at hj h; omega)
    (by rw [show (e.emitIns op pops 0 (u16b 65535)).tgt.length = (e.emitIns op pops 0 (u16b 65535)).len
      by simp [emitIns_eq, len, hI.2.1] <;> omega, eI_len]; unfold opSize; simp [u16b]; omega)
    (fun _ h => h) (fun _ => hj) (fun _ => by simp [JC])
  simpa using this

/-- `emit_jump_back(c, t)` to a label `t` with the current depth. -/
theorem jumpBack_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {t : Nat} (ht : e.JT0 t e.sp)
    (hlen : e.len + 3 ≤ 65535) :
    (e.jumpBack t).Inv opn ∧ e.Ext (e.jumpBack t) := by
  obtain ⟨ht1, ht2⟩ := ht
  have hbl := hI.2.2.2.2.2.2.1
  have ht3 : t < 65536 := by omega
  have hab : opArgBytes Op.JMP = 2 := by decide
  have hl1 : (e.emitIns Op.JMP 0 0 (u16b t)).len = e.len + 3 := by rw [eI_len]; simp [u16b]
  have htl1 : (e.emitIns Op.JMP 0 0 (u16b t)).tgt.length = (e.emitIns Op.JMP 0 0 (u16b t)).len := by
    simp [emitIns_eq, len, hI.2.1] <;> omega
  have hsp : e.sp < 32768 := by have := hI.2.2.2.2.1; have := hI.2.2.2.1; omega
  have hkey : ¬ e.len + 1 ∈ opn.map Prod.fst := by
    intro h
    obtain ⟨⟨a, d⟩, hm, h1⟩ := List.mem_map.1 h
    obtain ⟨pc, h2, hpc, -⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2 _ _ hm
    simp at h1; omega
  have := e.eI_inv hI ((e.emitIns Op.JMP 0 0 (u16b t)).tgt.set t 1) false (op := Op.JMP) (pops := 0)
    (pushes := 0) (args := u16b t) (by decide) (by simp [u16b, hab]) (effOf_jmp _) (Nat.zero_le _)
    (by have := hI.2.2.2.2.1; have := hI.2.2.2.1; omega) (by unfold opSize; omega)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))
    (by rw [List.length_set, htl1, hl1]; unfold opSize; rw [hab])
    (fun q hq => by
      rw [getD_set]; split
      · decide
      · exact hq) (by simp) (fun _ => ?_)
  · simp only [Bool.false_eq_true, if_false] at this; exact this
  · simp only [Bool.false_eq_true, if_false, JC]
    have hu : ({ e.emitIns Op.JMP 0 0 (u16b t) with
        tgt := (e.emitIns Op.JMP 0 0 (u16b t)).tgt.set t 1 } : Em).fc.u16 (e.len + 1) = t := by
      show (e.emitIns Op.JMP 0 0 (u16b t)).byte (e.len + 1) +
        256 * (e.emitIns Op.JMP 0 0 (u16b t)).byte (e.len + 1 + 1) = t
      rw [eI_byte _ (by decide), eI_byte _ (by decide)]
      simp [u16b, BitVec.toNat_ofNat, show ¬ e.len + 1 < e.len by omega, show ¬ e.len + 1 + 1 < e.len by omega,
        show e.len + 1 + 1 ≠ e.len by omega, show e.len + 1 ≠ e.len by omega,
        show e.len + 1 + 1 - e.len - 1 = 1 by omega]
      omega
    rw [if_neg hkey, hu]
    refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
    · show (e.emitIns Op.JMP 0 0 (u16b t)).dA t = _
      rw [eI_dA _ hI.1 hsp, if_pos (by omega)]
      simpa using ht1
    · show t ≤ (e.emitIns Op.JMP 0 0 (u16b t)).barrier
      simpa [emitIns_eq] using ht2
    · show ((e.emitIns Op.JMP 0 0 (u16b t)).tgt.set t 1).getD t 0 ≠ 0
      rw [getD_set, if_pos ⟨rfl, by omega⟩]; decide
    · exfalso; change t = (e.emitIns Op.JMP 0 0 (u16b t)).len at h; omega

theorem keys_inj {l : List (Nat × Nat)} (hnd : (l.map Prod.fst).Nodup) {a d1 d2 : Nat}
    (h1 : (a, d1) ∈ l) (h2 : (a, d2) ∈ l) : d1 = d2 := by
  induction l with
  | nil => simp at h1
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · simp at h2; exact h2.symm ▸ rfl
    · exact absurd ⟨_, h2, rfl⟩ hnd.1
    · subst h2; exact absurd ⟨_, h1, rfl⟩ hnd.1
    · exact ih hnd.2 h1 h2

theorem effect_jmp (m : FnCode) (pc : Nat) (h : IsJmp (m.byte pc)) :
    m.effect pc = if m.byte pc = Op.JMP then (0, 0) else (1, 0) := by
  simp only [IsJmp] at h
  rcases h with h | h | h <;> simp [FnCode.effect, h, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM]

theorem jmp_args {op : Nat} (h : IsJmp op) : opArgBytes op = 2 := by
  simp only [IsJmp, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at h
  simp only [opArgBytes]; rw [if_pos (by omega)]

/-- Operand bytes are not instruction starts. -/
theorem Inv.arg {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) {p q : Nat} (hp : p < e.len)
    (hdp : 0 ≤ e.dep p) (h1 : p < q) (h2 : q < p + opSize (e.byte p)) : e.dA q = -1 := by
  have hw := (hI.2.2.2.2.2.2.2.2.1 p hp hdp).2.2.2.2.2.1
  simp only [fc_byte] at hw
  have := hw (q - p - 1) (by have : opSize (e.byte p) = 1 + opArgBytes (e.byte p) := rfl; omega)
  rwa [show p + 1 + (q - p - 1) = q by omega] at this

/-- Instructions do not overlap. -/
theorem Inv.disj {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) {p q : Nat} (hp : p < e.len)
    (hdp : 0 ≤ e.dep p) (hq : q < e.len) (hdq : 0 ≤ e.dep q) (hpq : p < q) :
    p + opSize (e.byte p) ≤ q := by
  refine Nat.le_of_not_lt fun h => ?_
  have := hI.arg hp hdp hpq h
  simp only [dA, if_pos hq] at this; omega

theorem Inv.size_le {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) {p : Nat} (hp : p < e.len)
    (hdp : 0 ≤ e.dep p) : p + opSize (e.byte p) ≤ e.len := (hI.2.2.2.2.2.2.2.2.1 p hp hdp).2.1

/-- `label(c)` -/
theorem label_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) :
    e.label.Inv opn ∧ e.Ext e.label ∧ e.label.JT0 e.len e.sp := by
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  have hext : e.Ext e.label := ⟨hbl, fun t d ⟨h1, h2⟩ => ⟨h1, by simp [label]; omega⟩,
    fun t d ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, by simp [label]; omega⟩, h3, h4⟩, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨⟨hdl, htl0, hL, hspm, hm, hd0, Nat.le_refl _, fun _ => rfl, fun pc hpc hd => ?_, hlast,
    hprev, hnd, hopn⟩, hext, by simp [JT0, label, dA, len]⟩
  refine IW_transfer (hiw pc hpc hd) rfl rfl (fun _ _ => rfl) (hiw pc hpc hd).2.1 (fun _ _ _ => rfl)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) fun _ d' h => ?_
  unfold JC at h ⊢
  split
  · rename_i hk; rwa [if_pos hk] at h
  · rename_i hk; rw [if_neg hk] at h; exact hext.2.2.1 _ _ h

/-- `patch_jump(c, a)`: the open jump with operand at `a` and depth `d` after it targets the
next instruction (which must be emitted at depth `d`). -/
theorem patch_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {a : Nat} (ha : (a, e.sp) ∈ opn) :
    (e.patch a).Inv (opn.filter (·.1 ≠ a)) ∧ e.Ext (e.patch a) := by
  have hI' := hI
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  obtain ⟨j, rfl, hj, hdj, hjj⟩ := hopn _ _ ha
  have hsj := hI'.size_le hj hdj
  have hsj : j + 3 ≤ e.len := by unfold opSize at hsj; rw [jmp_args hjj] at hsj; exact hsj
  have hlen : (e.patch (j + 1)).len = e.len := by simp [patch, len]
  have hdA : ∀ q, (e.patch (j + 1)).dA q = e.dA q := by
    intro q; simp only [dA, hlen]; rfl
  have hdep : ∀ q, (e.patch (j + 1)).dep q = e.dep q := fun _ => rfl
  have hbyte : ∀ i, (e.patch (j + 1)).byte i = if i = j + 1 then e.len % 256
      else if i = j + 2 then e.len / 256 % 256 else e.byte i := by
    intro i
    simp only [byte, patch, getD_set, List.length_set]
    by_cases h1 : i = j + 1 + 1
    · rw [if_pos ⟨h1, by simp [len] at hsj; omega⟩, if_neg (by omega), if_pos (by omega)]
      simp [BitVec.toNat_ofNat] <;> omega
    rw [if_neg (by omega)]
    by_cases h2 : i = j + 1
    · rw [if_pos ⟨h2, by simp [len] at hsj; omega⟩, if_pos h2]; simp [BitVec.toNat_ofNat]
    rw [if_neg (by omega), if_neg h2, if_neg (by omega)]
  -- other instruction starts are not touched
  have hfar : ∀ p, p < e.len → 0 ≤ e.dep p → p ≠ j → ∀ i < opSize (e.byte p),
      p + i ≠ j + 1 ∧ p + i ≠ j + 2 := by
    intro p hp hdp hpj i hi
    rcases Nat.lt_or_gt_of_ne hpj with h | h
    · have := hI'.disj hp hdp hj hdj h; omega
    · have hj1 := hI'.arg hj hdj (show j < j + 1 by omega) (by unfold opSize; rw [jmp_args hjj]; omega)
      have hj2 := hI'.arg hj hdj (show j < j + 2 by omega) (by unfold opSize; rw [jmp_args hjj]; omega)
      have : p ≠ j + 1 ∧ p ≠ j + 2 := by
        constructor <;> rintro rfl <;> simp only [dA, if_pos hp] at hj1 hj2 <;> omega
      omega
  have hbp : ∀ p, p < e.len → 0 ≤ e.dep p → p ≠ j → ∀ i < opSize (e.byte p),
      (e.patch (j + 1)).byte (p + i) = e.byte (p + i) := by
    intro p hp hdp hpj i hi
    have := hfar p hp hdp hpj i hi
    rw [hbyte, if_neg this.1, if_neg this.2]
  have hbs : ∀ p, p < e.len → 0 ≤ e.dep p → (e.patch (j + 1)).byte p = e.byte p := by
    intro p hp hdp
    by_cases hpj : p = j
    · subst hpj; rw [hbyte, if_neg (by omega), if_neg (by omega)]
    · have := hbp p hp hdp hpj 0 (by unfold opSize; omega); simpa using this
  have hext : e.Ext (e.patch (j + 1)) := by
    refine ⟨hbl, fun t d ⟨h1, h2⟩ => ⟨by rw [hdA]; exact h1, by simp [patch]; omega⟩,
      fun t d ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨by rw [hdA]; exact h1, by simp [patch]; omega⟩, ?_, ?_⟩,
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · rw [hlen]; exact h3
    · intro _; rfl
  have hnd' : ((opn.filter (·.1 ≠ j + 1)).map Prod.fst).Nodup :=
    hnd.sublist (List.filter_sublist.map _)
  refine ⟨⟨by simp [patch, len, hdl], by simp [patch, len, htl0], by rw [hlen]; exact hL, hspm, hm,
    by rw [hdA]; exact hd0, by rw [show (e.patch (j + 1)).barrier = e.len from rfl, hlen]; exact Nat.le_refl _,
    fun _ => by rw [show (e.patch (j + 1)).barrier = e.len from rfl, hlen], ?_, ?_, ?_, hnd', ?_⟩, hext⟩
  · intro pc hpc hd
    rw [hlen] at hpc; rw [hdep] at hd ⊢
    have hiw := hiw pc hpc hd
    by_cases hpj : pc = j
    · subst hpj
      -- the patched jump
      have hb0 := hbs pc hpc hd
      refine IW_transfer hiw hb0 ?_ (fun h hn => absurd hjj hn) (by rw [hlen]; exact hiw.2.1)
        (fun _ _ _ => hdA _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) fun _ d' hjc => ?_
      · rw [effect_jmp (e.patch (pc + 1)).fc pc (by rw [fc_byte, hb0]; exact hjj), effect_jmp e.fc pc hjj,
          fc_byte, fc_byte, hb0]
      · unfold JC at hjc ⊢
        have hk : pc + 1 ∈ opn.map Prod.fst := List.mem_map.2 ⟨_, ha, rfl⟩
        rw [if_pos hk] at hjc
        have hd' : d' = e.sp := by
          exact keys_inj hnd hjc ha
        subst hd'
        rw [if_neg (by simp)]
        have hu : (e.patch (pc + 1)).fc.u16 (pc + 1) = e.len := by
          simp only [FnCode.u16, fc_byte, hbyte]; simp; omega
        rw [hu]
        exact ⟨⟨by rw [hdA]; simp [dA], by simp [patch]⟩, fun h => by rw [hlen] at h; omega,
          fun _ => rfl⟩
    · have hb := hbp pc hpc hd hpj
      refine IW_transfer hiw (by simpa using hb 0 (by unfold opSize; omega))
        (FnCode.effect_congr e.fc (e.patch (j + 1)).fc pc pc hb)
        (fun h _ => FnCode.u16_congr e.fc (e.patch (j + 1)).fc pc pc fun i hi =>
          hb i (by unfold opSize; omega)) (by rw [hlen]; exact hiw.2.1) (fun _ _ _ => hdA _)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) fun hjm d' hjc => ?_
      have h2 := jmp_args hjm
      unfold JC at hjc ⊢
      rw [FnCode.u16_congr e.fc (e.patch (j + 1)).fc pc pc fun i hi => hb i (by unfold opSize; omega)]
      have hmem : pc + 1 ∈ (opn.filter (·.1 ≠ j + 1)).map Prod.fst ↔ pc + 1 ∈ opn.map Prod.fst := by
        simp only [List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨x, ⟨hx, -⟩, h⟩; exact ⟨x, hx, h⟩
        · rintro ⟨x, hx, h⟩; exact ⟨x, ⟨hx, by simp; omega⟩, h⟩
      by_cases hk : pc + 1 ∈ opn.map Prod.fst
      · rw [if_pos hk] at hjc; rw [if_pos (hmem.2 hk)]
        exact List.mem_filter.2 ⟨hjc, by simp; omega⟩
      · rw [if_neg hk] at hjc; rw [if_neg (fun h => hk (hmem.1 h))]; exact hext.2.2.1 _ _ hjc
  · rcases hlast with h | ⟨l, h1, h2, h3, h4⟩
    · left; simpa [patch, len] using h
    · right; exact ⟨l, h1, by rw [hlen]; exact h2, h3, by rw [hbs l h2 h3, hlen]; exact h4⟩
  · rcases hprev with h | ⟨p, h1, h2, h3, h4⟩
    · left; exact h
    · right; exact ⟨p, h1, by rw [hlen]; exact h2, h3, by rw [hbs p h2 h3]; exact h4⟩
  · intro a d h
    obtain ⟨h, -⟩ := List.mem_filter.1 h
    obtain ⟨pc, rfl, hpc, h1, h2⟩ := hopn _ _ h
    exact ⟨pc, rfl, by rw [hlen]; exact hpc, h1, by rw [hbs pc hpc h1]; exact h2⟩

/-- Changing only the counters of constants and locals (upwards). -/
theorem grow_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) (e' : Em) (h1 : e'.code = e.code)
    (h2 : e'.depth = e.depth) (h3 : e'.tgt = e.tgt) (h4 : e'.sp = e.sp) (h5 : e'.maxSp = e.maxSp)
    (h6 : e'.pt = e.pt) (h7 : e'.barrier = e.barrier) (h8 : e'.lastOp = e.lastOp)
    (h9 : e'.prevOp = e.prevOp) (hc : e.nconsts ≤ e'.nconsts) (hl : e.nlocals ≤ e'.nlocals)
    (hi : e.nics ≤ e'.nics := by first | exact Nat.le_refl _ | omega | simp_all) :
    e'.Inv opn ∧ e.Ext e' := by
  have hlen : e'.len = e.len := by simp [len, h1]
  have hdA : ∀ q, e'.dA q = e.dA q := by intro q; simp [dA, dep, hlen, h2, h4]
  have hb : ∀ i, e'.byte i = e.byte i := by intro i; simp [byte, h1]
  have hdep : ∀ i, e'.dep i = e.dep i := by intro i; simp [dep, h2]
  have hext : e.Ext e' := ⟨by omega, fun t d ⟨a, b⟩ => ⟨by rw [hdA]; exact a, by omega⟩,
    fun t d ⟨⟨a, b⟩, c, d'⟩ => ⟨⟨by rw [hdA]; exact a, by omega⟩, by rw [hlen, h3]; exact c,
      by rw [hlen, h6]; exact d'⟩, hc, hl, by omega⟩
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  refine ⟨⟨by rw [h2, hlen]; exact hdl, by rw [h3, hlen]; exact htl0, by omega, by omega, by omega,
    by rw [hdA]; exact hd0, by omega, by rw [h6, h7, hlen]; exact hpt, fun pc hpc hd => ?_, ?_, ?_, hnd,
    fun a d h => ?_⟩, hext⟩
  · rw [hlen] at hpc; rw [hdep] at hd ⊢
    have hiw := hiw pc hpc hd
    have hbf : ∀ i, e'.fc.byte i = e.fc.byte i := hb
    refine IW_transfer hiw (hb pc) (FnCode.effect_congr e.fc e'.fc pc pc fun i _ => hbf _)
      (fun _ _ => by simp [FnCode.u16, hbf]) (by rw [hlen]; exact hiw.2.1) (fun _ _ _ => hdA _)
      (by omega) hc hl (fun _ d' hjc => ?_) hi
    unfold JC at hjc ⊢
    rw [show e'.fc.u16 (pc + 1) = e.fc.u16 (pc + 1) by simp [FnCode.u16, hbf]]
    split
    · rename_i hk; rwa [if_pos hk] at hjc
    · rename_i hk; rw [if_neg hk] at hjc; exact hext.2.2.1 _ _ hjc
  · rcases hlast with h | ⟨l, a, b, c, d⟩
    · left; rw [h8, hlen]; exact h
    · right; exact ⟨l, by rw [h8]; exact a, by omega, by rw [hdep]; exact c, by rw [hb, hlen]; exact d⟩
  · rcases hprev with h | ⟨l, a, b, c, d⟩
    · left; rw [h9]; exact h
    · right; exact ⟨l, by rw [h9]; exact a, by omega, by rw [hdep]; exact c, by rw [hb, h8]; exact d⟩
  · obtain ⟨pc, a, b, c, d⟩ := hopn a d h
    exact ⟨pc, a, by omega, by rw [hdep]; exact c, by rw [hb]; exact d⟩

/-- `c->fs->sp = s` after an unconditional jump. -/
theorem setSp_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {s : Nat} (hs : s ≤ e.maxSp)
    (hb : e.barrier < e.len) (hl : ∃ l : Nat, e.lastOp = l ∧ e.byte l = Op.JMP) :
    (e.setSp s).Inv opn ∧ e.Ext (e.setSp s) := by
  have hI' := hI
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  obtain ⟨l, hl1, hl2⟩ := hl
  obtain ⟨l', hl1', hl3, hl4, hl5⟩ : ∃ l' : Nat, e.lastOp = l' ∧ l' < e.len ∧ 0 ≤ e.dep l' ∧
      l' + opSize (e.byte l') = e.len := by
    rcases hlast with ⟨h, h'⟩ | h
    · omega
    · exact h
  obtain rfl : l = l' := by omega
  have hlen : (e.setSp s).len = e.len := rfl
  have hdA : ∀ q, q < e.len → (e.setSp s).dA q = e.dA q := by
    intro q hq
    show (if q < e.len then e.dep q else if q = e.len then (s : Int) else -1) = e.dA q
    unfold dA; rw [if_pos hq, if_pos hq]
  have hext : e.Ext (e.setSp s) := ⟨Nat.le_refl _, fun t d ⟨a, b⟩ => ⟨by rw [hdA _ (by omega)]; exact a, b⟩,
    fun t d ⟨⟨a, b⟩, c, d'⟩ => ⟨⟨by rw [hdA _ (by omega)]; exact a, b⟩, c, d'⟩, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _⟩
  refine ⟨⟨hdl, htl0, hL, hs, hm, by rw [hdA _ (by omega)]; exact hd0, hbl, hpt,
    fun pc hpc hd => ?_, hlast, hprev, hnd, hopn⟩, hext⟩
  have hiw := hiw pc hpc hd
  have hsz := hiw.2.1
  simp only [fc_byte] at hsz
  by_cases hpl : pc = l
  · rw [hpl] at hiw hsz ⊢
    simp only [IW, fc_byte] at hiw ⊢
    rw [show (e.setSp s).byte l = e.byte l from rfl, show (e.setSp s).fc.effect l = e.fc.effect l from rfl]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, -, a13⟩ := hiw
    refine ⟨a1, a2, a3, a4, a5, fun j hj => ?_, a7, a8, a9, fun hj => ?_, fun h => absurd hl2 h.1, ?_, a13⟩
    · rw [hdA _ (by have : opSize (e.byte l) = 1 + opArgBytes (e.byte l) := rfl; omega)]
      exact a6 j hj
    · have := a10 hj; unfold JC at this ⊢
      split
      · rename_i hk; rwa [if_pos hk] at this
      · rename_i hk; rw [if_neg hk] at this; exact hext.2.2.1 _ _ this
    · rw [hl5]; simp [dA, setSp, len]
  · have hlt : pc + opSize (e.byte pc) < e.len := by
      rcases Nat.lt_or_gt_of_ne hpl with h | h
      · have := hI'.disj hpc hd hl3 hl4 h; omega
      · have := hI'.disj hl3 hl4 hpc hd h; omega
    refine IW_transfer hiw rfl rfl (fun _ _ => rfl) hsz (fun q _ hq => hdA _ (by omega))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) fun _ d' hjc => ?_
    unfold JC at hjc ⊢
    split
    · rename_i hk; rwa [if_pos hk] at hjc
    · rename_i hk; rw [if_neg hk] at hjc; exact hext.2.2.1 _ _ hjc

theorem eff_11 (m : FnCode) (pc : Nat) (h : m.byte pc = Op.TONUM ∨ m.byte pc = Op.INC ∨ m.byte pc = Op.DEC) :
    m.effect pc = (1, 1) := by
  rcases h with h | h | h <;> simp [FnCode.effect, h, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.TONUM, Op.INC, Op.DEC]

theorem eff_dup (m : FnCode) (pc : Nat) (h : m.byte pc = Op.DUP) : m.effect pc = (1, 2) := by
  simp [FnCode.effect, h, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.TONUM, Op.INC, Op.DEC]

theorem eff_set (m : FnCode) (pc : Nat) (h : IsSet (m.byte pc)) : m.effect pc = (1, 0) := by
  rcases h with h | h <;> simp [FnCode.effect, h, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.TONUM, Op.INC, Op.DEC]

theorem set_size {op : Nat} (h : IsSet op) : opSize op = 3 := by
  rcases h with h | h <;> subst h <;> decide

/-- Unpacking `IW`. -/
theorem IW_iff {opn : List (Nat × Nat)} {pc d : Nat} : e.IW opn pc d ↔
    (e.byte pc < Op.COUNT ∧ pc + opSize (e.byte pc) ≤ e.len ∧ (e.fc.effect pc).1 ≤ d ∧ d ≤ e.maxSp ∧
    d - (e.fc.effect pc).1 + (e.fc.effect pc).2 ≤ e.maxSp ∧
    (∀ j < opArgBytes (e.byte pc), e.dA (pc + 1 + j) = -1) ∧
    (e.byte pc = Op.CONST → e.fc.u16 (pc + 1) < e.nconsts) ∧
    (e.byte pc = Op.GET_LOCAL ∨ e.byte pc = Op.SET_LOCAL → e.fc.u16 (pc + 1) < e.nlocals) ∧
    (e.byte pc = Op.GET_GLOBAL ∨ e.byte pc = Op.SET_GLOBAL → e.fc.u16 (pc + 1) < 4096) ∧
    (IsJmp (e.byte pc) → e.JC opn pc (d - (e.fc.effect pc).1 + (e.fc.effect pc).2)) ∧
    (e.byte pc ≠ Op.JMP ∧ e.byte pc ≠ Op.RETURN →
      e.dA (pc + opSize (e.byte pc)) = ((d - (e.fc.effect pc).1 + (e.fc.effect pc).2 : Nat) : Int)) ∧
    0 ≤ e.dA (pc + opSize (e.byte pc)) ∧
    (e.byte pc = Op.GET_PROP ∨ e.byte pc = Op.SET_PROP → e.fc.u16 (pc + 1) < e.nics)) := Iff.rfl

theorem dep_toNat {q : Nat} (h : 0 ≤ e.dep q) : ((e.dep q).toNat : Int) = e.dep q := Int.toNat_of_nonneg h

/-- The second peephole of `emit_pop`. -/
theorem peep2_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) {p : Nat} (hp : e.prevOp = p)
    (hl : e.lastOp = p + 1) (hdup : e.byte p = Op.DUP) (hb : e.barrier ≤ p)
    (hset : IsSet (e.byte (p + 1))) :
    (e.peep2 p).Inv opn ∧ e.Ext (e.peep2 p) ∧ (e.peep2 p).sp = e.sp - 1 := by
  have hI' := hI
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  obtain ⟨hp1, hp2⟩ : p < e.len ∧ 0 ≤ e.dep p := by
    rcases hprev with h | ⟨p', h1, h2, h3, -⟩
    · omega
    · obtain rfl : p = p' := by omega
      exact ⟨h2, h3⟩
  obtain ⟨hl1, hl2, hl3⟩ : p + 1 < e.len ∧ 0 ≤ e.dep (p + 1) ∧ p + 4 = e.len := by
    rcases hlast with ⟨h, -⟩ | ⟨l, h1, h2, h3, h4⟩
    · omega
    · obtain rfl : l = p + 1 := by omega
      rw [set_size hset] at h4
      exact ⟨h2, h3, by omega⟩
  -- the depths along `DUP; SET x`
  have hw0 := (IW_iff e).1 (hiw p hp1 hp2)
  rw [eff_dup e.fc p hdup, hdup] at hw0
  have hw1 := (IW_iff e).1 (hiw (p + 1) hl1 hl2)
  rw [eff_set e.fc (p + 1) hset, set_size hset] at hw1
  have hk1 : 1 ≤ (e.dep p).toNat := hw0.2.2.1
  have hdp1 : e.dep (p + 1) = e.dep p + 1 := by
    have := hw0.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    simp only [dA, if_pos hl1, show opSize Op.DUP = 1 from rfl] at this
    have := dep_toNat e hp2; omega
  have hsp : (e.sp : Int) = e.dep p := by
    have := hw1.2.2.2.2.2.2.2.2.2.2.1 (by rcases hset with h | h <;> rw [h] <;> decide)
    simp only [dA, show p + 1 + 3 = e.len by omega, Nat.lt_irrefl, if_false, if_true] at this
    have := dep_toNat e hl2; have := dep_toNat e hp2; omega
  -- the new state, pointwise
  have hlen : (e.peep2 p).len = p + 3 := by simp [peep2, len] at hl3 ⊢; omega
  have hbyte : ∀ i, (e.peep2 p).byte i = if i < p then e.byte i else e.byte (i + 1) := by
    intro i
    have : p ≤ e.code.length := by simp [len] at hl3; omega
    by_cases h : i < p
    · simp only [byte, peep2, getD_app, List.length_take, getD_take, getD_drop, Nat.min_eq_left this, h,
        if_true]
    · simp only [byte, peep2, getD_app, List.length_take, getD_take, getD_drop, Nat.min_eq_left this, h,
        if_false]
      congr 2; omega
  have hdep : ∀ i, (e.peep2 p).dep i = if i ≤ p then e.dep i else if i < p + 3 then -1 else 0 := by
    intro i
    have : p + 1 ≤ e.depth.length := by omega
    by_cases h1 : i < p + 1
    · simp only [dep, peep2, getD_app, List.length_take, getD_take, Nat.min_eq_left this, h1, if_true,
        show i ≤ p by omega]
    · simp only [dep, peep2, getD_app, List.length_take, getD_take, Nat.min_eq_left this, h1, if_false,
        show ¬ i ≤ p by omega]
      by_cases h2 : i - (p + 1) = 0
      · rw [h2, if_pos (by omega)]; rfl
      by_cases h3 : i - (p + 1) = 1
      · rw [h3, if_pos (by omega)]; rfl
      rw [if_neg (by omega), getD_ge _ _ _ (by simp; omega)]; rfl
  have hdA : ∀ q, (e.peep2 p).dA q = if q ≤ p then e.dA q else if q < p + 3 then -1
      else if q = p + 3 then e.dep p - 1 else -1 := by
    intro q; simp only [dA, hlen, hdep]
    by_cases h1 : q ≤ p
    · simp [h1, show q < p + 3 by omega, show q < e.len by omega]
    · simp only [h1, if_false]
      by_cases h2 : q < p + 3
      · simp [h2]
      · simp only [h2, if_false]
        split
        · show ((e.sp - 1 : Nat) : Int) = _; omega
        · rfl
  have htg : ∀ q, (e.peep2 p).tgt.getD q 0 = if q < p + 3 then e.tgt.getD q 0 else 0 := by
    intro q; simp only [peep2, getD_take]
  have hext : e.Ext (e.peep2 p) := by
    refine ⟨Nat.le_refl _, fun t d ⟨a, b⟩ => ⟨by rw [hdA, if_pos (by omega)]; exact a, b⟩,
      fun t d ⟨⟨a, b⟩, c, d'⟩ => ⟨⟨by rw [hdA, if_pos (by omega)]; exact a, b⟩, fun _ => ?_,
        fun h => absurd h (by rw [hlen]; omega)⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rw [htg, if_pos (by omega)]; exact c (by omega)
  refine ⟨⟨?_, ?_, by rw [hlen]; omega, show e.sp - 1 ≤ e.maxSp by omega, hm,
    by rw [hdA, if_pos (by omega)]; exact hd0,
    by rw [hlen]; show e.barrier ≤ p + 3; omega,
    fun h => absurd (hpt h) (by omega), ?_,
    ?_, by simp [peep2], hnd, ?_⟩, hext, rfl⟩
  · rw [hlen]; show (e.depth.take (p + 1) ++ [-1, -1]).length = _; simp; omega
  · rw [hlen]; show (e.tgt.take (p + 3)).length = _; simp; omega
  · intro pc hpc hd
    rw [hlen] at hpc; rw [hdep] at hd ⊢
    by_cases h1 : pc < p
    · rw [if_pos (by omega)] at hd ⊢
      have hw := hiw pc (by omega) hd
      have hdj := hI'.disj (by omega) hd hp1 hp2 h1
      have hbe : ∀ i < opSize (e.byte pc), (e.peep2 p).fc.byte (pc + i) = e.fc.byte (pc + i) := by
        intro i hi; simp only [fc_byte]; rw [hbyte, if_pos (by omega)]
      refine IW_transfer hw (by have := hbe 0 (by unfold opSize; omega); rwa [Nat.add_zero] at this)
        (FnCode.effect_congr e.fc (e.peep2 p).fc pc pc hbe)
        (fun h _ => FnCode.u16_congr e.fc (e.peep2 p).fc pc pc fun i hi => hbe i (by unfold opSize; omega))
        (by rw [hlen]; omega) (fun q _ hq => by rw [hdA, if_pos (by omega)]) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) fun hj d' hjc => ?_
      unfold JC at hjc ⊢
      rw [FnCode.u16_congr e.fc (e.peep2 p).fc pc pc fun i hi => hbe i (by have := jmp_args hj; unfold opSize; omega)]
      split
      · rename_i hk; rwa [if_pos hk] at hjc
      · rename_i hk; rw [if_neg hk] at hjc; exact hext.2.2.1 _ _ hjc
    by_cases h2 : pc = p
    · subst h2
      rw [if_pos (Nat.le_refl _)]
      have hbe : ∀ i < opSize (e.byte (pc + 1)), (e.peep2 pc).fc.byte (pc + i) = e.fc.byte (pc + 1 + i) := by
        intro i hi; simp only [fc_byte]; rw [hbyte, if_neg (by omega)]; congr 1; omega
      have hb0 : (e.peep2 pc).byte pc = e.byte (pc + 1) := by
        have := hbe 0 (by unfold opSize; omega); rwa [Nat.add_zero, Nat.add_zero] at this
      have heff := FnCode.effect_congr e.fc (e.peep2 pc).fc (pc + 1) pc hbe
      rw [eff_set e.fc (pc + 1) hset] at heff
      have hu : (e.peep2 pc).fc.u16 (pc + 1) = e.fc.u16 (pc + 1 + 1) :=
        FnCode.u16_congr e.fc (e.peep2 pc).fc (pc + 1) pc fun i hi => hbe i (by rw [set_size hset]; omega)
      rw [IW_iff, hb0, heff, hu, set_size hset]
      have hsz : opArgBytes (e.byte (pc + 1)) = 2 := by
        have := set_size hset; unfold opSize at this; omega
      obtain ⟨b1, -, -, -, -, -, b7, b8, b9, -, -, -⟩ := hw1
      have hk := dep_toNat e hp2
      have hmx : (e.peep2 pc).maxSp = e.maxSp := rfl
      have hkm := hw0.2.2.2.1
      refine ⟨b1, by rw [hlen]; exact Nat.le_refl _, by omega, by rw [hmx]; omega, by rw [hmx]; omega, fun j hj => ?_, fun h => absurd h
        (by rcases hset with h' | h' <;> rw [h'] <;> decide), b8, b9,
        fun h => absurd h (by rcases hset with h' | h' <;> rw [h'] <;> decide), fun _ => ?_, ?_,
        fun h => absurd h (by rcases hset with h' | h' <;> rw [h'] <;> decide)⟩
      · rw [hdA, if_neg (by omega), if_pos (by omega)]
      · rw [hdA, if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      · rw [hdA, if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
    · rw [if_neg (by omega), if_pos (by omega)] at hd; omega
  · right; refine ⟨p, by simp [peep2], by omega, by rw [hdep, if_pos (Nat.le_refl _)]; exact hp2, ?_⟩
    rw [hbyte, if_neg (by omega), set_size hset, hlen]
  · intro a d h
    obtain ⟨pc, rfl, hpc, h1, h2⟩ := hopn a d h
    have : pc < p := by
      rcases Nat.lt_or_ge pc p with h | h
      · exact h
      exfalso
      rcases Nat.eq_or_lt_of_le h with h | h
      · subst h; rw [hdup] at h2; simp [IsJmp, Op.DUP, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at h2
      rcases Nat.eq_or_lt_of_le (show p + 1 ≤ pc by omega) with h' | h'
      · subst h'; rcases hset with h3 | h3 <;> rw [h3] at h2 <;>
          simp [IsJmp, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] at h2
      · have := hI'.arg hl1 hl2 h' (by rw [set_size hset]; omega)
        simp only [dA, if_pos hpc] at this; omega
    exact ⟨pc, rfl, by rw [hlen]; omega, by rw [hdep, if_pos (by omega)]; exact h1,
      by rw [hbyte, if_pos this]; exact h2⟩

theorem nonset_inc {op : Nat} (h : op = Op.INC ∨ op = Op.DEC) : opSize op = 1 ∧ op < Op.COUNT ∧
    op ≠ Op.CONST ∧ op ≠ Op.GET_LOCAL ∧ op ≠ Op.SET_LOCAL ∧ op ≠ Op.GET_GLOBAL ∧
    op ≠ Op.SET_GLOBAL ∧ ¬ IsJmp op ∧ op ≠ Op.JMP ∧ op ≠ Op.RETURN := by
  rcases h with h | h <;> subst h <;> decide

theorem set_not {op : Nat} (h : IsSet op) : op ≠ Op.CONST ∧ ¬ IsJmp op ∧ op ≠ Op.JMP ∧
    op ≠ Op.RETURN ∧ op ≠ Op.TONUM ∧ op ≠ Op.DUP ∧ op ≠ Op.INC ∧ op ≠ Op.DEC := by
  rcases h with h | h <;> subst h <;> decide

/-- The first peephole of `emit_pop`. -/
theorem peep1_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) (hps : e.PopSafe) {l : Nat}
    (hl : e.lastOp = l) (h3 : 3 ≤ l) (hb : e.barrier ≤ l - 3) (hset : IsSet (e.byte l))
    (htn : e.byte (l - 3) = Op.TONUM) (hdup : e.byte (l - 2) = Op.DUP)
    (hinc : e.byte (l - 1) = Op.INC ∨ e.byte (l - 1) = Op.DEC) :
    (e.peep1 l).Inv opn ∧ e.Ext (e.peep1 l) ∧ (e.peep1 l).sp = e.sp - 1 := by
  have hI' := hI
  obtain ⟨d0, d1, d2⟩ := hps l hl h3 hb hset htn hdup hinc
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  simp only [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega] at hb htn hdup hinc d0 d1 d2
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, hpt, hiw, hlast, hprev, hnd, hopn⟩ := hI
  obtain ⟨hl1, hl2, hl3⟩ : m + 3 < e.len ∧ 0 ≤ e.dep (m + 3) ∧ m + 6 = e.len := by
    rcases hlast with ⟨h, -⟩ | ⟨l, h1, h2, h3, h4⟩
    · omega
    · obtain rfl : l = m + 3 := by omega
      rw [set_size hset] at h4
      exact ⟨h2, h3, by omega⟩
  have hk := dep_toNat e d0
  have hw0 := (IW_iff e).1 (hiw m (by omega) d0)
  rw [eff_11 e.fc m (Or.inl htn), htn] at hw0
  have hw1 := (IW_iff e).1 (hiw (m + 1) (by omega) d1)
  rw [eff_dup e.fc (m + 1) hdup, hdup] at hw1
  have hw2 := (IW_iff e).1 (hiw (m + 2) (by omega) d2)
  rw [eff_11 e.fc (m + 2) (Or.inr hinc), (nonset_inc hinc).1] at hw2
  have hw3 := (IW_iff e).1 (hiw (m + 3) hl1 hl2)
  rw [eff_set e.fc (m + 3) hset, set_size hset] at hw3
  have hk1 : 1 ≤ (e.dep m).toNat := hw0.2.2.1
  have hkm : (e.dep m).toNat ≤ e.maxSp := hw0.2.2.2.1
  have hdp1 : e.dep (m + 1) = e.dep m := by
    have := hw0.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    simp only [dA, if_pos (show m + 1 < e.len by omega), show opSize Op.TONUM = 1 from rfl] at this
    omega
  have hdp2 : e.dep (m + 2) = e.dep m + 1 := by
    have := hw1.2.2.2.2.2.2.2.2.2.2.1 (by decide)
    simp only [dA, if_pos (show m + 1 + 1 < e.len by omega), show opSize Op.DUP = 1 from rfl] at this
    rw [show m + 1 + 1 = m + 2 from rfl] at this
    have := dep_toNat e d1; omega
  have hdp3 : e.dep (m + 3) = e.dep m + 1 := by
    have := hw2.2.2.2.2.2.2.2.2.2.2.1 ⟨(nonset_inc hinc).2.2.2.2.2.2.2.2.1,
      (nonset_inc hinc).2.2.2.2.2.2.2.2.2⟩
    simp only [dA, if_pos (show m + 2 + 1 < e.len by omega)] at this
    rw [show m + 2 + 1 = m + 3 from rfl] at this
    have := dep_toNat e d2; omega
  have hsp : (e.sp : Int) = e.dep m := by
    have := hw3.2.2.2.2.2.2.2.2.2.2.1 ⟨(set_not hset).2.2.1, (set_not hset).2.2.2.1⟩
    simp only [dA, show m + 3 + 3 = e.len by omega, Nat.lt_irrefl, if_false, if_true] at this
    have := dep_toNat e hl2; omega
  -- the new state, pointwise
  have hlen : (e.peep1 (m + 3)).len = m + 4 := by
    show (e.code.take (m + 3 - 3) ++ [e.code.getD (m + 3 - 1) 0] ++ e.code.drop (m + 3)).length = _
    simp [len] at hl3 ⊢; omega
  have hbyte : ∀ i, (e.peep1 (m + 3)).byte i =
      if i < m then e.byte i else if i = m then e.byte (m + 2) else e.byte (i + 2) := by
    intro i
    show ((e.code.take (m + 3 - 3) ++ [e.code.getD (m + 3 - 1) 0] ++ e.code.drop (m + 3)).getD i 0).toNat = _
    have hm' : m ≤ e.code.length := by simp [len] at hl3; omega
    simp only [show m + 3 - 3 = m by omega, show m + 3 - 1 = m + 2 by omega, List.append_assoc,
      getD_app, List.length_take, Nat.min_eq_left hm', getD_take, byte]
    by_cases h : i < m
    · simp only [h, if_true]
    · simp only [h, if_false, List.length_singleton]
      by_cases h' : i = m
      · subst h'; simp
      · rw [if_neg (by omega), if_neg h', getD_drop]; congr 2; omega
  have hdep : ∀ i, (e.peep1 (m + 3)).dep i =
      if i ≤ m + 1 then e.dep i else if i < m + 4 then -1 else 0 := by
    intro i
    show ((e.depth.take (m + 3 - 2) ++ [e.depth.getD (m + 3 - 3) 0, -1, -1]).getD i 0).toInt = _
    have : m + 1 ≤ e.depth.length := by omega
    simp only [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
      getD_app, List.length_take, Nat.min_eq_left this, getD_take]
    by_cases h1 : i < m + 1
    · simp only [h1, if_true, show i ≤ m + 1 by omega]; rfl
    · simp only [h1, if_false]
      by_cases h2 : i - (m + 1) = 0
      · rw [h2, if_pos (by omega)]; rw [show i = m + 1 by omega, hdp1]; rfl
      by_cases h3 : i - (m + 1) = 1
      · rw [h3, if_neg (by omega), if_pos (by omega)]; rfl
      by_cases h4 : i - (m + 1) = 2
      · rw [h4, if_neg (by omega), if_pos (by omega)]; rfl
      rw [if_neg (by omega), if_neg (by omega), getD_ge _ _ _ (by simp; omega)]; rfl
  have hdA : ∀ q, (e.peep1 (m + 3)).dA q = if q ≤ m + 1 then e.dA q else if q < m + 4 then -1
      else if q = m + 4 then e.dep m - 1 else -1 := by
    intro q; simp only [dA, hlen, hdep]
    by_cases h1 : q ≤ m + 1
    · simp [h1, show q < m + 4 by omega, show q < e.len by omega]
    · simp only [h1, if_false]
      by_cases h2 : q < m + 4
      · simp [h2]
      · simp only [h2, if_false]
        split
        · show ((e.sp - 1 : Nat) : Int) = _; omega
        · rfl
  have htg : ∀ q, (e.peep1 (m + 3)).tgt.getD q 0 = if q < m + 4 then e.tgt.getD q 0 else 0 := by
    intro q; simp only [peep1, getD_take]
  have hext : e.Ext (e.peep1 (m + 3)) := by
    refine ⟨Nat.le_refl _, fun t d ⟨a, b⟩ => ⟨by rw [hdA, if_pos (by omega)]; exact a, b⟩,
      fun t d ⟨⟨a, b⟩, c, d'⟩ => ⟨⟨by rw [hdA, if_pos (by omega)]; exact a, b⟩, fun _ => ?_,
        fun h => absurd h (by rw [hlen]; omega)⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    rw [htg, if_pos (by omega)]; exact c (by omega)
  have hmx : (e.peep1 (m + 3)).maxSp = e.maxSp := rfl
  refine ⟨⟨?_, ?_, by rw [hlen]; omega, show e.sp - 1 ≤ e.maxSp by omega, hm,
    by rw [hdA, if_pos (by omega)]; exact hd0,
    by rw [hlen]; show e.barrier ≤ m + 4; omega,
    fun h => absurd (hpt h) (by omega), ?_,
    ?_, Or.inl rfl, hnd, ?_⟩, hext, rfl⟩
  · rw [hlen]; show (e.depth.take (m + 3 - 2) ++ _).length = _; simp; omega
  · rw [hlen]; show (e.tgt.take (m + 3 + 1)).length = _; simp; omega
  · intro pc hpc hd
    rw [hlen] at hpc; rw [hdep] at hd ⊢
    by_cases h1 : pc < m
    · rw [if_pos (by omega)] at hd ⊢
      have hw := hiw pc (by omega) hd
      have hdj := hI'.disj (by omega) hd (show m < e.len by omega) d0 h1
      have hbe : ∀ i < opSize (e.byte pc), (e.peep1 (m + 3)).fc.byte (pc + i) = e.fc.byte (pc + i) := by
        intro i hi; simp only [fc_byte]; rw [hbyte, if_pos (by omega)]
      refine IW_transfer hw (by have := hbe 0 (by unfold opSize; omega); rwa [Nat.add_zero] at this)
        (FnCode.effect_congr e.fc (e.peep1 (m + 3)).fc pc pc hbe)
        (fun h _ => FnCode.u16_congr e.fc (e.peep1 (m + 3)).fc pc pc fun i hi => hbe i (by unfold opSize; omega))
        (by rw [hlen]; omega) (fun q _ hq => by rw [hdA, if_pos (by omega)]) (Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) fun hj d' hjc => ?_
      unfold JC at hjc ⊢
      rw [FnCode.u16_congr e.fc (e.peep1 (m + 3)).fc pc pc fun i hi => hbe i (by have := jmp_args hj; unfold opSize; omega)]
      split
      · rename_i hk; rwa [if_pos hk] at hjc
      · rename_i hk; rw [if_neg hk] at hjc; exact hext.2.2.1 _ _ hjc
    by_cases h2 : pc = m
    · subst h2
      rw [if_pos (by omega)]
      have hni := nonset_inc hinc
      have hb0 : (e.peep1 (pc + 3)).byte pc = e.byte (pc + 2) := by
        rw [hbyte, if_neg (Nat.lt_irrefl _), if_pos rfl]
      have heff : (e.peep1 (pc + 3)).fc.effect pc = (1, 1) :=
        eff_11 _ pc (by rw [fc_byte, hb0]; exact Or.inr hinc)
      rw [IW_iff, hb0, heff, hni.1]
      refine ⟨hni.2.1, by rw [hlen]; omega, hk1, by rw [hmx]; omega, by rw [hmx]; omega,
        fun j hj => absurd hj (by have := hni.1; unfold opSize at this; omega),
        fun h => absurd h hni.2.2.1,
        fun h => absurd h (by have := hni.2.2.2.1; have := hni.2.2.2.2.1; omega),
        fun h => absurd h (by have := hni.2.2.2.2.2.1; have := hni.2.2.2.2.2.2.1; omega),
        fun h => absurd h hni.2.2.2.2.2.2.2.1, fun _ => ?_, ?_,
        fun h => absurd h (by rcases hinc with h' | h' <;> rw [h'] <;> decide)⟩
      · rw [hdA, if_pos (by omega)]; simp only [dA, if_pos (show pc + 1 < e.len by omega), hdp1]; omega
      · rw [hdA, if_pos (by omega)]; simp only [dA, if_pos (show pc + 1 < e.len by omega), hdp1]; omega
    by_cases h2' : pc = m + 1
    · subst h2'
      rw [if_pos (Nat.le_refl _)]
      have hbe : ∀ i < opSize (e.byte (m + 3)),
          (e.peep1 (m + 3)).fc.byte (m + 1 + i) = e.fc.byte (m + 3 + i) := by
        intro i hi; simp only [fc_byte]; rw [hbyte, if_neg (by omega), if_neg (by omega)]; congr 1; omega
      have hb0 : (e.peep1 (m + 3)).byte (m + 1) = e.byte (m + 3) := by
        have := hbe 0 (by unfold opSize; omega); rwa [Nat.add_zero, Nat.add_zero] at this
      have heff := FnCode.effect_congr e.fc (e.peep1 (m + 3)).fc (m + 3) (m + 1) hbe
      rw [eff_set e.fc (m + 3) hset] at heff
      have hu : (e.peep1 (m + 3)).fc.u16 (m + 1 + 1) = e.fc.u16 (m + 3 + 1) :=
        FnCode.u16_congr e.fc (e.peep1 (m + 3)).fc (m + 3) (m + 1)
          fun i hi => hbe i (by rw [set_size hset]; omega)
      rw [IW_iff, hb0, heff, hu, set_size hset, hdp1]
      have hsz : opArgBytes (e.byte (m + 3)) = 2 := by
        have := set_size hset; unfold opSize at this; omega
      obtain ⟨b1, -, -, -, -, -, b7, b8, b9, -, -, -⟩ := hw3
      have hsn := set_not hset
      refine ⟨b1, by rw [hlen]; omega, by omega, by rw [hmx]; omega, by rw [hmx]; omega, fun j hj => ?_,
        fun h => absurd h hsn.1, b8, b9, fun h => absurd h hsn.2.1, fun _ => ?_, ?_,
        fun h => absurd h (by rcases hset with h' | h' <;> rw [h'] <;> decide)⟩
      · rw [hdA, if_neg (by omega), if_pos (by omega)]
      · rw [hdA, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · rw [hdA, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_pos (by omega)] at hd; omega
  · right; refine ⟨m + 1, by show ((m + 3 : Nat) : Int) - 2 = _; omega, by rw [hlen]; omega,
      by rw [hdep, if_pos (Nat.le_refl _)]; exact d1, ?_⟩
    rw [hbyte, if_neg (by omega), if_neg (by omega), set_size hset, hlen]
  · intro a d h
    obtain ⟨pc, rfl, hpc, h1, h2⟩ := hopn a d h
    have : pc < m := by
      rcases Nat.lt_or_ge pc m with h | h
      · exact h
      exfalso
      rcases Nat.eq_or_lt_of_le h with h | h
      · subst h; rw [htn] at h2; exact absurd h2 (by decide)
      rcases Nat.eq_or_lt_of_le (show m + 1 ≤ pc by omega) with g1 | g1
      · subst g1; rw [hdup] at h2; exact absurd h2 (by decide)
      rcases Nat.eq_or_lt_of_le (show m + 2 ≤ pc by omega) with g2 | g2
      · subst g2; exact (nonset_inc hinc).2.2.2.2.2.2.2.1 h2
      rcases Nat.eq_or_lt_of_le (show m + 3 ≤ pc by omega) with g3 | g3
      · subst g3; exact (set_not hset).2.1 h2
      · have := hI'.arg hl1 hl2 g3 (by rw [set_size hset]; omega)
        simp only [dA, if_pos hpc] at this; omega
    exact ⟨pc, rfl, by rw [hlen]; omega, by rw [hdep, if_pos (by omega)]; exact h1,
      by rw [hbyte, if_pos this]; exact h2⟩

theorem effOf_pop : effOf Op.POP [] = (1, 0) := by
  simp [effOf, FnCode.effect, FnCode.byte, Op.CONST, Op.POP, Op.GET_LOCAL, Op.GET_GLOBAL]

/-- `emit_pop(c)` -/
theorem emitPop_inv {opn : List (Nat × Nat)} (hI : e.Inv opn) (hps : e.PopSafe) (hsp : 1 ≤ e.sp)
    (hlen : e.len + 1 ≤ 65535) :
    e.emitPop.Inv opn ∧ e.Ext e.emitPop ∧ e.emitPop.sp = e.sp - 1 := by
  unfold emitPop
  split
  · rename_i h1
    obtain ⟨l, hl, h3, hb, hset, htn, hdup, hinc⟩ := h1
    rw [hl, Int.toNat_natCast]
    exact e.peep1_inv hI hps hl h3 hb hset htn hdup hinc
  split
  · rename_i _ h2
    obtain ⟨p, hp, hl, hdup, hb, hset⟩ := h2
    rw [hp, Int.toNat_natCast]
    exact e.peep2_inv hI hp hl hdup hb hset
  have := e.emitIns_inv hI (op := Op.POP) (pops := 1) (pushes := 0) (args := []) (by decide)
    (by decide) rfl effOf_pop hsp (by have := hI.2.2.2.1; have := hI.2.2.2.2.1; omega)
    (by have : opSize Op.POP = 1 := rfl; omega) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  exact ⟨this.1, this.2, by simp [emitIns_eq]⟩

/-! ## The initial and final states -/

/-- The state of a fresh `FnState`. -/
def init (nc nl : Nat) : Em := ⟨[], [], [], 0, 0, false, 0, -1, -1, nc, nl, 0⟩

theorem init_inv (nc nl : Nat) : (init nc nl).Inv [] := by
  refine ⟨rfl, rfl, by simp [init, len], Nat.le_refl _, by simp [init], by simp [init, dA, len],
    Nat.le_refl _, fun h => absurd h (by simp [init]), fun pc h => absurd h (by simp [init, len]), Or.inl ⟨rfl, rfl⟩,
    Or.inl rfl, List.nodup_nil, fun _ _ h => absurd h (by simp)⟩

/-- Only the last instruction ends at the end of the code. -/
theorem Inv.at_end {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) {l pc : Nat}
    (hl : e.lastOp = l) (hpc : pc < e.len) (hd : 0 ≤ e.dep pc) (he : pc + opSize (e.byte pc) = e.len) :
    pc = l := by
  obtain ⟨l', h1, h2, h3, h4⟩ : ∃ l' : Nat, e.lastOp = l' ∧ l' < e.len ∧ 0 ≤ e.dep l' ∧
      l' + opSize (e.byte l') = e.len := by
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨h, -⟩ | h
    · omega
    · exact h
  obtain rfl : l = l' := by omega
  rcases Nat.lt_trichotomy pc l with h | h | h
  · have := hI.disj hpc hd h2 h3 h; have : 0 < opSize (e.byte l) := by unfold opSize; omega
    omega
  · exact h
  · have := hI.disj h2 h3 hpc hd h; have : 0 < opSize (e.byte pc) := by unfold opSize; omega
    omega

/-- A jump target of a finished function is an instruction start. -/
theorem JT_lt {t d : Nat} (h : e.JT t d) (hpt : e.pt = false) (hb : e.barrier ≤ e.len) :
    t < e.len ∧ e.dep t = d ∧ e.tgt.getD t 0 ≠ 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ht : t < e.len := by
    rcases Nat.lt_or_ge t e.len with h | h
    · exact h
    · have := h4 (by omega); rw [hpt] at this; exact absurd this (by decide)
  simp only [dA, if_pos ht] at h1
  exact ⟨ht, h1, h3 ht⟩

theorem depthAt_fc (q : Nat) : e.fc.depthAt q = if q < e.len then e.dep q else -1 := rfl

/-- At `finish_function`, after the final `RETURN`, the code is well-formed. -/
theorem finish {e : Em} (hI : e.Inv []) {l : Nat} (hl : e.lastOp = l) (hr : e.byte l = Op.RETURN)
    (hpt : e.pt = false) (hnl : e.nlocals ≤ 65535) :
    e.fc.CodeWF ∧ e.fc.WalkWF ∧ e.fc.TgtWF e.tgt := by
  have hI' := hI
  obtain ⟨hdl, htl0, hL, hspm, hm, hd0, hbl, -, hiw, hlast, -, -, -⟩ := hI
  have hl0 : 0 < e.len := by rcases hlast with ⟨h, -⟩ | ⟨l', h1, h2, -⟩ <;> omega
  have hdA : ∀ q, q < e.len → e.dA q = e.dep q := fun q h => by simp only [dA, if_pos h]
  -- the instruction starts are well-formed
  have hwf : ∀ pc, 0 ≤ e.fc.depthAt pc → e.fc.InstWF pc (e.fc.depthAt pc).toNat := by
    intro pc hpc
    rw [depthAt_fc] at hpc ⊢
    split at hpc
    · rename_i h
      rw [if_pos h]
      have hw := (IW_iff e).1 (hiw pc h hpc)
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := hw
      unfold FnCode.InstWF
      simp only [fc_byte, depthAt_fc]
      refine ⟨w1, w2, w3, by show _ ≤ e.maxSp + 1; omega, by show _ ≤ e.maxSp + 1; omega,
        fun j hj => ?_, w7, w8, w9, fun hj => ?_, fun hn => ?_, fun hlt => ?_⟩
      · have := w6 j hj; have : pc + 1 + j < e.len := by unfold opSize at w2; omega
        rw [if_pos this]; rwa [hdA _ this] at *
      · have := w10 hj; unfold JC at this
        rw [if_neg (by simp)] at this
        obtain ⟨ht, hd, -⟩ := e.JT_lt this hpt hbl
        rw [if_pos ht, hd]
      · rcases Nat.lt_or_ge (pc + opSize (e.byte pc)) e.len with h' | h'
        · rw [if_pos h', ← hdA _ h']; exact w11 hn
        · have := hI'.at_end hl h hpc (by omega); subst this; exact absurd hr hn.2
      · have hlt : pc + opSize (e.byte pc) < e.len := hlt
        rw [if_pos hlt, ← hdA _ hlt]; exact w12.1
    · omega
  refine ⟨⟨?_, hL, hnl, show e.maxSp + 1 ≤ 30001 by omega, hdl, hwf⟩, ?_, ?_⟩
  · rw [depthAt_fc, if_pos hl0, ← hdA _ hl0, hd0]
  · -- the linear decoding visits only instruction starts
    have hw : ∀ pc, e.fc.Walk pc → pc ≤ e.len ∧ (pc < e.len → 0 ≤ e.dep pc) := by
      intro pc h
      induction h with
      | zero => exact ⟨Nat.zero_le _, fun _ => by rw [← hdA 0 hl0, hd0]; decide⟩
      | step _ hlt ih =>
        have hd := ih.2 hlt
        have hw := (IW_iff e).1 (hiw _ hlt hd)
        simp only [fc_byte] at hw ⊢
        refine ⟨hw.2.1, fun h => ?_⟩
        rw [← hdA _ h]; exact hw.2.2.2.2.2.2.2.2.2.2.2.1
    intro pc hp hlt
    have hlt : pc < e.len := hlt
    have hd := (hw pc hp).2 hlt
    have := hwf pc (by rw [depthAt_fc]; rw [if_pos hlt]; exact hd)
    exact ⟨this.1, this.2.1, by rw [depthAt_fc, if_pos hlt]; exact hd⟩
  · intro pc hpc hj
    rw [depthAt_fc] at hpc
    split at hpc
    · rename_i h
      have hw := (IW_iff e).1 (hiw pc h hpc)
      simp only [fc_byte] at hw hj
      have := hw.2.2.2.2.2.2.2.2.2.1 hj; unfold JC at this
      rw [if_neg (by simp)] at this
      exact (e.JT_lt this hpt hbl).2.2
    · omega

/-- The property accesses of the code index its inline caches. -/
theorem ics_ok {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) (pc : Nat) (hd : 0 ≤ e.fc.depthAt pc)
    (hp : e.fc.byte pc = Op.GET_PROP ∨ e.fc.byte pc = Op.SET_PROP) : e.fc.u16 (pc + 1) < e.nics := by
  rw [depthAt_fc] at hd
  split at hd
  · rename_i h
    exact ((IW_iff e).1 (hI.2.2.2.2.2.2.2.2.1 pc h hd)).2.2.2.2.2.2.2.2.2.2.2.2 hp
  · omega

end Em

end SafeJIT.Sep
