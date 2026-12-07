import SafeJIT.X86.Jit.Model
import SafeJIT.Sep.Bytes

/-! # Running the x86 compile model's emitters

`jexec m i s` runs the compiler action `m` on the input `i` from the state `s`. The emitters only
append to the code buffer; their bytes are given in closed form (`emitB`, …), which the
binary-level rules (`SafeJIT.X86.Jit.Emit`) execute. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- Run a compiler action. -/
def jexec {α} (m : JM α) (i : JIn) (s : JS) : α × JS := (m.run i).run s

@[simp] theorem jexec_pure {α} (a : α) (i : JIn) (s : JS) : jexec (pure a : JM α) i s = (a, s) := rfl
theorem jexec_bind {α β} (m : JM α) (k : α → JM β) (i : JIn) (s : JS) :
    jexec (m >>= k) i s = jexec (k (jexec m i s).1) i (jexec m i s).2 := rfl
/-- The `rfl` forms of `jexec_read` and `jexec_get`, for `dsimp`. -/
theorem jexec_read_rfl (i : JIn) (s : JS) : jexec (read : JM JIn) i s = (i, s) := rfl
theorem jexec_get_rfl (i : JIn) (s : JS) : jexec (get : JM JS) i s = (s, s) := rfl
/-! `jexec_read` and `jexec_get` are deliberately not `rfl` lemmas: since Lean 4.36 `simp` does not
rewrite instance arguments, so a `dsimp`-style rewrite would leave the `Decidable` instances of
conditions on `(← read)`/`(← get)` stale, and `split`/`if_pos` would fail on them. -/
@[simp] theorem jexec_read (i : JIn) (s : JS) : jexec (read : JM JIn) i s = (i, s) :=
  (rfl : (i, s) = (i, s)).trans rfl
@[simp] theorem jexec_get (i : JIn) (s : JS) : jexec (get : JM JS) i s = (s, s) :=
  (rfl : (s, s) = (s, s)).trans rfl

@[simp] theorem jexec_put8 (b : BitVec 8) (i : JIn) (s : JS) :
    jexec (put8 b) i s = ((), { s with buf := s.buf ++ [b] }) := rfl

/-- The bytes of `put32 v`. -/
def le32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem jexec_put32 (v : BitVec 32) (i : JIn) (s : JS) :
    jexec (put32 v) i s = ((), { s with buf := s.buf ++ le32 v }) := by
  simp [put32, jexec_bind, le32]

theorem le32_eq_bytesOf (v : BitVec 32) : le32 v = bytesOf 4 v := by
  simp [le32, bytesOf]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- The ModRM, SIB and displacement bytes of `emit` for the operand `[rm + disp]`. -/
def memB (reg rm : Nat) (disp : Int) : List (BitVec 8) :=
  [BitVec.ofNat 8 (modOf rm disp <<< 6 ||| (reg % 8) <<< 3 ||| rm % 8)] ++
    (if rm % 8 = RSP then [0x24] else []) ++
    (if modOf rm disp = 1 then [BitVec.ofInt 8 disp] else []) ++
    (if modOf rm disp = 2 then le32 (BitVec.ofInt 32 disp) else [])

/-- The bytes `emit pfx w opc reg mem rm disp` appends. -/
def emitB (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) : List (BitVec 8) :=
  (if pfx ≠ 0 then [BitVec.ofNat 8 pfx] else []) ++
    (if rexOf w reg rm ≠ 0x40 then [BitVec.ofNat 8 (rexOf w reg rm)] else []) ++
    (if opc > 0xff then [BitVec.ofNat 8 (opc / 256)] else []) ++ [BitVec.ofNat 8 (opc % 256)] ++
    (if !mem then [BitVec.ofNat 8 (0xc0 ||| (reg % 8) <<< 3 ||| rm % 8)] else memB reg rm disp)

theorem jexec_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) (i : JIn) (s : JS) :
    jexec (emit pfx w opc reg mem rm disp) i s =
      ((), { s with buf := s.buf ++ emitB pfx w opc reg mem rm disp }) := by
  unfold emit emitB memB
  by_cases h1 : pfx = 0 <;> by_cases h2 : rexOf w reg rm = 0x40 <;> by_cases h3 : 255 < opc <;>
    cases mem <;> by_cases h4 : rm % 8 = RSP <;> by_cases h5 : modOf rm disp = 1 <;>
    by_cases h6 : modOf rm disp = 2 <;>
    simp only [h1, h2, h3, h4, h5, h6, ne_eq, not_false_eq_true, not_true_eq_false,
      ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
    simp [jexec_bind]

/-- `LOAD d base off`: `mov d, [base + off]`. -/
abbrev ldB (d base : Nat) (off : Int) : List (BitVec 8) := emitB 0 1 0x8b d true base off
/-- `STORE base off s`: `mov [base + off], s`. -/
abbrev stB (base : Nat) (off : Int) (s : Nat) : List (BitVec 8) := emitB 0 1 0x89 s true base off

@[simp] theorem jexec_LOAD (d base : Nat) (off : Int) (i : JIn) (s : JS) :
    jexec (LOAD d base off) i s = ((), { s with buf := s.buf ++ ldB d base off }) :=
  jexec_emit ..
@[simp] theorem jexec_STORE (base : Nat) (off : Int) (r : Nat) (i : JIn) (s : JS) :
    jexec (STORE base off r) i s = ((), { s with buf := s.buf ++ stB base off r }) :=
  jexec_emit ..

/-- The bytes `emitAbs w opc reg addr` appends: the operand `[addr]` (absolute `disp32`). -/
def absB (w opc reg : Nat) (addr : BitVec 64) : List (BitVec 8) :=
  (if rexOf w reg 0 ≠ 0x40 then [BitVec.ofNat 8 (rexOf w reg 0)] else []) ++
    [BitVec.ofNat 8 opc, BitVec.ofNat 8 ((reg % 8) <<< 3 ||| RSP), 0x25] ++ le32 (addr.setWidth 32)

theorem jexec_emitAbs (w opc reg : Nat) (addr : BitVec 64) (i : JIn) (s : JS) :
    jexec (emitAbs w opc reg addr) i s = ((), { s with buf := s.buf ++ absB w opc reg addr }) := by
  unfold emitAbs absB
  by_cases h : rexOf w reg 0 = 0x40 <;> simp [h, jexec_bind]

/-- The bytes of `spillN l n`. -/
def spillB : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | l, n + 1 => stB R_SLOTS (l * 8) (locReg l) ++ spillB (l + 1) n

/-- The bytes of `fillN l n`. -/
def fillB : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | l, n + 1 => ldB (locReg l) R_SLOTS (l * 8) ++ fillB (l + 1) n

theorem jexec_spillN (l n : Nat) (i : JIn) (s : JS) :
    jexec (spillN l n) i s = ((), { s with buf := s.buf ++ spillB l n }) := by
  induction n generalizing l s with
  | zero => simp [spillN, spillB]
  | succ n ih => simp [spillN, spillB, jexec_bind, ih]

theorem jexec_fillN (l n : Nat) (i : JIn) (s : JS) :
    jexec (fillN l n) i s = ((), { s with buf := s.buf ++ fillB l n }) := by
  induction n generalizing l s with
  | zero => simp [fillN, fillB]
  | succ n ih => simp [fillN, fillB, jexec_bind, ih]

/-- The number of register locals of the function. -/
abbrev xjNl (i : JIn) : Nat := min i.fc.nlocals NLREG

theorem jexec_spillLocals (i : JIn) (s : JS) :
    jexec spillLocals i s = ((), { s with buf := s.buf ++ spillB 0 (xjNl i) }) := by
  simp [spillLocals, nlreg, jexec_bind, jexec_spillN]

theorem jexec_fillLocals (i : JIn) (s : JS) :
    jexec fillLocals i s = ((), { s with buf := s.buf ++ fillB 0 (xjNl i) }) := by
  simp [fillLocals, nlreg, jexec_bind, jexec_fillN]

end SafeJIT.X86.Jit
