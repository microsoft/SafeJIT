import SafeJIT.Sep.Bytecode
import LeanRV64D.RiscvExtras

/-!
# A reference semantics of the bytecode

`Bc.Step fc cs` is one step of a function with code `fc` and constants `cs` on its frame: the pc,
the locals and the operand stack (`Bc.St`). It is exact about everything the frame determines:
which instruction runs next, the values moved between the constants, the locals and the operand
stack, and the values left untouched. The values that the runtime computes (arithmetic, property
and element reads, calls, globals) are unconstrained: this semantics does not model the heap, and
floating point is opaque in the ISA model, so neither the interpreter nor the JIT can be shown to
compute any particular one of them, with these exceptions (`Bc.BinRes`, `Bc.UnRes`): comparisons
give booleans, `NOT` negates the truthiness, and the bitwise operators and `BNOT` on int32s give their exact int32
results. `+`, `-`, `*` and exact `/` on integer numbers (`NumOf`: int32s or integer doubles below 2^53) and `>>>` on int32s give their exact result below 2^53 (an int or a double if it is an
int32, else the double, `NumIs`), and so do the unary `-`, `+`, `++`, `--` (`unArith`) on int32s, and comparisons on integer numbers give their exact boolean (`cmpZ`), given the IEEE 754 facts `FpExact` about the RISC-V floating-point instructions (with the
dynamic rounding mode pinned to round-to-nearest-even by the machine invariant on `fcsr`). The truthiness of booleans, `null`, `undefined` and int32s is fixed (`Bc.Truthy`).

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

/-- The int32 of an int32 value (`as_int`): its low 32 bits. -/
def lo32 (v : BitVec 64) : BitVec 32 := v.setWidth 32

/-- `b` is the truthiness of `v` (`rt_truthy`) as far as it is fixed here: `true` is truthy,
`false`, `null` and `undefined` are falsy, and an int32 is truthy iff it is not zero. Any other
value (doubles, strings and other objects) may be truthy or not. -/
def Truthy (v : BitVec 64) (b : Bool) : Prop :=
  (v = vTrue → b = true) ∧ (v = vFalse ∨ v = vNull ∨ v = vUndef → b = false) ∧
  (IsInt v → (b = true ↔ lo32 v ≠ 0))

/-- A boolean. -/
def IsBool (v : BitVec 64) : Prop := v = vTrue ∨ v = vFalse

/-- The value of the int32 `w` (`mk_int`). -/
def mkInt (w : BitVec 32) : BitVec 64 := w.setWidth 64 ||| 0xFFF9000000000000#64

/-- The bitwise operators `&`, `|`, `^`, `<<`, `>>` (opcodes 13 to 17) on int32s, whose results
are always int32s (`int_binop` in `src/interp.c`). -/
def bitOp (op : Nat) (x y : BitVec 32) : Option (BitVec 32) :=
  if op = 13 then some (x &&& y)
  else if op = 14 then some (x ||| y)
  else if op = 15 then some (x ^^^ y)
  else if op = 16 then some (x <<< (y &&& 31#32))
  else if op = 17 then some (x.sshiftRight' (y &&& 31#32))
  else none

/-- The arithmetic operators `+`, `-`, `*`, `/` (opcodes 8 to 11) and `>>>` (18) on integers, where
the result is the integer (`none` for a `*` or `/` whose result is `-0`, for a `/` that is not exact,
and for the other operators). `>>>` shifts the int32 `x` as an unsigned 32-bit number. -/
def arith (op : Nat) (x y : Int) : Option Int :=
  if op = 8 then some (x + y)
  else if op = 9 then some (x - y)
  else if op = 10 then (if x * y = 0 ∧ (x < 0 ∨ y < 0) then none else some (x * y))
  else if op = 11 then (if y ≠ 0 ∧ x % y = 0 ∧ ¬(x = 0 ∧ y < 0) then some (x / y) else none)
  else if op = 18 then some (BitVec.ofInt 32 x >>> (BitVec.ofInt 32 y &&& 31#32)).toNat
  else none

/-- The unary operators `-`, `+`, `++`, `--` (opcodes 27, 30, 31, 32) on integers, where the
result is the integer (`none` for `-0`, and for the other operators). -/
def unArith (op : Nat) (x : Int) : Option Int :=
  if op = 27 then (if x = 0 then none else some (-x))
  else if op = 30 then some x
  else if op = 31 then some (x + 1)
  else if op = 32 then some (x - 1)
  else none

/-- The comparisons `<`, `<=`, `>`, `>=`, `==`, `!=`, `===`, `!==` (opcodes 19 to 26) on int32s
(`int_binop` in `src/interp.c`). -/
def cmpOp (op : Nat) (x y : BitVec 32) : Option Bool :=
  if op = 19 then some (x.slt y) else if op = 20 then some (x.sle y)
  else if op = 21 then some (y.slt x) else if op = 22 then some (y.sle x)
  else if op = 23 ∨ op = 25 then some (x == y) else if op = 24 ∨ op = 26 then some (x != y)
  else none

/-- The comparisons `<`, `<=`, `>`, `>=`, `==`, `!=`, `===`, `!==` (opcodes 19 to 26) on the
integers `x` and `y` (as the numbers they are). -/
def cmpZ (op : Nat) (x y : Int) : Option Bool :=
  if op = 19 then some (decide (x < y)) else if op = 20 then some (decide (x ≤ y))
  else if op = 21 then some (decide (y < x)) else if op = 22 then some (decide (y ≤ x))
  else if op = 23 ∨ op = 25 then some (decide (x = y)) else if op = 24 ∨ op = 26 then some (!decide (x = y))
  else none

/-- The boolean value of `b` (`mk_bool`). -/
def boolV (b : Bool) : BitVec 64 := if b then vTrue else vFalse

/-- `v` is an int32. -/
def IsI32 (v : Int) : Prop := -2 ^ 31 ≤ v ∧ v < 2 ^ 31

/-- `v` is an integer that a double represents exactly (and all of whose neighbours do too). -/
def Exact53 (v : Int) : Prop := v.natAbs < 2 ^ 53

/-- The IEEE 754 binary64 encoding of the integer `v`, for `|v| < 2^53` (`0` is `+0`). -/
def dblOfInt (v : Int) : BitVec 64 :=
  if v = 0 then 0 else
  let a := v.natAbs
  let e := Nat.log2 a
  (if v < 0 then 0x8000000000000000#64 else 0#64) ||| BitVec.ofNat 64 ((1023 + e) * 2 ^ 52) |||
    BitVec.ofNat 64 (a * 2 ^ 52 / 2 ^ e % 2 ^ 52)

/-- The facts about the floating-point operations of the ISA (axiomatized and otherwise opaque in
the Sail model) that the exact arithmetic results rely on, with the rounding modes the code uses
(round to nearest even, pinned by the `fcsr` invariant, and round toward zero for `fcvt.w.d`).
Each is a consequence of IEEE 754 for integers with `|v| < 2^53`, which are exactly representable:
correctly rounded operations on them are exact when the exact result is representable, and the
sum and difference of integers is `+0` (not `-0`) when it is zero, in round to nearest. They
are about the results only (not the exception flags), and only about non-zero-sign-ambiguous,
non-NaN, in-range inputs, where all IEEE 754 implementations agree. -/
structure FpExact : Prop where
  cvt : ∀ w : BitVec 32, (riscv_i32ToF64 0#3 w).2 = dblOfInt w.toInt
  toI32 : ∀ v, IsI32 v → (riscv_f64ToI32 1#3 (dblOfInt v)).2 = BitVec.ofInt 32 v
  add : ∀ m n, Exact53 m → Exact53 n → Exact53 (m + n) →
    (riscv_f64Add 0#3 (dblOfInt m) (dblOfInt n)).2 = dblOfInt (m + n)
  sub : ∀ m n, Exact53 m → Exact53 n → Exact53 (m - n) →
    (riscv_f64Sub 0#3 (dblOfInt m) (dblOfInt n)).2 = dblOfInt (m - n)
  mul : ∀ m n, Exact53 m → Exact53 n → Exact53 (m * n) → (m * n ≠ 0 ∨ (0 ≤ m ∧ 0 ≤ n)) →
    (riscv_f64Mul 0#3 (dblOfInt m) (dblOfInt n)).2 = dblOfInt (m * n)
  div : ∀ m n, Exact53 m → Exact53 n → n ≠ 0 → m % n = 0 → (m ≠ 0 ∨ 0 < n) →
    (riscv_f64Div 0#3 (dblOfInt m) (dblOfInt n)).2 = dblOfInt (m / n)
  cvtU : ∀ w : BitVec 32, (riscv_ui32ToF64 0#3 w).2 = dblOfInt w.toNat
  le : ∀ m n, Exact53 m → Exact53 n → (riscv_f64Le (dblOfInt m) (dblOfInt n)).2 = decide (m ≤ n)
  lt : ∀ m n, Exact53 m → Exact53 n → (riscv_f64Lt (dblOfInt m) (dblOfInt n)).2 = decide (m < n)
  eq : ∀ m n, Exact53 m → Exact53 n → (riscv_f64Eq (dblOfInt m) (dblOfInt n)).2 = decide (m = n)

/-- `r` is the number `v`: the int32 `v` (if `v` is an int32), or the double `v` (which no program
can tell apart). -/
def NumIs (r : BitVec 64) (v : Int) : Prop := (IsI32 v ∧ r = mkInt (BitVec.ofInt 32 v)) ∨ r = dblOfInt v

/-- `a` is the number `x`: the int32 `x`, or the double of the integer `x` (`|x| < 2^53`, `0` as `+0`). -/
def NumOf (a : BitVec 64) (x : Int) : Prop := (IsInt a ∧ x = (lo32 a).toInt) ∨ (Exact53 x ∧ a = dblOfInt x)

/-- Given the floating-point facts `FpExact`, the comparison `op` on the integer numbers `a` and `b`
(`NumOf`) gives `c` (`r` is its boolean for `CmpRes`, `bb` is `c` for `CmpDir`). -/
def CmpDir (op : Nat) (a b : BitVec 64) (bb : Bool) : Prop :=
  FpExact → ∀ x y, NumOf a x → NumOf b y → ∀ c, cmpZ op x y = some c → c = bb
def CmpRes (op : Nat) (a b r : BitVec 64) : Prop :=
  FpExact → ∀ x y, NumOf a x → NumOf b y → ∀ c, cmpZ op x y = some c → r = boolV c

/-- What is fixed about the result `r` of the binary operator `op` on `a` and `b`: the comparisons
(`LT` … `SNE`) give a boolean, the bitwise operators on int32s give the int32 `bitOp`, and, given
the floating-point facts `FpExact`, `+`, `-`, `*`, `/` on integer numbers (int32s or integer-valued
doubles, `NumOf`) and `>>>` on int32s give the number `arith` (when a double represents it and all its
neighbours exactly, `Exact53`) and the comparisons on integer numbers give the boolean `cmpZ`. -/
def BinRes (op : Nat) (a b r : BitVec 64) : Prop :=
  (19 ≤ op → IsBool r) ∧
  (IsInt a → IsInt b → ∀ w, bitOp op (lo32 a) (lo32 b) = some w → r = mkInt w) ∧
  (FpExact → ∀ x y, NumOf a x → NumOf b y → (op = 18 → IsInt a ∧ IsInt b) →
    ∀ v, arith op x y = some v → Exact53 v → NumIs r v) ∧
  CmpRes op a b r

/-- The result `r` of `NOT` on `a`: the boolean negating the truthiness of `a`. -/
def NotRes (a r : BitVec 64) : Prop := ∃ b, Truthy a b ∧ r = if b then vFalse else vTrue

/-- What is fixed about the result `r` of the unary operator `op` on `a`: `NOT` negates the
truthiness of `a` (`NotRes`), `~` (`BNOT`) of an int32 gives its complement, and, given the
floating-point facts `FpExact`, `-`, `+`, `++` and `--` of an int32 give the number `unArith`
(an int or a double if it is an int32, else the double, `NumIs`). For `+` the int32 must be canonical (`a = mkInt (lo32 a)`): the JIT returns a
number operand itself, and `IsInt` leaves bits 32 to 47 free. -/
def UnRes (op : Nat) (a r : BitVec 64) : Prop :=
  (op = 28 → NotRes a r) ∧ (op = 29 → IsInt a → r = mkInt (~~~ lo32 a)) ∧
  (FpExact → IsInt a → ∀ v, unArith op (lo32 a).toInt = some v →
    (op = 30 → a = mkInt (lo32 a)) → NumIs r v)

theorem arith_range {op : Nat} {x y v : Int} (h : arith op x y = some v) : 8 ≤ op ∧ (op ≤ 11 ∨ op = 18) := by
  unfold arith at h; repeat' split at h
  all_goals first | omega | simp at h

theorem arith_some {op : Nat} {x y v : Int} (h : arith op x y = some v) :
    (op = 8 ∧ v = x + y) ∨ (op = 9 ∧ v = x - y) ∨ (op = 10 ∧ v = x * y) ∨
    (op = 11 ∧ (y ≠ 0 ∧ x % y = 0 ∧ ¬(x = 0 ∧ y < 0)) ∧ v = x / y) ∨
    (op = 18 ∧ v = (BitVec.ofInt 32 x >>> (BitVec.ofInt 32 y &&& 31#32)).toNat) := by
  unfold arith at h
  split at h; · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
  split at h; · exact .inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩)
  split at h
  · split at h; · cases h
    exact .inr (.inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩))
  split at h
  · split at h
    · exact .inr (.inr (.inr (.inl ⟨by assumption, by assumption, (Option.some.inj h).symm⟩)))
    · cases h
  split at h; · exact .inr (.inr (.inr (.inr ⟨by assumption, (Option.some.inj h).symm⟩)))
  cases h

theorem arith_8 {x y v : Int} (h : arith 8 x y = some v) : v = x + y := by
  rcases arith_some h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
theorem arith_9 {x y v : Int} (h : arith 9 x y = some v) : v = x - y := by
  rcases arith_some h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
theorem arith_10 {x y v : Int} (h : arith 10 x y = some v) : v = x * y := by
  rcases arith_some h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
theorem arith_11 {x y v : Int} (h : arith 11 x y = some v) :
    (y ≠ 0 ∧ x % y = 0 ∧ ¬(x = 0 ∧ y < 0)) ∧ v = x / y := by
  rcases arith_some h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> first | exact h | omega
theorem arith_18 {x y v : Int} (h : arith 18 x y = some v) :
    v = (BitVec.ofInt 32 x >>> (BitVec.ofInt 32 y &&& 31#32)).toNat := by
  rcases arith_some h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> first | exact h | omega

theorem dblOfInt_shape (v : Int) (h : Exact53 v) (h0 : v ≠ 0) : ∃ s k m : BitVec 64,
    (s = 0 ∨ s = 0x8000000000000000#64) ∧ k < 1076#64 ∧ m < 0x10000000000000#64 ∧
    dblOfInt v = s ||| k <<< 52 ||| m := by
  unfold dblOfInt Exact53 at *
  rw [if_neg h0]
  have hl : Nat.log2 v.natAbs < 53 := (Nat.log2_lt (by omega)).2 h
  refine ⟨if v < 0 then 0x8000000000000000#64 else 0#64, BitVec.ofNat 64 (1023 + Nat.log2 v.natAbs),
    BitVec.ofNat 64 (v.natAbs * 2 ^ 52 / 2 ^ Nat.log2 v.natAbs % 2 ^ 52), by split <;> simp, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def]; simp; omega
  · rw [BitVec.lt_def]; simp; omega
  · have hE : BitVec.ofNat 64 ((1023 + Nat.log2 v.natAbs) * 2 ^ 52) =
        BitVec.ofNat 64 (1023 + Nat.log2 v.natAbs) <<< 52 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (a := 1023 + _) (by omega)]
    simp only []
    rw [hE]
theorem lt_canon (v : Int) (h : Exact53 v) : dblOfInt v < 0xFFF8000000000000#64 := by
  by_cases h0 : v = 0
  · subst h0; decide
  obtain ⟨s, k, m, hs, hk, hm, e⟩ := dblOfInt_shape v h h0
  rw [e]; rcases hs with rfl | rfl <;> bv_decide
theorem i32_exact (v : Int) (h : IsI32 v) : Exact53 v := by unfold IsI32 Exact53 at *; omega
theorem NumOf.of_int {a : BitVec 64} (h : IsInt a) : NumOf a (lo32 a).toInt := .inl ⟨h, rfl⟩
theorem NumOf.int {a : BitVec 64} {x : Int} (h : IsInt a) (hn : NumOf a x) : x = (lo32 a).toInt := by
  rcases hn with ⟨-, e⟩ | ⟨he, rfl⟩
  · exact e
  · exfalso; have := lt_canon x he; unfold IsInt at h; generalize dblOfInt x = d at *; bv_decide
theorem NumOf.dbl {a : BitVec 64} {x : Int} (h : ¬ IsInt a) (hn : NumOf a x) : Exact53 x ∧ a = dblOfInt x := by
  rcases hn with ⟨h', -⟩ | h'
  · exact absurd h' h
  · exact h'
/-- A number is below the tags of the other values. -/
theorem NumOf.lt {a : BitVec 64} {x : Int} (hn : NumOf a x) : a < 0xFFFA000000000000#64 := by
  rcases hn with ⟨h, -⟩ | ⟨he, rfl⟩
  · unfold IsInt at h; bv_decide
  · have := lt_canon x he; generalize dblOfInt x = d at *; bv_decide
theorem dblOfInt_zero : dblOfInt 0 = 0 := rfl
theorem ofInt_add (x y : BitVec 32) : BitVec.ofInt 32 (x.toInt + y.toInt) = x + y := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_add]
theorem ofInt_sub (x y : BitVec 32) : BitVec.ofInt 32 (x.toInt - y.toInt) = x - y := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_sub]
theorem ofInt_mul (x y : BitVec 32) : BitVec.ofInt 32 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_mul]
theorem toInt_exact (x : BitVec 32) : Exact53 x.toInt := by
  unfold Exact53; have := x.toInt_lt; have := x.le_toInt; simp at *; omega
theorem i32_toInt (x : BitVec 32) : IsI32 x.toInt := by
  unfold IsI32; have := x.toInt_lt; have := x.le_toInt; simp at *; omega
/-- The double that `fcvt.d.w` (on an int32) or `fmv.d.x` (on a double) makes of the number `a`. -/
theorem NumOf.fval {a g : BitVec 64} {x : Int} (hF : FpExact) (hn : NumOf a x)
    (h1 : IsInt a → g = (riscv_i32ToF64 0#3 (lo32 a)).2) (h2 : a < 0xFFF9000000000000#64 → g = a) :
    g = dblOfInt x ∧ Exact53 x := by
  rcases hn with ⟨hI, rfl⟩ | ⟨he, rfl⟩
  · exact ⟨(h1 hI).trans (hF.cvt _), toInt_exact _⟩
  · have := lt_canon x he
    exact ⟨h2 (by generalize dblOfInt x = d at *; bv_decide), he⟩
theorem ne_zero_of_toInt {y : BitVec 32} (h : y.toInt ≠ 0) : y ≠ 0 := fun e => h (by rw [e]; rfl)
theorem setWidth_eq_ofInt (z : BitVec 64) : z.setWidth 32 = BitVec.ofInt 32 z.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, BitVec.toInt_ofInt, BitVec.toInt_eq_toNat_bmod,
    Int.bmod_bmod_of_dvd (by decide)]
theorem toInt_sdiv_sext (x y : BitVec 32) (hd : x.toInt % y.toInt = 0) :
    ((x.signExtend 64).sdiv (y.signExtend 64)).toInt = x.toInt / y.toInt := by
  have hx := x.toInt_lt; have hx' := x.le_toInt
  rw [BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
  have hdv := Int.dvd_of_emod_eq_zero hd
  rw [Int.tdiv_eq_ediv_of_dvd hdv]
  by_cases hy : y.toInt = 0
  · rw [hy, Int.ediv_zero]; rfl
  have hq := congrArg Int.natAbs (Int.ediv_mul_cancel hdv)
  rw [Int.natAbs_mul] at hq
  have h1 : 1 ≤ y.toInt.natAbs := by omega
  have : (x.toInt / y.toInt).natAbs ≤ x.toInt.natAbs := by
    rw [← hq]; exact Nat.le_mul_of_pos_right _ h1
  exact Int.bmod_eq_of_le (by omega) (by omega)
/-- An exact division of int32s is the 64-bit `sdiv` of their sign extensions (as RISC-V `div`
computes it), truncated. -/
theorem ofInt_div (x y : BitVec 32) (hd : x.toInt % y.toInt = 0) :
    BitVec.ofInt 32 (x.toInt / y.toInt) = ((x.signExtend 64).sdiv (y.signExtend 64)).setWidth 32 := by
  rw [setWidth_eq_ofInt, toInt_sdiv_sext x y hd]

theorem toInt_ofInt_i32 {v : Int} (hv : IsI32 v) : (BitVec.ofInt 32 v).toInt = v := by
  unfold IsI32 at hv; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem dbl_lo : dblOfInt (-2^31) = 0xc1e0000000000000#64 := by decide
theorem dbl_hi : dblOfInt (2^31-1) = 0x41dfffffffc00000#64 := by decide
theorem extract_sext (w : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 w) = w := by bv_decide
theorem FpExact.mk_facts (hF : FpExact) {v : Int} (hv : IsI32 v) :
    (riscv_f64Le 0xc1e0000000000000#64 (dblOfInt v)).2 = true ∧
    (riscv_f64Le (dblOfInt v) 0x41dfffffffc00000#64).2 = true ∧
    (riscv_f64ToI32 1#3 (dblOfInt v)).2 = BitVec.ofInt 32 v ∧
    (riscv_i32ToF64 0#3 (BitVec.ofInt 32 v)).2 = dblOfInt v ∧
    (riscv_f64Eq (dblOfInt v) (dblOfInt v)).2 = true ∧
    (BitVec.signExtend 64 (BitVec.ofInt 32 v) = 0 → (dblOfInt v).slt 0 = false) := by
  have he := i32_exact v hv
  refine ⟨?_, ?_, hF.toI32 v hv, ?_, ?_, ?_⟩
  · rw [← dbl_lo, hF.le _ _ (by unfold Exact53; decide) he]; unfold IsI32 at hv; simp; omega
  · rw [← dbl_hi, hF.le _ _ he (by unfold Exact53; decide)]; unfold IsI32 at hv; simp; omega
  · rw [hF.cvt, toInt_ofInt_i32 hv]
  · rw [hF.eq _ _ he he]; simp
  · intro h
    have : BitVec.ofInt 32 v = 0 := by
      generalize BitVec.ofInt 32 v = w at h ⊢; bv_decide
    have h0 : v = 0 := by rw [← toInt_ofInt_i32 hv, this]; rfl
    subst h0; decide

/-- The floating-point operation of the arithmetic operator `o` on the doubles of int32s is the
double of `arith`. -/
theorem FpExact.arith_eqZ (hF : FpExact) {o : Nat} {x y v : Int} (hx : Exact53 x) (hy : Exact53 y)
    (h : arith o x y = some v) (he : Exact53 v) :
    (o = 8 → (riscv_f64Add 0#3 (dblOfInt x) (dblOfInt y)).2 = dblOfInt v) ∧
    (o = 9 → (riscv_f64Sub 0#3 (dblOfInt x) (dblOfInt y)).2 = dblOfInt v) ∧
    (o = 10 → (riscv_f64Mul 0#3 (dblOfInt x) (dblOfInt y)).2 = dblOfInt v) ∧
    (o = 11 → (riscv_f64Div 0#3 (dblOfInt x) (dblOfInt y)).2 = dblOfInt v) := by
  refine ⟨fun ho => ?_, fun ho => ?_, fun ho => ?_, fun ho => ?_⟩ <;> subst ho
  · simp [arith] at h; subst h; exact hF.add _ _ hx hy he
  · simp [arith] at h; subst h; exact hF.sub _ _ hx hy he
  · simp [arith] at h
    obtain ⟨h1, rfl⟩ := h
    refine hF.mul _ _ hx hy he ?_
    by_cases h0 : x * y = 0
    · exact .inr (by have := h1 h0; omega)
    · exact .inl h0
  · obtain ⟨⟨h0, hd, hn⟩, rfl⟩ := arith_11 h
    exact hF.div _ _ hx hy h0 hd (by omega)

theorem FpExact.arith_eq (hF : FpExact) {o : Nat} {x y : BitVec 32} {v : Int}
    (h : arith o x.toInt y.toInt = some v) (he : Exact53 v) :
    (o = 8 → (riscv_f64Add 0#3 (dblOfInt x.toInt) (dblOfInt y.toInt)).2 = dblOfInt v) ∧
    (o = 9 → (riscv_f64Sub 0#3 (dblOfInt x.toInt) (dblOfInt y.toInt)).2 = dblOfInt v) ∧
    (o = 10 → (riscv_f64Mul 0#3 (dblOfInt x.toInt) (dblOfInt y.toInt)).2 = dblOfInt v) ∧
    (o = 11 → (riscv_f64Div 0#3 (dblOfInt x.toInt) (dblOfInt y.toInt)).2 = dblOfInt v) :=
  hF.arith_eqZ (toInt_exact x) (toInt_exact y) h he

theorem FpExact.feq_self (hF : FpExact) {v : Int} (hv : Exact53 v) :
    (riscv_f64Eq (dblOfInt v) (dblOfInt v)).2 = true := by rw [hF.eq _ _ hv hv]; simp

/-- A double of an integer between the int32 bounds is the double of an int32. -/
theorem FpExact.i32_of_le (hF : FpExact) {v : Int} (hv : Exact53 v)
    (h1 : (riscv_f64Le 0xc1e0000000000000#64 (dblOfInt v)).2 = true)
    (h2 : (riscv_f64Le (dblOfInt v) 0x41dfffffffc00000#64).2 = true) : IsI32 v := by
  rw [← dbl_lo, hF.le _ _ (by unfold Exact53; decide) hv] at h1
  rw [← dbl_hi, hF.le _ _ hv (by unfold Exact53; decide)] at h2
  simp at h1 h2; unfold IsI32; omega

/-! The int32 results of the fast paths: no signed 32-bit overflow. -/
theorem i32_add (x y : BitVec 32) (h : x.saddOverflow y = false) : IsI32 (x.toInt + y.toInt) := by
  simp [BitVec.saddOverflow] at h; unfold IsI32; omega
theorem i32_sub (x y : BitVec 32) (h : x.ssubOverflow y = false) : IsI32 (x.toInt - y.toInt) := by
  simp [BitVec.ssubOverflow] at h; unfold IsI32; omega
theorem i32_mul (x y : BitVec 32) (h : x.smulOverflow y = false) : IsI32 (x.toInt * y.toInt) := by
  simp [BitVec.smulOverflow] at h; unfold IsI32; omega
theorem i32_div (x y : BitVec 32) (h : x.sdivOverflow y = false) : IsI32 (x.toInt / y.toInt) := by
  simp [BitVec.sdivOverflow] at h; unfold IsI32; omega
theorem i32_nat (w : BitVec 32) (h : w.msb = false) : IsI32 (w.toNat : Int) := by
  rw [BitVec.msb_eq_decide] at h; simp at h; unfold IsI32; omega

theorem unArith_some {op : Nat} {x v : Int} (h : unArith op x = some v) :
    (op = 27 ∧ x ≠ 0 ∧ v = -x) ∨ (op = 30 ∧ v = x) ∨ (op = 31 ∧ v = x + 1) ∨ (op = 32 ∧ v = x - 1) := by
  unfold unArith at h
  split at h
  · split at h; · cases h
    exact .inl ⟨by assumption, by assumption, (Option.some.inj h).symm⟩
  split at h; · exact .inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩)
  split at h; · exact .inr (.inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩))
  split at h; · exact .inr (.inr (.inr ⟨by assumption, (Option.some.inj h).symm⟩))
  cases h

/-- The result of `unArith` on an int32 is below 2^53. -/
theorem unArith_exact {op : Nat} {x : BitVec 32} {v : Int} (h : unArith op x.toInt = some v) : Exact53 v := by
  have := x.toInt_lt; have := x.le_toInt; simp at *
  unfold Exact53
  rcases unArith_some h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- `fneg.d` (`fsgnjn.d` of a register with itself): flip the sign bit. -/
def fnegV (u : BitVec 64) : BitVec 64 := ~~~u &&& 0x8000000000000000#64 ||| u &&& 0x7FFFFFFFFFFFFFFF#64

/-- Negating the double of a non-zero integer is the double of its negation (by the definition of
the encoding, not an assumption about the floating-point instructions). -/
theorem dblOfInt_neg (v : Int) (h : Exact53 v) (h0 : v ≠ 0) : fnegV (dblOfInt v) = dblOfInt (-v) := by
  unfold dblOfInt Exact53 at *
  rw [if_neg h0, if_neg (show ¬ -v = 0 by omega)]
  simp only [Int.natAbs_neg]
  have hl : Nat.log2 v.natAbs < 53 := (Nat.log2_lt (by omega)).2 h
  have hk : BitVec.ofNat 64 ((1023 + Nat.log2 v.natAbs) * 2 ^ 52) < 0x8000000000000000#64 := by
    rw [BitVec.lt_def]; simp; omega
  have hm : BitVec.ofNat 64 (v.natAbs * 2 ^ 52 / 2 ^ Nat.log2 v.natAbs % 2 ^ 52) < 0x8000000000000000#64 := by
    rw [BitVec.lt_def]; simp; omega
  unfold fnegV
  generalize BitVec.ofNat 64 ((1023 + Nat.log2 v.natAbs) * 2 ^ 52) = k at hk ⊢
  generalize BitVec.ofNat 64 (v.natAbs * 2 ^ 52 / 2 ^ Nat.log2 v.natAbs % 2 ^ 52) = m at hm ⊢
  by_cases hv : v < 0
  · rw [if_pos hv, if_neg (by omega)]; bv_decide
  · rw [if_neg hv, if_pos (by omega)]; bv_decide

theorem dbl_one : dblOfInt 1 = 0x3ff0000000000000#64 := by decide

/-- The floating-point operation of the unary operator `o` on the double of an int32 is the double
of `unArith` (`TONUM` is the identity, `++` and `--` add and subtract `1.0`). -/
theorem FpExact.un_eq (hF : FpExact) {o : Nat} {x : BitVec 32} {v : Int}
    (h : unArith o x.toInt = some v) :
    (o = 27 → fnegV (dblOfInt x.toInt) = dblOfInt v) ∧ (o = 30 → dblOfInt x.toInt = dblOfInt v) ∧
    (o = 31 → (riscv_f64Add 0#3 (dblOfInt x.toInt) (dblOfInt 1)).2 = dblOfInt v) ∧
    (o = 32 → (riscv_f64Sub 0#3 (dblOfInt x.toInt) (dblOfInt 1)).2 = dblOfInt v) := by
  have hx := toInt_exact x
  have he := unArith_exact h
  have h1 : Exact53 1 := by unfold Exact53; decide
  rcases unArith_some h with ⟨rfl, h0, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ => dblOfInt_neg _ hx h0, nofun, nofun, nofun⟩
  · exact ⟨nofun, fun _ => rfl, nofun, nofun⟩
  · exact ⟨nofun, nofun, fun _ => hF.add _ _ hx h1 he, nofun⟩
  · exact ⟨nofun, nofun, nofun, fun _ => hF.sub _ _ hx h1 he⟩

/-- The floating-point comparisons of the doubles of int32s are the int32 comparisons. -/
theorem FpExact.eq_i32 (hF : FpExact) (x y : BitVec 32) :
    (riscv_f64Eq (riscv_i32ToF64 0#3 x).2 (riscv_i32ToF64 0#3 y).2).2 = decide (x = y) := by
  rw [hF.cvt, hF.cvt, hF.eq _ _ (toInt_exact x) (toInt_exact y)]
  simp only [decide_eq_decide]; exact BitVec.toInt_inj
theorem FpExact.lt_i32 (hF : FpExact) (x y : BitVec 32) :
    (riscv_f64Lt (riscv_i32ToF64 0#3 x).2 (riscv_i32ToF64 0#3 y).2).2 = x.slt y := by
  rw [hF.cvt, hF.cvt, hF.lt _ _ (toInt_exact x) (toInt_exact y), Bool.eq_iff_iff]
  simp [BitVec.slt_iff_toInt_lt]
theorem FpExact.le_i32 (hF : FpExact) (x y : BitVec 32) :
    (riscv_f64Le (riscv_i32ToF64 0#3 x).2 (riscv_i32ToF64 0#3 y).2).2 = x.sle y := by
  rw [hF.cvt, hF.cvt, hF.le _ _ (toInt_exact x) (toInt_exact y), Bool.eq_iff_iff]
  simp [BitVec.sle_iff_toInt_le]

theorem cmpOp_range {op : Nat} {x y : BitVec 32} {c : Bool} (h : cmpOp op x y = some c) :
    19 ≤ op ∧ op ≤ 26 := by
  unfold cmpOp at h; repeat' split at h
  all_goals first | omega | simp at h

theorem cmpZ_range {op : Nat} {x y : Int} {c : Bool} (h : cmpZ op x y = some c) :
    19 ≤ op ∧ op ≤ 26 := by
  unfold cmpZ at h; repeat' split at h
  all_goals first | omega | simp at h

/-- On int32s, `cmpOp` is `cmpZ` of their values. -/
theorem cmpOp_toInt (op : Nat) (p q : BitVec 32) : cmpOp op p q = cmpZ op p.toInt q.toInt := by
  have e : ∀ p q : BitVec 32, (p.toInt = q.toInt) ↔ p = q := fun _ _ => BitVec.toInt_inj
  unfold cmpOp cmpZ
  repeat' split
  all_goals first
    | rfl
    | (simp only [Option.some.injEq, e]; by_cases h : p = q <;> simp [h])
    | (simp only [Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.slt_iff_toInt_lt,
        BitVec.sle_iff_toInt_le])
/-- The comparison on the int32s `a` and `b`, as `CmpRes`. -/
theorem CmpRes.of_int {op : Nat} {a b r : BitVec 64} (hI : IsInt a ∧ IsInt b)
    (h : FpExact → ∀ c, cmpOp op (lo32 a) (lo32 b) = some c → r = boolV c) : CmpRes op a b r :=
  fun hF _ _ hm hn c hc => h hF c (by rw [cmpOp_toInt, ← hm.int hI.1, ← hn.int hI.2]; exact hc)
theorem CmpDir.of_int {op : Nat} {a b : BitVec 64} {bb : Bool} (hI : IsInt a ∧ IsInt b)
    (h : FpExact → ∀ c, cmpOp op (lo32 a) (lo32 b) = some c → c = bb) : CmpDir op a b bb :=
  fun hF _ _ hm hn c hc => h hF c (by rw [cmpOp_toInt, ← hm.int hI.1, ← hn.int hI.2]; exact hc)

theorem bitOp_range {op : Nat} {x y w : BitVec 32} (h : bitOp op x y = some w) : 13 ≤ op ∧ op ≤ 17 := by
  unfold bitOp at h; repeat' split at h
  all_goals first | omega | simp at h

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

theorem Truthy.true_ : Truthy vTrue true := by
  unfold Truthy IsInt vTrue vFalse vNull vUndef; decide

theorem Truthy.false_ : Truthy vFalse false := by
  unfold Truthy IsInt vTrue vFalse vNull vUndef; decide

theorem NotRes.isBool {a r : BitVec 64} (h : NotRes a r) : IsBool r := by
  obtain ⟨b, -, rfl⟩ := h; cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem NotRes.true_ : NotRes vTrue vFalse := ⟨true, Truthy.true_, rfl⟩

theorem NotRes.false_ : NotRes vFalse vTrue := ⟨false, Truthy.false_, rfl⟩

/-- `NOT` of an int32: `true` iff it is zero. -/
theorem NotRes.int {a : BitVec 64} (h : IsInt a) :
    NotRes a (if lo32 a = 0 then vTrue else vFalse) := by
  refine ⟨decide (lo32 a ≠ 0), ?_, ?_⟩
  · refine ⟨fun e => absurd (e ▸ h) (by unfold IsInt vTrue; decide), fun e => absurd h ?_, fun _ => by simp⟩
    rcases e with rfl | rfl | rfl <;> simp only [IsInt, vFalse, vNull, vUndef] <;> decide
  · by_cases h0 : lo32 a = 0 <;> simp [h0]

theorem isBool_ite (b : Bool) : IsBool (if b then vTrue else vFalse) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A boolean with truthiness `b`. -/
theorem truthy_of (b : Bool) : Truthy (if b then vTrue else vFalse) b := by
  cases b
  · exact Truthy.false_
  · exact Truthy.true_
/-- A comparison followed by a conditional jump, for a comparison result `bb` that sends the jump
either way (the comparison's on int32s, given the floating-point facts). -/
theorem fused_steps {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : 19 ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE) (bb : Bool)
    (hd : CmpDir (fc.byte pc) a b bb) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩
      ⟨if bb = decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE) then fc.u16 (pc + 2) else pc + 4, ls, st⟩ :=
  .step (.binop (if bb then vTrue else vFalse) (by unfold Op.ADD; omega) h2
    ⟨fun _ => isBool_ite bb, fun _ _ _ hw => absurd (bitOp_range hw).2 (by omega),
      fun _ _ _ _ _ _ _ hv => absurd (arith_range hv).2 (by omega),
      fun hF _ _ ha hb c hc => by rw [hd hF _ _ ha hb c hc]; rfl⟩) (.single (.jmpIf (pc := pc + 1) bb hj (truthy_of bb)))
theorem fused_fall {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : 19 ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE)
    (hd : CmpDir (fc.byte pc) a b (!decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE))) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨pc + 4, ls, st⟩ := by
  have := fused_steps (cs := cs) (ls := ls) (st := st) (a := a) (b := b) h1 h2 hj
    (!decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE)) hd
  rwa [if_neg (by cases decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE) <;> decide)] at this
theorem fused_jump {fc : FnCode} {cs : List (BitVec 64)} {pc : Nat} {ls st : List (BitVec 64)} {a b : BitVec 64}
    (h1 : 19 ≤ fc.byte pc) (h2 : fc.byte pc ≤ Op.SNE)
    (hj : fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ fc.byte (pc + 1) = Op.JMP_IF_TRUE)
    (hd : CmpDir (fc.byte pc) a b (decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE))) :
    Steps fc cs ⟨pc, ls, st ++ [a, b]⟩ ⟨fc.u16 (pc + 2), ls, st⟩ := by
  have := fused_steps (cs := cs) (ls := ls) (st := st) (a := a) (b := b) h1 h2 hj
    (decide (fc.byte (pc + 1) = Op.JMP_IF_TRUE)) hd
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
