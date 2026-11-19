import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompIdent
import SafeJIT.Sep.Model.CompParse
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.PropIndex
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPPLoop`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
omit G HG in
theorem ExprOk.trans {e0 e1 e2 : Em} {opn : List (Nat × Nat)} {k k' : Nat} (h1 : ExprOk e0 e1 opn k)
    (h2 : ExprOk e1 e2 opn k') : ExprOk e0 e2 opn (k + k') :=
  ⟨h1.1.trans h2.1, h2.2.1, by rw [h2.2.2.1, h1.2.2.1]; omega, h2.2.2.2.1.trans h1.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩
omit LY J in
omit G HG in
theorem ExprOk.bump {e0 e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : ExprOk e0 e opn k) :
    ExprOk e0 { e with nics := e.nics + 1 } opn k := by
  obtain ⟨X, I, hs, hn, hp⟩ := h
  obtain ⟨I', X'⟩ := e.grow_inv I { e with nics := e.nics + 1 } rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨X.trans X', I', hs, hn, hp.trans (Or.inr ⟨rfl, fun h => h⟩)⟩
omit LY J in
omit G HG in
theorem u16l_le (n : Nat) : u16l (u16b n) ≤ n := by
  simp [u16l, u16b, BitVec.toNat_ofNat]; omega
omit LY J in
omit G HG in
theorem eff_prop (n : Nat) : effOf 41 [] = (1, 1) ∧ effOf Op.GET_PROP (u16b n) = (1, 1) ∧
    effOf Op.SET_PROP (u16b n) = (2, 1) := by
  refine ⟨by decide, ?_, ?_⟩ <;>
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL, Op.GET_PROP, Op.SET_PROP] <;> rfl
omit LY J in
/-- The arithmetic side of `LvOk`. -/
def LvC (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  i < 2 ^ 16 ∧ (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)
omit LY J in
omit G HG in
theorem LvOk.c {r : BitVec 64} {e : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i) : LvC e kd i :=
  h.2.2
omit J in
/-- The parser state but the tokens. -/
abbrev psRest (c s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)
omit J in
theorem pSt_eq {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊣⊢ cTk c src bs ∗ psRest c s e ls := .rfl
omit LY J in
omit G HG in
theorem nest_inc {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = BitVec.ofNat 32 (n + 1) := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 b + 1#64))) = b + 1#32 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega
omit LY J in
omit G HG in
theorem nest_dec {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (n + 1)) + 18446744073709551615#64))) = BitVec.ofNat 32 n := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (b + 1#32) + 18446744073709551615#64))) = b := by
    intro b; bv_decide
  have e : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e, k _ (by rw [BitVec.lt_def]; simp; omega)]
omit LY J in
omit G HG in
theorem inv_nc {e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : e.Inv opn) (hk : e.nconsts ≤ k) :
    ({ e with nconsts := k } : Em).Inv opn := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun pc hpc hd => ?_, a10, a11, a12, a13⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a9 pc hpc hd
  exact ⟨b1, b2, b3, b4, b5, b6, fun h => Nat.lt_of_lt_of_le (b7 h) hk, b8⟩
omit LY J in
omit G HG in
theorem ok_nc {e0 e : Em} {opn : List (Nat × Nat)} {j k : Nat} (h : ExprOk e0 e opn j) (hk : e.nconsts ≤ k) :
    ExprOk e0 { e with nconsts := k } opn j :=
  ⟨h.1.trans ⟨Nat.le_refl _, fun _ _ h => h, fun _ _ h => h, hk, Nat.le_refl _, Nat.le_refl _⟩,
    inv_nc h.2.1 hk, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
omit LY J in
omit G HG in
theorem eff_const (i : Nat) : effOf Op.CONST (Em.u16b i) = (0, 1) := by
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST]
omit J in
theorem csAt_len {s : Addr} {cs : List (BitVec 64)} {n : Nat} : csAt s cs n ⊢ ⌜cs.length ≤ 65535⌝ ∗ csAt s cs n := by
  iintro H
  unfold csAt csAt0
  icases H with ⟨⟨%p, %cap, %hc, A, B, C, D, #E⟩, I⟩
  isplitr
  · ipureintro; exact hc.2.2
  iframe I
  iexists p, cap
  iframe
  isplitr
  · ipureintro; exact hc
  iexact E

end SafeJIT.Sep
