import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompConst
import SafeJIT.Sep.Model.CompInc
import SafeJIT.Sep.Model.CompLocals
import SafeJIT.Sep.Model.CompTok
import SafeJIT.Sep.Model.Globals
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompParse`, shared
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
omit J in
/-- The expression parser's state at the compiler `c`: the tokens, `c->fs = s`, and the
`FnState` at `s` with the emitter `e`, its constants, and the locals `ls` (`e.nlocals` slots). -/
def pSt (c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(cTk c src bs ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)
omit LY J in
/-- `c->nesting = n`. -/
abbrev nestAt (c : Addr) (n : Nat) : IP := ptsN (c + 136#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n)
omit LY J in
/-- The native stack (in words) `parse_prec_inner` needs at nesting `n`: a `parse_prec_inner`
frame (`24` words), a `primary_postfix` frame (`20` words), and the `object_literal` and
`parse_prec` frames (`10` words) per level up to `1000`, and room for the leaves. -/
def ppW (n : Nat) : Nat := 54 * (1001 - n) + 260
omit LY J in
/-- What an expression leaves: `e'` extends `e`, keeps the invariant with the open jumps `opn`,
and has `k` more values on the stack; `emit_pop`'s first peephole is safe unless `k = 0`. -/
def ExprOk (e e' : Em) (opn : List (Nat × Nat)) (k : Nat) : Prop :=
  e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp + k ∧ e'.nlocals = e.nlocals ∧ e.PS e'
omit LY J in
/-- The stack effect of loading an lvalue of kind `kd`. -/
def lvW (kd : BitVec 32) : Nat := if kd = 0#32 then 1 else if kd = 3#32 then 2 else if kd = 4#32 then 1 else 0
omit LY J in
/-- The lvalue `primary_postfix` returns in `a0`: kind `kd` and index `i`, valid for `e`. -/
def LvOk (r : BitVec 64) (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  r.extractLsb' 0 32 = kd ∧ r.extractLsb' 32 32 = BitVec.ofNat 32 i ∧ i < 2 ^ 16 ∧
    (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)
omit LY J in
omit G HG in
theorem ppW_succ {n : Nat} (h : n ≤ 1000) : ppW (n + 1) + 54 = ppW n := by unfold ppW; omega
omit LY J in
omit G HG in
theorem ppW_ge (n : Nat) : 260 ≤ ppW n := by unfold ppW; omega
omit LY J in
/-- The callee-saved FP registers but `fs0` are kept. -/
def FB (f g : Nat → BitVec 64) : Prop := ∀ r, (r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → g r = f r
omit LY J in
omit G HG in
theorem FB.keep {f g g' : Nat → BitVec 64} (h : FB f g) (h' : FKeep g g') : FB f g' :=
  fun r hr => (h' r (by omega)).trans (h r hr)
omit LY J in
omit HG in
theorem pp_unframe (s : Addr) : slots (s - 160) 20 ⊢
    tokW (s - 160) ∗ (∃ a, sv (s - 112) a) ∗ slots (s - 104) 2 ∗ (∃ a, sv (s - 88) a) ∗
      (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗
      (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 160) (b := s - 112) 6 14 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe H6
  ihave ⟨H1, H⟩ := (slots_split (a := s - 112) (b := s - 104) 1 13 (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (slots_split (a := s - 104) (b := s - 88) 2 11 (by bv_omega)).1 $$ H
  ihave ⟨H3, H⟩ := (slots_split (a := s - 88) (b := s - 80) 1 10 (by bv_omega)).1 $$ H
  ihave ⟨H4, H⟩ := (slots_split (a := s - 80) (b := s - 72) 1 9 (by bv_omega)).1 $$ H
  iframe H2
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega, show s - 48 + 8 = s - 40 by bv_omega,
    show s - 40 + 8 = s - 32 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega,
    show s - 24 + 8 = s - 16 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H1, -⟩ := H1
  ihave ⟨H3, -⟩ := H3
  ihave ⟨H4, -⟩ := H4
  ihave ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, -⟩ := H
  iframe
omit LY J in
omit G HG in
theorem ppW_le (n : Nat) : ppW n ≤ 54 * 1001 + 260 := by unfold ppW; omega

end SafeJIT.Sep
