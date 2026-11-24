import SafeJIT.RV.Jit.Model
import Std.Tactic.Do
open Std.Do SafeJIT.Jit
set_option mvcgen.warning false

/-!
# The local types after the checks of the loop facts

`checkOne l t` sets the type of local `l` to `t`, and changes nothing else of the type state.
-/

namespace SafeJIT.Jit

attribute [local spec] ADD SUB XOR ADDI SLTIU SLLI SRLI LD LWU len

namespace LK
variable (lt : List Nat)

macro "lk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta))

theorem put_spec (w : W) :
    ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (put w : JM Unit) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [put] <;> lk
attribute [local spec] put_spec
theorem fail_spec : ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [fail] <;> lk
attribute [local spec] fail_spec
theorem branchFwd_spec (f a b) :
    ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (branchFwd f a b) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [branchFwd] <;> lk
attribute [local spec] branchFwd_spec
theorem LI_spec (rd : Nat) (v : Int) : ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen <;> lk
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen [LUI, ADDIW] <;> lk
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> lk
attribute [local spec] LI_spec
theorem LDX_spec (rd b off) : ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (LDX rd b off) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [LDX] <;> lk
attribute [local spec] LDX_spec
theorem deoptIf_spec (f a b) : ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (deoptIf f a b) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [deoptIf] <;> lk
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜s.ltype = lt⌝⦄ := by
  mvcgen [loadLocal] <;> lk
attribute [local spec] deoptIf_spec loadLocal_spec

theorem checkOne_spec (l t) :
    ⦃fun _ s => ⌜s.ltype = lt⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜s.ltype = lt.set l t⌝⦄ := by
  mvcgen [checkOne] <;> lk

end LK

/-! `checkFacts` keeps the stack types and the pending state. -/
namespace FK
variable (a : List Nat) (b : List Int) (c : Nat) (pk : List Nat) (pa : List (BitVec 64))

macro "fk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta))

theorem put_spec (w : W) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (put w : JM Unit)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [put] <;> fk
attribute [local spec] put_spec
theorem fail_spec : ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄
    (fail : JM Unit) ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [fail] <;> fk
attribute [local spec] fail_spec
theorem branchFwd_spec (f x y) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (branchFwd f x y)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [branchFwd] <;> fk
attribute [local spec] branchFwd_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (LI rd v)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen <;> fk
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen [LUI, ADDIW] <;> fk
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> fk
attribute [local spec] LI_spec
theorem LDX_spec (rd r off) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (LDX rd r off)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [LDX] <;> fk
attribute [local spec] LDX_spec
theorem deoptIf_spec (f x y) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (deoptIf f x y)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [deoptIf] <;> fk
theorem loadLocal_spec (r l) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (loadLocal r l)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [loadLocal] <;> fk
attribute [local spec] deoptIf_spec loadLocal_spec
theorem checkOne_spec (l t) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (checkOne l t)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [checkOne] <;> fk
attribute [local spec] checkOne_spec
theorem checkN_spec (f l n) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (checkN f l n)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> fk
  | succ n ih => mvcgen [checkN, ih] <;> fk
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) :
    ⦃fun _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ (checkFacts f)
    ⦃⇓ _ _ s => ⌜s.stype = a ∧ s.ssrc = b ∧ s.pb = c ∧ s.pkind = pk ∧ s.parg = pa⌝⦄ := by
  mvcgen [checkFacts] <;> fk

end FK
end SafeJIT.Jit
