import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompLv
import SafeJIT.Sep.Model.CompPop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompInc`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

namespace Em
section
variable (e : Em)
omit LY J in
theorem emitIns_maxSp (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).maxSp = max e.maxSp (e.sp - pops + pushes) := by
  simp [emitIns_eq]
end

end Em

namespace Em
section
variable (e : Em)
omit LY J in
theorem emitIns_sp (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).sp = e.sp - pops + pushes := by
  simp [emitIns_eq]
end

end Em

namespace Em
section
variable (e : Em)
omit LY J in
theorem emitIns_nl (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nlocals = e.nlocals := by
  simp [emitIns_eq]
end

end Em

namespace Em
section
variable (e : Em)
omit LY J in
/-- `emitIns_inv`, with the bounds on the length and the depth taken from the result. -/
theorem emitIns_inv' {opn : List (Nat × Nat)} (hI : e.Inv opn) {op pops pushes : Nat}
    {args : List (BitVec 8)} (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (pops, pushes))
    (hpops : pops ≤ e.sp) (hm : (e.emitIns op pops pushes args).maxSp ≤ 30000)
    (hL : (e.emitIns op pops pushes args).len ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics := by nprop) :
    (e.emitIns op pops pushes args).Inv opn ∧ e.Ext (e.emitIns op pops pushes args) := by
  rw [emitIns_maxSp] at hm
  rw [eI_len] at hL
  exact e.emitIns_inv hI hop hnj hargs heff hpops (by omega) (by unfold opSize; omega) hc hl hg hp
end

end Em

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
/-- The code of postfix `x++`/`x--` (`b = 1`/`0`) on a local or global before its `emit_pop`. -/
def incPre (e : Em) (kd : BitVec 32) (i b : Nat) : Em :=
  lvStore ((((lvLoad e kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
/-- The code `increment(c, lv, b, pre)` emits for an lvalue of kind `kd` (`1` to `4`) and
index `i`. -/
noncomputable def incr (e : Em) (kd : BitVec 32) (i b : Nat) (pre : Bool) : Em :=
  if kd = 3#32 then
    if pre then lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i
    else (lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect (31 + b) 1 1
  else if kd = 4#32 then
    if pre then lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i
    else (lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect (31 + b) 1 1
  else if pre then lvStore ((lvLoad e kd i).emitOpEffect (32 - b) 1 1) kd i
  else (incPre e kd i b).emitPop
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit G HG in
theorem ee_ins (e : Em) (op po pu : Nat) : e.emitOpEffect op po pu = e.emitIns op po pu [] := rfl
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit G HG in
open Classical in
theorem emitPop_nc (e : Em) : e.emitPop.nconsts = e.nconsts := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_nc _ _ _ _ _
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit G HG in
open Classical in
theorem emitPop_ni (e : Em) : e.emitPop.nics = e.nics := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_ni _ _ _ _ _
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit G HG in
theorem eff_u16 (i : Nat) :
    effOf Op.GET_LOCAL (Em.u16b i) = (0, 1) ∧ effOf Op.GET_GLOBAL (Em.u16b i) = (0, 1) ∧
    effOf Op.SET_LOCAL (Em.u16b i) = (1, 0) ∧ effOf Op.SET_GLOBAL (Em.u16b i) = (1, 0) := by
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL]
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit G HG in
theorem eff_ops (b : Nat) (hb : b ≤ 1) :
    effOf 30 [] = (1, 1) ∧ effOf 2 [] = (1, 2) ∧ effOf 3 [] = (2, 4) ∧ effOf 39 [] = (2, 1) ∧
    effOf 40 [] = (3, 1) ∧ effOf (32 - b) [] = (1, 1) ∧ effOf (31 + b) [] = (1, 1) ∧
    32 - b < Op.COUNT ∧ ¬ IsJmp (32 - b) ∧ opArgBytes (32 - b) = 0 ∧
    31 + b < Op.COUNT ∧ ¬ IsJmp (31 + b) ∧ opArgBytes (31 + b) = 0 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
theorem emAt_ok {s : Addr} {e : Em} : emAt s e ⊢ ⌜e.len ≤ 65535 ∧ e.maxSp ≤ 30000⌝ ∗ emAt s e := by
  iintro HE
  ihave ⟨%hl, Hl, K⟩ := emAt_len $$ HE
  ihave HE := K $$ Hl
  unfold emAt
  icases HE with ⟨%hb, HB⟩
  isplitr
  · ipureintro; exact ⟨by omega, hb.2.1⟩
  isplitr
  · ipureintro; exact hb
  iexact HB
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
omit HG in
theorem slots_join {a b : Addr} (k j n : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn : k + j = n) :
    ⊢ slots a k -∗ slots b j -∗ slots a n := by
  subst hn
  iintro H1 H2
  iapply (slots_split k j hb).2
  iframe
end

section
variable [G : EngineGS] [HG : HeapGS]
omit LY J in
/-- The bounds `increment` checks on the way that its final state may not imply: the code of a
postfix `x++`/`x--` before the peephole of its `emit_pop`. -/
def IncB (e : Em) (kd : BitVec 32) (i b : Nat) (pre : Bool) : Prop :=
  pre = false → kd ≠ 3#32 → kd ≠ 4#32 → (incPre e kd i b).len ≤ 65535 ∧ (incPre e kd i b).maxSp ≤ 30000
end


end SafeJIT.Sep
