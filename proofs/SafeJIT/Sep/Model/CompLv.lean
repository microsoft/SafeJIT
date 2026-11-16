import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompConst
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLv`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- The code `load_lv(c, lv)` emits for an lvalue of kind `kd` and index `i`. -/
def lvLoad (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then e.emitIns Op.GET_LOCAL 0 1 (Em.u16b i)
  else if kd = 2#32 then e.emitIns Op.GET_GLOBAL 0 1 (Em.u16b i)
  else if kd = 3#32 then e.emitIns Op.GET_ELEM 2 1 []
  else if kd = 4#32 then
    if i = 0 then e.emitOpEffect 41 1 1 else { e with nics := e.nics + 1 }.emitIns 43 1 1 (Em.u16b e.nics)
  else e
omit LY J in
/-- The code `store_lv(c, lv)` emits for an lvalue of kind `kd` (`1` to `4`) and index `i`. -/
def lvStore (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_LOCAL 1 0 (Em.u16b i)
  else if kd = 2#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_GLOBAL 1 0 (Em.u16b i)
  else if kd = 4#32 then { e with nics := e.nics + 1 }.emitIns 44 2 1 (Em.u16b e.nics)
  else e.emitIns Op.SET_ELEM 3 1 []
omit LY J in
omit G HG in
theorem emitIns_nc (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nconsts = e.nconsts := by
  simp [Em.emitIns_eq]
omit LY J in
omit G HG in
theorem emitIns_ni (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nics = e.nics := by
  simp [Em.emitIns_eq]
omit LY J in
omit G HG in
theorem lvLoad_nl (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nlocals = e.nlocals := by
  unfold lvLoad; repeat' split
  all_goals simp [Em.emitIns_eq, Em.emitOpEffect]
omit LY J in
omit G HG in
theorem lvLoad_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nconsts = e.nconsts := by
  unfold lvLoad; repeat' split
  all_goals simp [emitIns_nc, Em.emitOpEffect]
omit LY J in
omit G HG in
theorem lvLoad_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvLoad e kd i).nics = e.nics := by
  unfold lvLoad; repeat' split
  all_goals simp_all [emitIns_ni, Em.emitOpEffect]
omit LY J in
omit G HG in
theorem lvStore_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvStore e kd i).nconsts = e.nconsts := by
  unfold lvStore; repeat' split
  all_goals simp [emitIns_nc]
omit LY J in
omit G HG in
theorem lvStore_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvStore e kd i).nics = e.nics := by
  unfold lvStore; repeat' split
  all_goals simp_all [emitIns_ni]
omit J in
/-- The constants and inline caches of the `FnState` at `s` for the emitter `e`. -/
def lvCs (s : Addr) (e : Em) : IP := iprop(∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics)
omit J in
theorem lvCs_mono {s : Addr} {e e' : Em} (h1 : e'.nconsts = e.nconsts) (h2 : e'.nics = e.nics) :
    lvCs s e ⊢ lvCs s e' := by
  unfold lvCs; rw [h1, h2]
omit J in
/-- An lvalue of kind `4` (`LV_PROP`) names an interned property. -/
def lvPN (kd : BitVec 32) (i : Nat) : IP := iprop(⌜kd ≠ 4#32⌝ ∨ propName i)

end SafeJIT.Sep
