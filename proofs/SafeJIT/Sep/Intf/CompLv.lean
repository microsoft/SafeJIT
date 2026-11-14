import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompProp

/-! The interface of `SafeJIT.Sep.CompLv`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The code `load_lv(c, lv)` emits for an lvalue of kind `kd` and index `i`. -/
def lvLoad (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then e.emitIns Op.GET_LOCAL 0 1 (Em.u16b i)
  else if kd = 2#32 then e.emitIns Op.GET_GLOBAL 0 1 (Em.u16b i)
  else if kd = 3#32 then e.emitIns Op.GET_ELEM 2 1 []
  else if kd = 4#32 then
    if i = 0 then e.emitOpEffect 41 1 1 else { e with nics := e.nics + 1 }.emitIns 43 1 1 (Em.u16b e.nics)
  else e
/-- The code `store_lv(c, lv)` emits for an lvalue of kind `kd` (`1` to `4`) and index `i`. -/
def lvStore (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_LOCAL 1 0 (Em.u16b i)
  else if kd = 2#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_GLOBAL 1 0 (Em.u16b i)
  else if kd = 4#32 then { e with nics := e.nics + 1 }.emitIns 44 2 1 (Em.u16b e.nics)
  else e.emitIns Op.SET_ELEM 3 1 []
omit G HG in
theorem emitIns_nc (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nconsts = e.nconsts := by
  simp [Em.emitIns_eq]
omit G HG in
theorem emitIns_ni (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nics = e.nics := by
  simp [Em.emitIns_eq]
omit G HG in
theorem lvLoad_nl (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nlocals = e.nlocals := by
  unfold lvLoad; repeat' split
  all_goals simp [Em.emitIns_eq, Em.emitOpEffect]
omit G HG in
theorem lvLoad_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nconsts = e.nconsts := by
  unfold lvLoad; repeat' split
  all_goals simp [emitIns_nc, Em.emitOpEffect]
omit G HG in
theorem lvLoad_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvLoad e kd i).nics = e.nics := by
  unfold lvLoad; repeat' split
  all_goals simp_all [emitIns_ni, Em.emitOpEffect]
omit G HG in
theorem lvStore_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvStore e kd i).nconsts = e.nconsts := by
  unfold lvStore; repeat' split
  all_goals simp [emitIns_nc]
omit G HG in
theorem lvStore_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvStore e kd i).nics = e.nics := by
  unfold lvStore; repeat' split
  all_goals simp_all [emitIns_ni]
/-- The constants and inline caches of the `FnState` at `s` for the emitter `e`. -/
def lvCs (s : Addr) (e : Em) : IP := iprop(∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics)
theorem lvCs_mono {s : Addr} {e e' : Em} (h1 : e'.nconsts = e.nconsts) (h2 : e'.nics = e.nics) :
    lvCs s e ⊢ lvCs s e' := by
  unfold lvCs; rw [h1, h2]
/-- An lvalue of kind `4` (`LV_PROP`) names an interned property. -/
def lvPN (kd : BitVec 32) (i : Nat) : IP := iprop(⌜kd ≠ 4#32⌝ ∨ propName i)
/-- The registers `load_lv`/`store_lv` keep (all callee-saved ones but `ra`, `sp`, `s0`, `s1`). -/
def LvP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → v k = x k
omit G HG in
theorem lvP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : LvP x v)
    (hj : j ∈ [1, 2, 8, 9] ∨ j ∈ callerSaved) : LvP x (updX v j w) := by
  intro k hk a1 a2 a8 a9
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9
macro "lv_tac" : tactic => `(tactic| ((repeat (refine lvP_upd ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ => rfl))
/-- The continuation of `load_lv`/`store_lv` on an lvalue that is not a property. -/
abbrev lvK0 (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `load_lv(c, lv)` (`40001650`), with `lv` of kind `kd` and index `i` in `a1`. -/
spec_theorem load_lv_spec0 {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : kd = 3#32 → 2 ≤ e.sp) (k4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvK0 x f fa s (lvLoad e kd i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }}

/-- `store_lv(c, lv)` (`40001470`), with `lv` of kind `kd` and index `i` in `a1`: a syntax error
unless `kd` is `1`, `2` or `3`. -/
spec_theorem store_lv_spec0 {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (h1 : 1 ≤ e.sp) (h3 : kd = 3#32 → 3 ≤ e.sp) (k4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvK0 x f fa s (lvStore e kd i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }}

/-- The continuation of `load_lv`/`store_lv`. -/
abbrev lvK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `load_lv(c, lv)` (`400017d8`) on a property lvalue (`LV_PROP`, kind `4`). -/
spec_theorem load_lv_prop {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 4#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvLoad e 4#32 i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }}

/-- `store_lv(c, lv)` (`400015f8`) on a property lvalue (`LV_PROP`, kind `4`): a syntax error for
`.length`. -/
spec_theorem store_lv_prop {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 4#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvStore e 4#32 i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }}

/-- `load_lv(c, lv)` (`400017d8`), with `lv` of kind `kd` and index `i` in `a1`. -/
spec_theorem load_lv_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : kd = 3#32 → 2 ≤ e.sp) (hp4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvLoad e kd i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }}

/-- `store_lv(c, lv)` (`400015f8`), with `lv` of kind `kd` and index `i` in `a1`: a syntax error
unless `kd` is `1` to `4` (and for `.length`). -/
spec_theorem store_lv_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (h1 : 1 ≤ e.sp) (h3 : kd = 3#32 → 3 ≤ e.sp) (h4 : kd = 4#32 → 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvStore e kd i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
