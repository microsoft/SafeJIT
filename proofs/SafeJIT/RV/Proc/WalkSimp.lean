import LeanRV64D
import SafeJIT.Proc.WalkSimpAttr

/-! Rewrites that put Sail bit-vector idioms into a form `bv_decide` handles.
Used by the `twalk` discharger. -/

namespace SafeJIT.Proc
open LeanRV64D LeanRV64D.Functions

@[twalk_simp] theorem access_eq_extractLsb' {w : Nat} (x : BitVec w) (i : Nat) :
    Sail.BitVec.access x i = x.extractLsb' i 1 := by
  ext j hj
  have : j = 0 := by omega
  subst this
  simp [Sail.BitVec.access, BitVec.getElem_extractLsb']
  by_cases h : i < w
  · simp [getElem!_pos, h, BitVec.getLsbD_eq_getElem]
  · simp [getElem!_neg, h, BitVec.getLsbD_of_ge, Nat.le_of_not_lt h]

@[twalk_simp] theorem is_aligned_vaddr_eq (a : BitVec 64) (w : Nat) :
    is_aligned_vaddr (.Virtaddr a) w = decide (a.toNat % w = 0) := by
  simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  omega

@[twalk_simp] theorem is_aligned_paddr_eq (a : BitVec 64) (w : Nat) :
    is_aligned_paddr (.Physaddr a) w = decide (a.toNat % w = 0) := by
  simp [is_aligned_paddr, Sail.BitVec.toNatInt]
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  omega

@[twalk_simp] theorem bits_of_virtaddr_Virtaddr (a : BitVec 64) :
    bits_of_virtaddr (.Virtaddr a) = a := rfl

@[twalk_simp] theorem bits_of_physaddr_Physaddr (a : BitVec 64) :
    bits_of_physaddr (.Physaddr a) = a := rfl

theorem id_pure_eq {α} (a : α) : (pure a : Id α) = a := rfl

theorem vector_getElem_int {α n} (v : Vector α n) (i : Int) (h) : v[i]'h = v[i.toNat]'h := rfl

/-- Unroll `from_bytes_le ∘ bitvec_to_vecbytes` at a concrete width. -/
local macro "bytes_roundtrip" : tactic => `(tactic| (
  simp only [from_bytes_le, Sail.bitvec_to_vecbytes, forIn, ForIn'.forIn', IntRange.forIn', Id.run]
  repeat (rw [IntRange.forIn'.loop]
          simp (config := {decide := true}) only [Membership.mem, dite_true, dite_false, pure_bind])
  simp (config := {decide := true}) [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.slice, id_pure_eq, vector_getElem_int]
  all_goals bv_decide))

/-! Memory accesses go through bytes: `from_bytes_le (Sail.bitvec_to_vecbytes x) = x`. -/
@[twalk_simp] theorem from_bytes_le_to_vecbytes_1 (x : BitVec 8) :
    from_bytes_le (n := 1) (Sail.bitvec_to_vecbytes x) = x := by bytes_roundtrip
@[twalk_simp] theorem from_bytes_le_to_vecbytes_2 (x : BitVec 16) :
    from_bytes_le (n := 2) (Sail.bitvec_to_vecbytes x) = x := by bytes_roundtrip
@[twalk_simp] theorem from_bytes_le_to_vecbytes_4 (x : BitVec 32) :
    from_bytes_le (n := 4) (Sail.bitvec_to_vecbytes x) = x := by bytes_roundtrip
@[twalk_simp] theorem from_bytes_le_to_vecbytes_8 (x : BitVec 64) :
    from_bytes_le (n := 8) (Sail.bitvec_to_vecbytes x) = x := by bytes_roundtrip

theorem array_foldl_full {α β} (f : β → α → β) (i : β) (as : Array α) (n : Nat) (h : as.size = n) :
    as.foldl f i 0 n = as.toList.foldl f i := by subst h; simp

/-- Unroll `vecbytes_to_bitvec ∘ to_bytes_le` at a concrete width. -/
local macro "bytes_roundtrip'" : tactic => `(tactic| (
  simp only [to_bytes_le, Sail.vecbytes_to_bitvec, forIn, ForIn'.forIn', IntRange.forIn', Id.run]
  repeat (rw [IntRange.forIn'.loop]
          simp (config := {decide := true}) only [Membership.mem, dite_true, dite_false, pure_bind])
  simp (config := {decide := true}) [Vector.foldl, Sail.BitVec.extractLsb, Sail.vectorUpdate, Sail.vectorInit,
    id_pure_eq, vector_getElem_int, array_foldl_full, Array.size_setIfInBounds, Array.size_replicate,
    Array.toList_setIfInBounds, Array.toList_replicate, List.replicate, List.set, List.foldl]
  bv_decide))

/-! Stores go through bytes: `vecbytes_to_bitvec (to_bytes_le x) = x`. -/
@[twalk_simp] theorem vecbytes_to_bitvec_to_bytes_le_1 (x : BitVec 8) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 1) x) = x := by bytes_roundtrip'
@[twalk_simp] theorem vecbytes_to_bitvec_to_bytes_le_2 (x : BitVec 16) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 2) x) = x := by bytes_roundtrip'
@[twalk_simp] theorem vecbytes_to_bitvec_to_bytes_le_4 (x : BitVec 32) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 4) x) = x := by bytes_roundtrip'
set_option maxHeartbeats 1000000 in
@[twalk_simp] theorem vecbytes_to_bitvec_to_bytes_le_8 (x : BitVec 64) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 8) x) = x := by bytes_roundtrip'

@[twalk_simp] theorem zero_extend_self {w : Nat} (a : BitVec w) :
    zero_extend (m := w) a = a := by
  simp [zero_extend, Sail.BitVec.zeroExtend]

@[twalk_simp] theorem zopz0zIzJ_u_eq {k : Nat} (x y : BitVec k) :
    zopz0zIzJ_u x y = decide (x ≤ y) := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt, BitVec.le_def]

@[twalk_simp] theorem to_bits_eq {l : Nat} (n : Nat) : to_bits (l := l) n = BitVec.ofNat l n := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits, Sail.get_slice_int]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ l))

@[twalk_simp] theorem toNatInt_eq {w : Nat} (x : BitVec w) :
    Sail.BitVec.toNatInt x = (x.toNat : Int) := rfl

@[twalk_simp] theorem natCast_tmod_natCast (a b : Nat) :
    (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

@[twalk_simp] theorem regval_from_reg_eq (x : BitVec 64) : regval_from_reg x = x := rfl
@[twalk_simp] theorem regval_into_reg_eq (x : BitVec 64) : regval_into_reg x = x := rfl
@[twalk_simp] theorem not_eq (b : Bool) : LeanRV64D.not b = !b := rfl

@[twalk_simp] theorem sign_extend_eq {k m : Nat} (v : BitVec k) :
    sign_extend (m := m) v = v.signExtend m := rfl

@[twalk_simp] theorem pm_transform_PA_zero (a : BitVec 64) :
    pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
  simp only [pm_transform_PA, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
    virtaddr.Virtaddr.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb, BitVec.extractLsb', Functions.xlen]

@[twalk_simp] theorem addInt_eq {w : Nat} (x : BitVec w) (i : Int) :
    Sail.BitVec.addInt x i = x + BitVec.ofInt w i := rfl
@[twalk_simp] theorem subInt_eq {w : Nat} (x : BitVec w) (i : Int) :
    Sail.BitVec.subInt x i = x - BitVec.ofInt w i := rfl

@[twalk_simp] theorem updateSubrange_eq {w : Nat} (x : BitVec w) (hi lo : Nat)
    (y : BitVec (hi - lo + 1)) :
    Sail.BitVec.updateSubrange x hi lo y = Sail.BitVec.updateSubrange' x lo _ y := rfl
@[twalk_simp] theorem updateSubrange'_eq {w : Nat} (x : BitVec w) (start len : Nat) (y : BitVec len) :
    Sail.BitVec.updateSubrange' x start len y =
      ((~~~(((BitVec.allOnes len).zeroExtend w) <<< start)) &&& x) ||| ((y.zeroExtend w) <<< start) := rfl

@[twalk_simp] theorem update_eq {w : Nat} (x : BitVec w) (n : Nat) (b : BitVec 1) :
    Sail.BitVec.update x n b = Sail.BitVec.updateSubrange' x n 1 b := rfl

/-! Instruction fields: extraction from a concatenation. -/

@[twalk_simp] theorem bv_extractLsb_eq {w : Nat} (x : BitVec w) (hi lo : Nat) :
    x.extractLsb hi lo = x.extractLsb' lo (hi - lo + 1) := rfl
attribute [twalk_simp] BitVec.extractLsb'_append_eq_of_add_le BitVec.extractLsb'_append_eq_of_le
  BitVec.extractLsb'_eq_self BitVec.setWidth_eq BitVec.zero_or BitVec.zero_and BitVec.not_allOnes
  BitVec.shiftLeft_zero BitVec.setWidth_setWidth_of_le BitVec.zeroExtend_eq_setWidth

@[twalk_simp 1100] theorem updateSubrange_full {w : Nat} (x : BitVec w) (hi : Nat)
    (y : BitVec (hi - 0 + 1)) (h : hi + 1 = w) :
    Sail.BitVec.updateSubrange x hi 0 y = y.setWidth w := by
  subst h
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Nat.sub_zero,
    BitVec.shiftLeft_zero, BitVec.setWidth_eq]
  ext i hi
  simp

theorem bv_umod_eq_zero {w : Nat} (a b : BitVec w) :
    a % b = 0#w ↔ a.toNat % b.toNat = 0 := by
  simp [BitVec.toNat_eq, BitVec.toNat_umod]

theorem bv_umod_eq_zero' {w : Nat} (a b : BitVec w) :
    a % b = 0 ↔ a.toNat % b.toNat = 0 := bv_umod_eq_zero a b

end SafeJIT.Proc

namespace SafeJIT.Proc.WalkSimprocs
open Lean Meta Simp

/-- Value of a closed natural-number term (by `evalNat`, else the kernel). -/
def natVal? (n : Expr) : MetaM (Option Nat) := do
  let n ← instantiateMVars n
  if let some k ← (evalNat n).run then return some k
  if n.hasFVar || n.hasMVar then return none
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) n with
  | .ok (.lit (.natVal k)) => return some k
  | .ok r => return if r.isConstOf ``Nat.zero then some 0 else none
  | .error _ => return none

/-- Literal width of a `BitVec n` type. -/
def bvWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR (← instantiateMVars ty)
  let_expr BitVec n := ty | return none
  natVal? n

/-- `extractLsb' start len (xhi ++ xlo)` with literal widths: select the side
containing the field, or drop the extraction if it is the whole vector. -/
simproc [twalk_simp] extractAppend (BitVec.extractLsb' _ _ _) := fun e => do
  let_expr BitVec.extractLsb' _ start len x := e | return .continue
  let some s ← natVal? start | return .continue
  let some l ← natVal? len | return .continue
  let some n ← bvWidth? (← inferType x) | return .continue
  if s == 0 && l == n then
    let pf ← mkAppOptM ``BitVec.extractLsb'_eq_self #[none, some x]
    return .visit { expr := x, proof? := some (← mkExpectedTypeHint pf (← mkEq e x)) }
  let_expr HAppend.hAppend tx ty _ _ xhi xlo := x | return .continue
  let some v ← bvWidth? tx | return .continue
  let some w ← bvWidth? ty | return .continue
  if s + l ≤ w then
    let h ← mkDecideProof (← mkLE (mkNatLit (s + l)) (mkNatLit w))
    let pf := mkAppN (mkConst ``BitVec.extractLsb'_append_eq_of_add_le)
      #[mkNatLit v, mkNatLit w, xhi, xlo, mkNatLit s, mkNatLit l, h]
    let rhs := mkAppN (mkConst ``BitVec.extractLsb') #[mkNatLit w, mkNatLit s, mkNatLit l, xlo]
    return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }
  if w ≤ s then
    let h ← mkDecideProof (← mkLE (mkNatLit w) (mkNatLit s))
    let pf := mkAppN (mkConst ``BitVec.extractLsb'_append_eq_of_le)
      #[mkNatLit v, mkNatLit w, xhi, xlo, mkNatLit s, mkNatLit l, h]
    let rhs := mkAppN (mkConst ``BitVec.extractLsb') #[mkNatLit v, mkNatLit (s - w), mkNatLit l, xhi]
    return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }
  return .continue

/-- `setWidth n x` where `x`'s width evaluates to `n`. -/
simproc [twalk_simp] setWidthSame (BitVec.setWidth _ _) := fun e => do
  let_expr BitVec.setWidth _ n x := e | return .continue
  let some k ← natVal? n | return .continue
  let some m ← bvWidth? (← inferType x) | return .continue
  unless k == m do return .continue
  let pf := mkApp2 (mkConst ``BitVec.setWidth_eq) (mkNatLit k) x
  return .visit { expr := x, proof? := some (← mkExpectedTypeHint pf (← mkEq e x)) }

/-- `updateSubrange x hi 0 y` covering all of `x`. -/
simproc [twalk_simp] updateSubrangeFull (Sail.BitVec.updateSubrange _ _ 0 _) := fun e => do
  let_expr Sail.BitVec.updateSubrange w x hi _ y := e | return .continue
  let some h ← natVal? hi | return .continue
  let some n ← natVal? w | return .continue
  unless h + 1 == n do return .continue
  let pf ← mkAppM ``SafeJIT.Proc.updateSubrange_full
    #[x, hi, y, ← mkDecideProof (← mkEq (mkNatLit (h+1)) (mkNatLit n))]
  let yt ← whnfR (← inferType y)
  unless yt.isAppOfArity ``BitVec 1 do return .continue
  let yw := yt.appArg!
  let rhs := mkApp3 (mkConst ``BitVec.setWidth) yw w y
  return .visit { expr := rhs, proof? := some pf }

theorem bv_forall_of_lt {w : Nat} {P : BitVec w → Prop}
    (h : ∀ n, n < 2 ^ w → P (BitVec.ofNat w n)) (x : BitVec w) : P x := by
  have := h x.toNat x.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A `Bool`-valued model function (`LeanRV64D…`) of one small symbolic bit-vector
`x`: replace it by the explicit `x == v₁ || …` over the values it accepts,
computed by evaluation and proved by `decide` over all `2^w` inputs. -/
simproc [twalk_simp] boolPredEnum (_) := fun e => do
  unless e.isApp && e.hasFVar && !e.hasLooseBVars && !e.hasMVar do return .continue
  let .const fn _ := e.getAppFn | return .continue
  unless (`LeanRV64D).isPrefixOf fn do return .continue
  let x := e.appArg!
  let some w ← bvWidth? (← inferType x) | return .continue
  unless w ≤ 7 && x.hasFVar do return .continue
  unless (← whnfR (← inferType e)).isConstOf ``Bool do return .continue
  let f := e.appFn!
  if f.hasFVar then return .continue
  let env ← getEnv
  let mut accepted : Array Nat := #[]
  for n in [0:2^w] do
    let v := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
    match Lean.Kernel.whnf env (← getLCtx) (mkApp f v) with
    | .ok r =>
      if r.isConstOf ``Bool.true then accepted := accepted.push n
      else unless r.isConstOf ``Bool.false do return .continue
    | .error _ => return .continue
  let bvTy := mkApp (mkConst ``BitVec) (mkNatLit w)
  let rhsOf (y : Expr) : MetaM Expr := do
    let mut acc := mkConst ``Bool.false
    for n in accepted.reverse do
      let v := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
      let t ← mkAppOptM ``BEq.beq #[bvTy, none, y, v]
      acc ← if acc.isConstOf ``Bool.false then pure t else mkAppM ``or #[t, acc]
    return acc
  let P ← withLocalDeclD `y bvTy fun y => do
    mkLambdaFVars #[y] (← mkEq (mkApp f y) (← rhsOf y))
  let hyp ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let lt ← mkAppM ``LT.lt #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w]]
    mkForallFVars #[n] (← mkArrow lt (P.beta #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) n]))
  let hpf ← mkDecideProof hyp
  let pf ← mkAppOptM ``bv_forall_of_lt #[mkNatLit w, P, hpf, x]
  let rhs ← rhsOf x
  return .visit { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

end SafeJIT.Proc.WalkSimprocs
