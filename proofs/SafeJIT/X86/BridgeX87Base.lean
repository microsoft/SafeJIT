import SafeJIT.X86.BridgeCcBase
import SafeJIT.X86.BridgeSseBase

/-! Shared helpers for the bridge lemmas of x87 instructions. The register
stack is described relative to the top-of-stack field `TOP = sw[13:11]`:
`ST(i)` lives in physical slot `x87Phys f i = TOP + i (mod 8)`, whose tag is
`tw[2p+1:2p]` (`3` = empty). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

def x87Top (f : Regs) : BitVec 3 := (f .x87_sw).extractLsb' 11 3
def x87Phys (f : Regs) (i : BitVec 3) : Nat := (x87Top f + i).toNat
/-- `ST(i)`. -/
def x87St (f : Regs) (i : BitVec 3) : BitVec 80 := (f .x87_ST)[x87Phys f i]!
/-- The tag of physical slot `p`. -/
def x87Tag (f : Regs) (p : Nat) : BitVec 2 := ((f .x87_tw) >>> (2 * p)).extractLsb' 0 2

theorem to_bits_truncate_phys (x : BitVec 3) (k : Int) :
    (Functions.to_bits_truncate (l := 3) ((x.toNat : Int) + k)) = x + BitVec.ofInt 3 k := by
  simp [Functions.to_bits_truncate, Sail.get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, BitVec.toNat_add]
  omega

theorem to_bits_truncate_toNat (x : BitVec 3) :
    (Functions.to_bits_truncate (l := 3) (x.toNat : Int)) = x := by
  simpa using to_bits_truncate_phys x 0

theorem x87Phys_zero (f : Regs) : x87Phys f 0 = (x87Top f).toNat := by
  simp [x87Phys]
theorem x87St_zero (f : Regs) : x87St f 0 = (f .x87_ST)[(x87Top f).toNat]! := by
  unfold x87St x87Phys; simp

theorem two_mul_natCast_toNat (n : Nat) : (2 * (n : Int)).toNat = 2 * n := by omega

/-! `TOP` through status-word updates: the walker turns a bit update into
`c &&& sw ||| d`; pushing the `TOP` extraction inwards lets the constants fold. -/
theorem top_and (a b : BitVec 16) :
    (a &&& b).extractLsb' 11 3 = a.extractLsb' 11 3 &&& b.extractLsb' 11 3 := by bv_decide
theorem top_or (a b : BitVec 16) :
    (a ||| b).extractLsb' 11 3 = a.extractLsb' 11 3 ||| b.extractLsb' 11 3 := by bv_decide
theorem x87_access {n : Nat} (x : BitVec n) (i : Nat) (hi : i < n) :
    BitVec.access x i = x.extractLsb' i 1 := by
  ext j hj; simp at hj; subst hj; simp [BitVec.access, hi]

theorem and7 (x : BitVec 3) : 7#3 &&& x = x := by bv_decide

/-- Evaluate `x87_undefined_cc` (the condition-code bits an unmasked x87
fault leaves undefined) once the decoded opcode and ModRM are literals. -/
simproc reduceX87UndefinedCC (Functions.x87_undefined_cc _ _) := fun e => do
  let_expr Functions.x87_undefined_cc a b := e | return .continue
  let some ⟨8, _⟩ ← Lean.Meta.getBitVecValue? a | return .continue
  let some ⟨8, _⟩ ← Lean.Meta.getBitVecValue? b | return .continue
  let v ← Lean.Meta.whnfD (← Lean.Meta.mkAppM ``BitVec.toNat #[e])
  let some v := v.rawNatLit? | return .continue
  let r := Lean.toExpr (BitVec.ofNat 16 v)
  return .done { expr := r, proof? := some (← Lean.Meta.mkDecideProof (← Lean.Meta.mkEq e r)) }

/-- Normalise the x87 stack indices of a walk leaf: physical slots become
`(TOP + i).toNat`, and `TOP` of an updated status word is reduced to `TOP`. -/
macro "x87_norm" : tactic => `(tactic| (
  (try dsimp only [RegisterType] at *)
  (try twalk_fold)
  (try simp only [sail_mask_self, x87St_zero, x87Phys_zero] at *)
  (try simp (config := {decide := true}) only [Sail.BitVec.extractLsb, BitVec.extractLsb, reduceX87UndefinedCC] at *)
  (try simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, toNatInt_eq,
    Int.toNat_natCast, Int.ofNat_toNat, to_bits_truncate_phys, Sail.shiftr, Sail.shiftl,
    two_mul_natCast_toNat, BitVec.reduceOfInt, BitVec.reduceToNat, update_eq, updateSubrange'_eq,
    BitVec.add_zero, vectorUpdate, x87Phys, x87Top, x87Tag, x87St] at *)
  (try twalk_fold)
  (try simp (disch := decide) only [top_and, top_or, x87_access] at *)
  (try twalk_fold)
  (try simp only [if_neg not_false, if_pos trivial, and7, ↓reduceIte, ite_false, ite_true, BitVec.or_zero, BitVec.zero_or, BitVec.and_zero, BitVec.zero_and] at *)
  (try simp only [BitVec.ofNat_eq_ofNat, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at *)
  (try simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true] at *)))

/-- Discharger for `twalk`: the stack-slot tests are decided by the tag
hypotheses (`x87Tag f (x87Phys f i) ≠ 3#2`). -/
macro "x87_disch" : tactic => `(tactic| first
  | (x87_norm; first | assumption | (exfalso; contradiction) | (simp only [*]; done))
  | twalk_disch)

/-- Close a normalised x87 leaf conjunct: equal up to bit-vector reasoning on
the status word (the stack-index terms are atoms for `bv_decide`). -/
macro "x87_close" : tactic => `(tactic| (
  first
  | rfl
  | (simp only [to_bits_truncate_toNat, update_eq, updateSubrange_eq, updateSubrange'_eq,
      List.cons.injEq, MemEv.read.injEq, and_true, BitVec.addInt]
     -- Register writes may be typed at `RegisterType r`; `bv_decide` needs `BitVec`.
     (try dsimp only [RegisterType])
     all_goals first | rfl | (and_intros <;> first | rfl | bv_decide))
  | sse_mem_close))

end SafeJIT.X86
