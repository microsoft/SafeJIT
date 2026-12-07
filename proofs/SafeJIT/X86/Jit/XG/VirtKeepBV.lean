import SafeJIT.X86.Jit.XG.Strategy
import SafeJIT.X86.Jit.Exec

/-! `virt_keep` (`0x40bd40`) as a function of bit vectors (group VSBOX). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.X86

/-- `virt_keep(j, pc, op, d)` for the opcode `o`, the feedback `b`, `stype[d - 1]` `sb`, the
byte `nb` after the op and its target flag `tb`, `N = pc + opSize op`, the code length `L` and
`d` as `D`. -/
def vsbVkBV (o b sb nb tb : BitVec 8) (N L D : BitVec 32) : BitVec 32 :=
  let st := xgStratBV o b
  if ((8#8 ≤ o ∧ o ≤ 35#8 ∧ o ≠ 33#8) ∨ (39#8 ≤ o ∧ o ≤ 41#8)) ∧ b = 0#8 then -1#32
  else if o ≤ 7#8 then D
  else if o = 34#8 ∨ o = 35#8 then (if st = 3#32 ∨ st = 1#32 ∨ sb = 3#8 then 1#32 else -1#32)
  else if 39#8 ≤ o ∧ o ≤ 41#8 then (if st = 4#32 then D else -1#32)
  else if o = 33#8 ∨ (36#8 ≤ o ∧ o ≤ 38#8) ∨ (42#8 ≤ o ∧ o ≤ 44#8) then -1#32
  else if 8#8 ≤ o ∧ o ≤ 26#8 then
    (if st ≠ 1#32 ∧ st ≠ 2#32 then -1#32
     else if 19#8 ≤ o ∧ o ≤ 26#8 ∧ N.slt L ∧ (nb = 34#8 ∨ nb = 35#8) ∧ tb = 0#8 then 2#32 else D)
  else if st = 1#32 ∨ st = 3#32 ∨ st = 2#32 then D else -1#32

theorem vsb_strategy_le (i : Jit.JIn) (pc : Nat) : Jit.strategy i pc ≤ 5 := by
  unfold Jit.strategy
  simp only [Jit.S_NO_FEEDBACK, Jit.S_ARRAY, Jit.S_GENERIC, Jit.S_BOOL, Jit.S_INT, Jit.S_DOUBLE]
  repeat' split
  all_goals omega

theorem vsb_vk_snd (pc op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.virtKeep pc op d) i s).2 = s := by
  unfold Jit.virtKeep Jit.stypeAt
  simp only [Jit.jexec_bind, Jit.jexec_read, Jit.jexec_get, Jit.jexec_pure, bind_pure_comp]
  repeat' (first | split | rfl | simp only [Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure,
    Jit.jexec_read])

variable [G : EngineGS]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vsb_vk_bv (i : Jit.JIn) (s : Jit.JS) (pc op dn : Nat)
    (ho : op = (i.fc.code.getD pc 0).toNat) (h45 : op < 45)
    (hsb : (op = 34 ∨ op = 35) → s.stype.getD (dn - 1) 0 < 256) (hd : dn < 2 ^ 31)
    (hnx : pc + opSize op < 2 ^ 31) (hlen : i.fc.len < 2 ^ 31) :
    BitVec.ofInt 32 (Jit.jexec (Jit.virtKeep pc op (dn : Int)) i s).1 =
      vsbVkBV (i.fc.code.getD pc 0) (i.fb.getD pc 0) (BitVec.ofNat 8 (s.stype.getD (dn - 1) 0))
        (i.fc.code.getD (pc + opSize op) 0) (i.tgts.getD (pc + opSize op) 0)
        (BitVec.ofNat 32 (pc + opSize op)) (BitVec.ofNat 32 i.fc.len) (BitVec.ofNat 32 dn) := by
  have hst := xg_strategy_bv i pc
  have hsl := vsb_strategy_le i pc
  have hD : BitVec.ofInt 32 (dn : Int) = BitVec.ofNat 32 dn := by
    apply BitVec.eq_of_toNat_eq; simp
  have hd1 : ((dn : Int) - 1).toNat = dn - 1 := by omega
  have hlt : (BitVec.ofNat 32 (pc + opSize op)).slt (BitVec.ofNat 32 i.fc.len) =
      decide (pc + opSize op < i.fc.len) := by
    generalize pc + opSize op = a at *
    generalize i.fc.len = b at *
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_eq,
      BitVec.toInt_eq_toNat_of_msb (by rw [BitVec.msb_eq_decide]; simp; omega),
      BitVec.toInt_eq_toNat_of_msb (by rw [BitVec.msb_eq_decide]; simp; omega)]
    simp; omega
  unfold vsbVkBV
  simp only [← hst, hlt]
  unfold Jit.virtKeep Jit.collectsFeedback Jit.isBinop Jit.isCompare Jit.stypeAt Jit.fbAt
    Sep.FnCode.byte
  -- `delta`, unlike `simp`, also rewrites the `Decidable` instances of the conditions.
  try delta Jit.S_BOOL Jit.S_INT Jit.S_DOUBLE Jit.S_ARRAY Jit.AT_BOOL
  simp only [Jit.jexec_bind, Jit.jexec_read, Jit.jexec_get, Jit.jexec_pure, hd1,
    apply_ite (fun m : Jit.JM Int => (Jit.jexec m i s).1), apply_ite (BitVec.ofInt 32), hD,
    Jit.jexec_pure]
  have hc3 : (op = 34 ∨ op = 35) → s.stype.getD (dn - 1) 0 % 256 = s.stype.getD (dn - 1) 0 :=
    fun h => Nat.mod_eq_of_lt (hsb h)
  simp only [ne_eq, BitVec.toNat_eq, BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.mod_eq_of_lt (show Jit.strategy i pc < 2 ^ 32 by omega), Jit.S_BOOL, Jit.S_INT, Jit.S_DOUBLE, Jit.S_ARRAY,
    Jit.AT_BOOL, Op.ADD, Op.SNE, Op.NEG, Op.DEC, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.GET_ELEM,
    Op.SET_ELEM, Op.GET_LENGTH, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.JMP, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Jit.Op.LT, ← ho]
  generalize op = k at *
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (config := { decide := true }) only [if_true, if_false, true_and, and_true, false_and,
    and_false, true_or, or_true, false_or, _root_.or_false, Nat.add_zero, decide_true, decide_false,
    not_false_eq_true, not_true_eq_false, ite_true, ite_false, Bool.false_eq_true]
  all_goals (repeat' split) <;> first | rfl | (exfalso; omega) | (exfalso; simp_all) | skip

end SafeJIT.X86.Sep
